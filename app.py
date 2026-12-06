"""FastAPI backend for Accounting DancingBeeSchool (Yayasan Tunas Eduka Chatura)."""

import asyncio
import base64
from collections.abc import AsyncGenerator, Generator
from contextlib import asynccontextmanager
from datetime import date as dt_date, datetime, timedelta, timezone
from decimal import Decimal
from email.mime.application import MIMEApplication
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
from email.utils import formataddr, formatdate, make_msgid
import hashlib
import hmac
from html import escape as html_escape
import io
import json
import logging
import os
from pathlib import Path
import re
import secrets
import shutil
import smtplib
import subprocess
from typing import Any, Literal, Optional
from urllib.parse import quote as url_quote

from fastapi import Body, Depends, FastAPI, Header, HTTPException, Query, Request, status
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, JSONResponse, Response, StreamingResponse
import psycopg2
from psycopg2 import errors as pg_errors
from psycopg2.extras import RealDictCursor
from pydantic import BaseModel, ConfigDict, Field, field_validator

try:
    from dotenv import load_dotenv
except ImportError:  # pragma: no cover - optional fallback if python-dotenv not installed
    load_dotenv = None


# ---------------------------------------------------------------------------
# Configuration & Constants
# ---------------------------------------------------------------------------
BASE_DIR = Path(__file__).resolve().parent
if load_dotenv is not None:
    load_dotenv(BASE_DIR / ".env")

CONVERTED_LOGO_FILENAME = "logo-dbs.png"
SOURCE_LOGO_CANDIDATES = ("Dancing Bee School.png", "Dancing Bee School Logo.png")
SOURCE_FAVICON_FILENAME = "Pink Dolphin Graduation Logo.png"
CONVERTED_FAVICON_FILENAME = "favicon-tec.png"
COA_EXCEL_FILENAME = "COA DBS.xlsx"

logger = logging.getLogger("uvicorn.error")

DATABASE_URL = os.getenv("DATABASE_URL", "").strip()
DB_CONFIG: dict[str, Any] = {
    "host": os.getenv("PGHOST", "localhost"),
    "port": int(os.getenv("PGPORT", "5432")),
    "dbname": os.getenv("PGDATABASE", "nauly_accounting"),
    "user": os.getenv("PGUSER", "postgres"),
    "password": os.getenv("PGPASSWORD", ""),
}

WALLET_GROUP_LABELS: dict[str, str] = {
    "PETTY_CASH": "Petty Cash",
    "FOUNDATION": "Foundation Account",
    "PERSONAL": "Personal Account",
}
WalletGroupLiteral = Literal["PETTY_CASH", "FOUNDATION", "PERSONAL"]

DEFAULT_SCHOOL_SETTINGS: dict[str, Any] = {
    "id": 1,
    "school_name": "Dancing Bee School",
    "foundation_name": "Yayasan Tunas Eduka Chatura",
    "school_address": "Salatiga, Central Java, Indonesia",
    "school_phone": "",
    "school_email": "",
    "bank_details": "Bank Transfer - Foundation Account (Dancing Bee School)",
    "footer_note": "Thank you for your payment. Please keep this document for your records.",
    "email_payment_note": "Please include the invoice number in your bank transfer description for faster verification.",
    "email_reminder_note": "If you have already made this payment, please kindly disregard this reminder.",
    "email_footer_note": "Thank you for your continued trust and cooperation.",
    "smtp_email": os.getenv("SMTP_EMAIL", "").strip(),
    "smtp_app_password": (os.getenv("SMTP_PASSWORD") or os.getenv("SMTP_APP_PASSWORD") or "").strip(),
    "auto_reminder_enabled": True,
    "reminder_days_before": 3,
}

# In-memory session store, revocation set, and anti-brute-force trackers
ACTIVE_SESSIONS: dict[str, dict[str, Any]] = {}
REVOKED_TOKENS: set[str] = set()
LOGIN_MAX_ATTEMPTS = 5
LOGIN_LOCK_SECONDS = 600
OTP_COOLDOWN_SECONDS = 60
_LOGIN_FAILURES_BY_PAIR: dict[tuple[str, str], dict[str, Any]] = {}
_LOGIN_FAILURES_BY_USER: dict[str, dict[str, Any]] = {}

_configured_secret = (os.getenv("SECRET_KEY") or os.getenv("AUTH_SECRET_KEY") or "").strip()
if not _configured_secret or _configured_secret == "change_me":
    _configured_secret = secrets.token_hex(32)
    logger.warning("SECRET_KEY/AUTH_SECRET_KEY is not configured; using an ephemeral per-process key.")
_AUTH_SECRET = _configured_secret


# ---------------------------------------------------------------------------
# Password Hashing & JWT / Session Token Helpers
# ---------------------------------------------------------------------------
def _b64url_encode(raw: bytes) -> str:
    return base64.urlsafe_b64encode(raw).rstrip(b"=").decode("ascii")


def _b64url_decode(data: str) -> bytes:
    padding = "=" * (-len(data) % 4)
    return base64.urlsafe_b64decode(f"{data}{padding}".encode("ascii"))


def _create_access_token(user_row: dict[str, Any]) -> str:
    """Create an HMAC-SHA256 signed JWT containing user identity and token_version."""
    header = {"alg": "HS256", "typ": "JWT"}
    payload = {
        "sub": str(user_row["id"]),
        "uid": int(user_row["id"]),
        "username": user_row["username"],
        "role": user_row["role"],
        "token_version": int(user_row.get("token_version") or 1),
        "jti": secrets.token_hex(12),
        "iat": int(datetime.now(timezone.utc).timestamp()),
    }
    h_b64 = _b64url_encode(json.dumps(header, separators=(",", ":")).encode("utf-8"))
    p_b64 = _b64url_encode(json.dumps(payload, separators=(",", ":")).encode("utf-8"))
    signing_input = f"{h_b64}.{p_b64}".encode("ascii")
    sig = hmac.new(_AUTH_SECRET.encode("utf-8"), signing_input, hashlib.sha256).digest()
    return f"{h_b64}.{p_b64}.{_b64url_encode(sig)}"


def _decode_access_token(token: str) -> Optional[dict[str, Any]]:
    """Verify HMAC-SHA256 JWT signature and return decoded payload, or None if invalid."""
    parts = token.split(".")
    if len(parts) != 3:
        return None
    h_b64, p_b64, s_b64 = parts
    signing_input = f"{h_b64}.{p_b64}".encode("ascii")
    expected_sig = _b64url_encode(
        hmac.new(_AUTH_SECRET.encode("utf-8"), signing_input, hashlib.sha256).digest()
    )
    if not hmac.compare_digest(s_b64, expected_sig):
        return None
    try:
        payload = json.loads(_b64url_decode(p_b64).decode("utf-8"))
    except Exception:
        return None
    return payload if isinstance(payload, dict) else None


def _hash_otp_or_token(raw_value: str) -> str:
    """Hash a 6-digit OTP or one-time reset token with SHA-256."""
    return hashlib.sha256(raw_value.encode("utf-8")).hexdigest()


def _validate_password_strength(password: str) -> None:
    """Require at least 8 characters with at least 1 letter and 1 digit."""
    if len(password) < 8:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Password must be at least 8 characters long.",
        )
    if not re.search(r"[A-Za-z]", password) or not re.search(r"\d", password):
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Password must contain at least 1 letter and 1 number.",
        )


def _get_client_ip(request: Optional[Request]) -> str:
    """Extract client IP safely from X-Forwarded-For header or socket peer."""
    if request is None:
        return "unknown"
    forwarded = request.headers.get("x-forwarded-for") if hasattr(request, "headers") else None
    if forwarded:
        first_ip = forwarded.split(",")[0].strip()
        if first_ip:
            return first_ip[:95]
    client = getattr(request, "client", None)
    host = getattr(client, "host", None) if client else None
    return str(host or "unknown")[:95]


def _record_auth_audit(
    cur: Any,
    username: Optional[str],
    event_type: str,
    ip_address: Optional[str],
    detail: Optional[str] = None,
) -> None:
    """Insert an authentication audit record into auth_audit_logs."""
    cur.execute(
        """
        INSERT INTO auth_audit_logs (username, event_type, ip_address, detail)
        VALUES (%s, %s, %s, %s);
        """,
        (username, event_type, ip_address, detail),
    )


def _format_wait_duration(seconds_left: int) -> str:
    mins, secs = divmod(max(1, seconds_left), 60)
    if mins > 0 and secs > 0:
        return f"{mins} minute(s) {secs} second(s)"
    if mins > 0:
        return f"{mins} minute(s)"
    return f"{secs} second(s)"


def _check_login_rate_limit(username_lower: str, client_ip: str) -> Optional[int]:
    """Return remaining lock seconds if (username, ip) or username is temporarily locked."""
    now = datetime.now(timezone.utc)
    remaining: list[int] = []
    for store, key in ((_LOGIN_FAILURES_BY_PAIR, (username_lower, client_ip)), (_LOGIN_FAILURES_BY_USER, username_lower)):
        entry = store.get(key)
        if not entry:
            continue
        locked_until = entry.get("locked_until")
        if locked_until is not None:
            if locked_until > now:
                remaining.append(max(1, int((locked_until - now).total_seconds())))
            else:
                store.pop(key, None)
    return max(remaining) if remaining else None


def _register_login_failure(username_lower: str, client_ip: str) -> Optional[int]:
    """Increment failure counters and activate 10-minute lock on 5th consecutive failure."""
    now = datetime.now(timezone.utc)
    lock_seconds: Optional[int] = None
    for store, key in ((_LOGIN_FAILURES_BY_PAIR, (username_lower, client_ip)), (_LOGIN_FAILURES_BY_USER, username_lower)):
        entry = store.setdefault(key, {"count": 0, "locked_until": None})
        if entry.get("locked_until") and entry["locked_until"] <= now:
            entry["count"] = 0
            entry["locked_until"] = None
        entry["count"] += 1
        if entry["count"] >= LOGIN_MAX_ATTEMPTS:
            entry["locked_until"] = now + timedelta(seconds=LOGIN_LOCK_SECONDS)
            lock_seconds = LOGIN_LOCK_SECONDS
    return lock_seconds


def _clear_login_failures(username_lower: str, client_ip: str) -> None:
    """Clear login failure counters on successful login or password reset."""
    _LOGIN_FAILURES_BY_PAIR.pop((username_lower, client_ip), None)
    _LOGIN_FAILURES_BY_USER.pop(username_lower, None)
    stale_pairs = [k for k in _LOGIN_FAILURES_BY_PAIR if k[0] == username_lower]
    for k in stale_pairs:
        _LOGIN_FAILURES_BY_PAIR.pop(k, None)
def _hash_password(password: str, salt: Optional[str] = None) -> str:
    """Hash a plaintext password using PBKDF2-HMAC-SHA256."""
    use_salt = salt or secrets.token_hex(16)
    digest = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        use_salt.encode("utf-8"),
        120_000,
    ).hex()
    return f"pbkdf2_sha256${use_salt}${digest}"


def _verify_password(password: str, stored_hash: str) -> bool:
    """Verify a plaintext password against a stored PBKDF2-HMAC-SHA256 hash."""
    parts = stored_hash.split("$")
    if len(parts) != 3 or parts[0] != "pbkdf2_sha256":
        return False
    _, salt, expected_hex = parts
    candidate_hex = hashlib.pbkdf2_hmac(
        "sha256",
        password.encode("utf-8"),
        salt.encode("utf-8"),
        120_000,
    ).hex()
    return hmac.compare_digest(candidate_hex, expected_hex)


# ---------------------------------------------------------------------------
# Logo Preparation (Remove Black Background & Auto-Crop)
# ---------------------------------------------------------------------------
def _find_source_logo() -> Optional[Path]:
    for filename in SOURCE_LOGO_CANDIDATES:
        candidate = BASE_DIR / filename
        if candidate.exists():
            return candidate
    return None


def prepare_school_logo() -> Optional[Path]:
    """Convert near-black background pixels to transparent, auto-crop, and optimize logo."""
    source_path = _find_source_logo()
    if source_path is None:
        return None

    target_path = BASE_DIR / CONVERTED_LOGO_FILENAME
    if target_path.exists() and target_path.stat().st_mtime >= source_path.stat().st_mtime:
        return target_path

    try:
        from PIL import Image
    except ImportError:
        return source_path

    try:
        resampling = getattr(Image, "Resampling", Image)
        with Image.open(source_path) as img:
            rgba = img.convert("RGBA")
            pixels = rgba.getdata()
            cleaned = [
                (r, g, b, 0) if (r < 30 and g < 30 and b < 30) else (r, g, b, a)
                for (r, g, b, a) in pixels
            ]
            rgba.putdata(cleaned)
            bbox = rgba.getbbox()
            if bbox:
                rgba = rgba.crop(bbox)
            rgba.thumbnail((640, 640), resampling.LANCZOS)
            rgba.save(target_path, format="PNG", optimize=True)
        return target_path
    except Exception:
        return source_path


def prepare_school_favicon() -> Optional[Path]:
    """Crop transparent margins and center TEC logo on a square 128x128 transparent canvas."""
    source_path = BASE_DIR / SOURCE_FAVICON_FILENAME
    if not source_path.exists():
        return None

    target_path = BASE_DIR / CONVERTED_FAVICON_FILENAME
    if target_path.exists() and target_path.stat().st_mtime >= source_path.stat().st_mtime:
        return target_path

    try:
        from PIL import Image
    except ImportError:
        return source_path

    try:
        resampling = getattr(Image, "Resampling", Image)
        with Image.open(source_path) as img:
            rgba = img.convert("RGBA")
            bbox = rgba.getbbox()
            if bbox:
                rgba = rgba.crop(bbox)
            rgba.thumbnail((128, 128), resampling.LANCZOS)
            canvas = Image.new("RGBA", (128, 128), (0, 0, 0, 0))
            offset_x = (128 - rgba.width) // 2
            offset_y = (128 - rgba.height) // 2
            canvas.paste(rgba, (offset_x, offset_y), rgba)
            canvas.save(target_path, format="PNG", optimize=True)
        return target_path
    except Exception:
        return source_path


# ---------------------------------------------------------------------------
# Database Connection & Startup Migrations
# ---------------------------------------------------------------------------
def _open_pg_connection() -> psycopg2.extensions.connection:
    """Open a PostgreSQL connection via DATABASE_URL or PG* environment settings."""
    if DATABASE_URL:
        return psycopg2.connect(DATABASE_URL, cursor_factory=RealDictCursor)
    return psycopg2.connect(**DB_CONFIG, cursor_factory=RealDictCursor)


def get_db_connection() -> psycopg2.extensions.connection:
    """Create a new PostgreSQL connection to nauly_accounting."""
    try:
        return _open_pg_connection()
    except psycopg2.OperationalError as exc:
        raise HTTPException(
            status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
            detail=(
                "Unable to connect to PostgreSQL. Ensure the PostgreSQL service is "
                "running and the database name, user, and password are correct."
            ),
        ) from exc


def get_db() -> Generator[psycopg2.extensions.connection, None, None]:
    """FastAPI dependency that manages DB connection and transaction lifecycle."""
    conn = get_db_connection()
    try:
        yield conn
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise
    finally:
        conn.close()


def purge_expired_trash(cur: Any) -> tuple[int, int]:
    """Permanently delete trashed transactions and invoices older than 30 days."""
    cur.execute(
        """
        DELETE FROM transactions
        WHERE deleted_at IS NOT NULL
          AND deleted_at < NOW() - INTERVAL '30 days';
        """
    )
    purged_transactions = cur.rowcount or 0

    cur.execute(
        """
        DELETE FROM invoice_items
        WHERE invoice_id IN (
            SELECT id
            FROM invoices
            WHERE deleted_at IS NOT NULL
              AND deleted_at < NOW() - INTERVAL '30 days'
        );
        """
    )
    cur.execute(
        """
        DELETE FROM invoices
        WHERE deleted_at IS NOT NULL
          AND deleted_at < NOW() - INTERVAL '30 days';
        """
    )
    purged_invoices = cur.rowcount or 0
    return purged_transactions, purged_invoices


def import_coa_and_sync_categories(
    cur: Any, excel_path: Optional[Path] = None
) -> dict[str, int]:
    """Import master COA from COA DBS.xlsx and sync 69 P&L Posting accounts into categories."""
    summary = {
        "coa_upserted": 0,
        "income_synced": 0,
        "expense_synced": 0,
        "legacy_deleted": 0,
    }
    target_path = excel_path or (BASE_DIR / COA_EXCEL_FILENAME)
    if not target_path.exists():
        logger.warning(
            "Master COA Excel file '%s' was not found. Skipping COA import.",
            target_path,
        )
        return summary

    try:
        import openpyxl
    except ImportError:
        logger.warning("openpyxl is not installed. Skipping COA import from '%s'.", target_path)
        return summary

    wb = openpyxl.load_workbook(target_path, data_only=True)
    if "COA" not in wb.sheetnames:
        logger.warning("Sheet 'COA' not found in '%s'. Skipping COA import.", target_path)
        return summary

    ws = wb["COA"]
    raw_rows = list(ws.iter_rows(min_row=4, values_only=True))
    parsed_rows: list[tuple[str, str, str, str, str]] = []
    for row in raw_rows:
        if not row or row[0] is None:
            continue
        code = str(row[0]).strip()
        if not code:
            continue
        name = str(row[1] or "").strip()
        acc_type = str(row[2] or "").strip()
        normal_bal = str(row[3] or "").strip()
        fin_stmt = str(row[4] or "").strip()
        parsed_rows.append((code, name, acc_type, normal_bal, fin_stmt))

    all_codes = {code for code, *_ in parsed_rows}

    for code, name, acc_type, normal_bal, fin_stmt in parsed_rows:
        root_code = None if code.endswith("000") else f"{code[0]}000"
        sub_header = f"{code[:2]}00" if len(code) >= 2 else root_code

        if code.endswith("000"):
            parent_code = None
        elif acc_type == "Header":
            parent_code = root_code
        elif sub_header and sub_header != root_code and sub_header in all_codes:
            parent_code = sub_header
        else:
            parent_code = root_code

        cur.execute(
            """
            INSERT INTO coa_accounts (
                account_code, account_name, account_type, normal_balance,
                financial_statement, parent_code, root_code
            )
            VALUES (%s, %s, %s, %s, %s, %s, %s)
            ON CONFLICT (account_code) DO UPDATE SET
                account_name = EXCLUDED.account_name,
                account_type = EXCLUDED.account_type,
                normal_balance = EXCLUDED.normal_balance,
                financial_statement = EXCLUDED.financial_statement,
                parent_code = EXCLUDED.parent_code,
                root_code = EXCLUDED.root_code;
            """,
            (code, name, acc_type, normal_bal, fin_stmt, parent_code, root_code),
        )
        summary["coa_upserted"] += 1

        if fin_stmt == "Laba Rugi" and acc_type == "Posting":
            if normal_bal == "Kredit":
                cat_type: Literal["INCOME", "EXPENSE"] = "INCOME"
                summary["income_synced"] += 1
            elif normal_bal == "Debit":
                cat_type = "EXPENSE"
                summary["expense_synced"] += 1
            else:
                continue

            cat_name = f"{code} - {name}"
            cur.execute(
                "SELECT id FROM categories WHERE account_code = %s LIMIT 1;",
                (code,),
            )
            existing_cat = cur.fetchone()
            if existing_cat is not None:
                cur.execute(
                    """
                    UPDATE categories
                    SET name = %s, type = %s
                    WHERE id = %s;
                    """,
                    (cat_name, cat_type, existing_cat["id"]),
                )
            else:
                cur.execute(
                    """
                    INSERT INTO categories (name, type, account_code)
                    VALUES (%s, %s, %s)
                    ON CONFLICT (name, type) DO UPDATE SET
                        account_code = EXCLUDED.account_code;
                    """,
                    (cat_name, cat_type, code),
                )

    # Remove unused legacy seed categories (account_code IS NULL) safely
    cur.execute(
        """
        DELETE FROM categories
        WHERE account_code IS NULL
          AND id NOT IN (
              SELECT DISTINCT category_id
              FROM transactions
              WHERE category_id IS NOT NULL
          );
        """
    )
    summary["legacy_deleted"] = cur.rowcount or 0
    return summary


def run_startup_migrations() -> None:
    """Safely create users, school settings, COA tables, add columns, seed data, and purge trash."""
    try:
        conn = _open_pg_connection()
    except psycopg2.OperationalError:
        return

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS users (
                    id            SERIAL PRIMARY KEY,
                    username      VARCHAR(50) UNIQUE NOT NULL,
                    display_name  VARCHAR(100) NOT NULL,
                    role          VARCHAR(30) NOT NULL,
                    password_hash TEXT NOT NULL,
                    token_version INTEGER NOT NULL DEFAULT 1,
                    full_name     VARCHAR(255) NULL,
                    email         VARCHAR(255) NULL,
                    avatar_url    TEXT NULL
                );
                """
            )
            cur.execute(
                """
                ALTER TABLE users
                ADD COLUMN IF NOT EXISTS token_version INTEGER NOT NULL DEFAULT 1,
                ADD COLUMN IF NOT EXISTS full_name VARCHAR(255) NULL,
                ADD COLUMN IF NOT EXISTS email VARCHAR(255) NULL,
                ADD COLUMN IF NOT EXISTS avatar_url TEXT NULL;
                """
            )
            cur.execute(
                """
                UPDATE users
                SET full_name = display_name
                WHERE full_name IS NULL AND display_name IS NOT NULL;
                """
            )
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS password_reset_otps (
                    id                     SERIAL PRIMARY KEY,
                    user_id                INTEGER NOT NULL REFERENCES users(id) ON DELETE CASCADE,
                    otp_hash               VARCHAR(255) NOT NULL,
                    reset_token_hash       VARCHAR(255) NULL,
                    attempts               INTEGER NOT NULL DEFAULT 0,
                    expires_at             TIMESTAMP NOT NULL,
                    reset_token_expires_at TIMESTAMP NULL,
                    used                   BOOLEAN NOT NULL DEFAULT FALSE,
                    created_at             TIMESTAMP DEFAULT NOW()
                );
                """
            )
            cur.execute(
                """
                CREATE INDEX IF NOT EXISTS idx_password_reset_otps_user_created
                ON password_reset_otps (user_id, created_at DESC);
                """
            )
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS auth_audit_logs (
                    id         SERIAL PRIMARY KEY,
                    username   VARCHAR(100) NULL,
                    event_type VARCHAR(50) NOT NULL,
                    ip_address VARCHAR(100) NULL,
                    detail     TEXT NULL,
                    created_at TIMESTAMP DEFAULT NOW()
                );
                """
            )
            cur.execute(
                """
                ALTER TABLE transactions
                ADD COLUMN IF NOT EXISTS description TEXT NULL,
                ADD COLUMN IF NOT EXISTS created_by VARCHAR(100),
                ADD COLUMN IF NOT EXISTS deleted_at TIMESTAMP NULL,
                ADD COLUMN IF NOT EXISTS deleted_by VARCHAR(100) NULL;
                """
            )
            cur.execute(
                """
                ALTER TABLE invoices
                ADD COLUMN IF NOT EXISTS created_by VARCHAR(100),
                ADD COLUMN IF NOT EXISTS deleted_at TIMESTAMP NULL,
                ADD COLUMN IF NOT EXISTS deleted_by VARCHAR(100) NULL,
                ADD COLUMN IF NOT EXISTS client_phone VARCHAR(30) NULL,
                ADD COLUMN IF NOT EXISTS created_at TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP;
                """
            )
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS school_settings (
                    id                    INTEGER PRIMARY KEY DEFAULT 1,
                    school_name           VARCHAR(150) NOT NULL,
                    foundation_name       VARCHAR(150) NOT NULL,
                    school_address        TEXT,
                    school_phone          VARCHAR(50),
                    school_email          VARCHAR(120),
                    bank_details          TEXT,
                    footer_note           TEXT,
                    email_payment_note    TEXT,
                    email_reminder_note   TEXT,
                    email_footer_note     TEXT,
                    smtp_email            VARCHAR(150) NULL,
                    smtp_app_password     VARCHAR(150) NULL,
                    auto_reminder_enabled BOOLEAN NOT NULL DEFAULT TRUE,
                    reminder_days_before  INTEGER NOT NULL DEFAULT 3
                );
                """
            )
            cur.execute(
                """
                ALTER TABLE school_settings
                ADD COLUMN IF NOT EXISTS email_payment_note TEXT,
                ADD COLUMN IF NOT EXISTS email_reminder_note TEXT,
                ADD COLUMN IF NOT EXISTS email_footer_note TEXT,
                ADD COLUMN IF NOT EXISTS smtp_email VARCHAR(150) NULL,
                ADD COLUMN IF NOT EXISTS smtp_app_password VARCHAR(150) NULL,
                ADD COLUMN IF NOT EXISTS auto_reminder_enabled BOOLEAN NOT NULL DEFAULT TRUE,
                ADD COLUMN IF NOT EXISTS reminder_days_before INTEGER NOT NULL DEFAULT 3;
                """
            )
            cur.execute(
                """
                INSERT INTO school_settings (
                    id, school_name, foundation_name, school_address,
                    school_phone, school_email, bank_details, footer_note,
                    email_payment_note, email_reminder_note, email_footer_note,
                    smtp_email, smtp_app_password, auto_reminder_enabled, reminder_days_before
                )
                VALUES (%s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                ON CONFLICT (id) DO NOTHING;
                """,
                (
                    1,
                    DEFAULT_SCHOOL_SETTINGS["school_name"],
                    DEFAULT_SCHOOL_SETTINGS["foundation_name"],
                    DEFAULT_SCHOOL_SETTINGS["school_address"],
                    DEFAULT_SCHOOL_SETTINGS["school_phone"],
                    DEFAULT_SCHOOL_SETTINGS["school_email"],
                    "Bank Transfer — Foundation Account (Dancing Bee School)",
                    DEFAULT_SCHOOL_SETTINGS["footer_note"],
                    DEFAULT_SCHOOL_SETTINGS["email_payment_note"],
                    DEFAULT_SCHOOL_SETTINGS["email_reminder_note"],
                    DEFAULT_SCHOOL_SETTINGS["email_footer_note"],
                    DEFAULT_SCHOOL_SETTINGS["smtp_email"],
                    DEFAULT_SCHOOL_SETTINGS["smtp_app_password"],
                    True,
                    3,
                ),
            )
            cur.execute(
                """
                UPDATE school_settings
                SET foundation_name = %s
                WHERE id = 1
                  AND (
                      TRIM(COALESCE(foundation_name, '')) = ''
                      OR (
                          LOWER(TRIM(foundation_name)) LIKE 'yayasan tec%%'
                          AND LOWER(foundation_name) NOT LIKE '%%tunas eduka chatura%%'
                      )
                  );
                """,
                (DEFAULT_SCHOOL_SETTINGS["foundation_name"],),
            )
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS invoice_email_logs (
                    id              SERIAL PRIMARY KEY,
                    invoice_id      INTEGER NOT NULL REFERENCES invoices(id) ON DELETE CASCADE,
                    email_type      VARCHAR(30) NOT NULL CHECK (
                                        email_type IN ('INVOICE', 'RECEIPT', 'APPROACHING', 'DUE_TODAY', 'OVERDUE')
                                    ),
                    recipient_email VARCHAR(150) NOT NULL,
                    sent_at         TIMESTAMP NOT NULL DEFAULT CURRENT_TIMESTAMP
                );
                """
            )
            cur.execute(
                """
                CREATE INDEX IF NOT EXISTS idx_invoice_email_logs_invoice_date
                ON invoice_email_logs (invoice_id, email_type, sent_at);
                """
            )
            cur.execute(
                """
                ALTER TABLE wallets
                ADD COLUMN IF NOT EXISTS wallet_group VARCHAR(30) NOT NULL DEFAULT 'FOUNDATION';
                """
            )

            # Allow reverted invoices to be re-settled while an old settlement sits in Trash Bin,
            # and allow unused wallets/categories to be deleted when only trashed transactions remain.
            cur.execute(
                """
                ALTER TABLE transactions
                DROP CONSTRAINT IF EXISTS transactions_ref_invoice_id_key;
                """
            )
            cur.execute(
                """
                CREATE UNIQUE INDEX IF NOT EXISTS uq_transactions_active_ref_invoice_id
                ON transactions (ref_invoice_id)
                WHERE deleted_at IS NULL AND ref_invoice_id IS NOT NULL;
                """
            )
            cur.execute(
                """
                ALTER TABLE transactions ALTER COLUMN wallet_id DROP NOT NULL;
                ALTER TABLE transactions ALTER COLUMN category_id DROP NOT NULL;
                ALTER TABLE transactions DROP CONSTRAINT IF EXISTS fk_transactions_wallet;
                ALTER TABLE transactions ADD CONSTRAINT fk_transactions_wallet
                    FOREIGN KEY (wallet_id) REFERENCES wallets (id) ON DELETE SET NULL;
                ALTER TABLE transactions DROP CONSTRAINT IF EXISTS fk_transactions_category;
                ALTER TABLE transactions ADD CONSTRAINT fk_transactions_category
                    FOREIGN KEY (category_id) REFERENCES categories (id) ON DELETE SET NULL;
                """
            )
            cur.execute(
                """
                CREATE INDEX IF NOT EXISTS idx_transactions_deleted_at ON transactions (deleted_at);
                CREATE INDEX IF NOT EXISTS idx_invoices_deleted_at ON invoices (deleted_at);
                """
            )
            cur.execute(
                """
                CREATE TABLE IF NOT EXISTS coa_accounts (
                    account_code        VARCHAR(10) PRIMARY KEY,
                    account_name        VARCHAR(255) NOT NULL,
                    account_type        VARCHAR(20) NOT NULL,
                    normal_balance      VARCHAR(20) NOT NULL,
                    financial_statement VARCHAR(50) NOT NULL,
                    parent_code         VARCHAR(10) NULL,
                    root_code           VARCHAR(10) NULL,
                    created_at          TIMESTAMP DEFAULT NOW()
                );
                """
            )
            cur.execute(
                """
                ALTER TABLE categories
                ADD COLUMN IF NOT EXISTS account_code VARCHAR(10) NULL;
                """
            )
            cur.execute(
                """
                CREATE INDEX IF NOT EXISTS idx_categories_account_code
                ON categories (account_code);
                """
            )

            import_coa_and_sync_categories(cur)
            purge_expired_trash(cur)

            cur.execute("SELECT COUNT(*) AS total FROM users;")
            user_count = cur.fetchone()["total"]
            if user_count == 0:
                owner_seed_pw = os.getenv("SEED_OWNER_PASSWORD", "").strip()
                if not owner_seed_pw:
                    owner_seed_pw = secrets.token_urlsafe(12)
                    logger.warning("SEED_OWNER_PASSWORD unset; generated temporary password for initial OWNER account.")
                admin_seed_pw = os.getenv("SEED_ADMIN_PASSWORD", "").strip()
                if not admin_seed_pw:
                    admin_seed_pw = secrets.token_urlsafe(12)
                    logger.warning("SEED_ADMIN_PASSWORD unset; generated temporary password for initial ADMIN account.")

                default_users = [
                    ("kanauly", "Ka Nauly", "Ka Nauly", "OWNER", _hash_password(owner_seed_pw)),
                    ("admin", "Admin", "Admin", "ADMIN", _hash_password(admin_seed_pw)),
                ]
                for username, display_name, full_name, role, pw_hash in default_users:
                    cur.execute(
                        """
                        INSERT INTO users (username, display_name, full_name, role, password_hash, token_version)
                        VALUES (%s, %s, %s, %s, %s, 1)
                        ON CONFLICT (username) DO NOTHING;
                        """,
                        (username, display_name, full_name, role, pw_hash),
                    )

            cur.execute("SELECT 1 FROM users WHERE LOWER(username) = 'farrel' LIMIT 1;")
            if cur.fetchone() is None:
                dev_seed_pw = os.getenv("SEED_DEV_PASSWORD", "").strip()
                if not dev_seed_pw:
                    dev_seed_pw = f"DevTec!{secrets.token_urlsafe(9)}"
                    logger.warning(
                        "SEED_DEV_PASSWORD unset; generated temporary password for 'farrel' "
                        "(please change it via My Profile upon first login)."
                    )
                cur.execute(
                    """
                    INSERT INTO users (username, display_name, full_name, role, password_hash, token_version)
                    VALUES (%s, %s, %s, %s, %s, 1)
                    ON CONFLICT (username) DO NOTHING;
                    """,
                    (
                        "farrel",
                        "Farrel Arya Putra (IT Support)",
                        "Farrel Arya Putra (IT Support)",
                        "OWNER",
                        _hash_password(dev_seed_pw),
                    ),
                )
        conn.commit()
    except Exception:
        conn.rollback()
    finally:
        conn.close()


@asynccontextmanager
async def lifespan(_app: FastAPI) -> AsyncGenerator[None, None]:
    """Prepare school logo/favicon, run DB migrations, and launch auto-reminder background loop."""
    prepare_school_logo()
    prepare_school_favicon()
    run_startup_migrations()
    reminder_task = asyncio.create_task(_auto_reminder_loop())
    try:
        yield
    finally:
        reminder_task.cancel()
        try:
            await reminder_task
        except asyncio.CancelledError:
            pass


# ---------------------------------------------------------------------------
# FastAPI App Initialization & Global Error Handlers
# ---------------------------------------------------------------------------
app = FastAPI(
    title="Accounting DancingBeeSchool API",
    description="MVP financial management backend for Yayasan Tunas Eduka Chatura & Dancing Bee School Salatiga.",
    version="1.0.0",
    lifespan=lifespan,
)

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=False,
    allow_methods=["*"],
    allow_headers=["*"],
)

CONTENT_SECURITY_POLICY = (
    "default-src 'self'; "
    "script-src 'self' 'unsafe-inline' https://cdn.tailwindcss.com https://cdn.jsdelivr.net; "
    "style-src 'self' 'unsafe-inline' https://cdn.tailwindcss.com https://fonts.googleapis.com; "
    "font-src 'self' data: https://fonts.gstatic.com; "
    "img-src 'self' data: blob: https:; "
    "connect-src 'self' https://cdn.tailwindcss.com; "
    "object-src 'none'; "
    "base-uri 'self'; "
    "form-action 'self'; "
    "frame-ancestors 'none';"
)
STATIC_ASSET_EXTENSIONS = (".png", ".jpg", ".jpeg", ".webp", ".ico", ".svg", ".css", ".js")


@app.middleware("http")
async def add_security_and_cache_headers(request: Request, call_next: Any) -> Response:
    """Attach HTTP security headers and 30-day Cache-Control for static assets."""
    response = await call_next(request)
    response.headers["X-Content-Type-Options"] = "nosniff"
    response.headers["X-Frame-Options"] = "DENY"
    response.headers["Referrer-Policy"] = "strict-origin-when-cross-origin"
    response.headers["Strict-Transport-Security"] = "max-age=31536000; includeSubDomains"
    response.headers["Permissions-Policy"] = "camera=(), microphone=(), geolocation=()"
    response.headers["Content-Security-Policy"] = CONTENT_SECURITY_POLICY

    req_path = request.url.path.lower()
    content_type = (response.headers.get("content-type") or "").lower()
    is_static_asset = (
        req_path.endswith(STATIC_ASSET_EXTENSIONS)
        or req_path == "/logo"
        or content_type.startswith("image/")
        or content_type.startswith("text/css")
        or "javascript" in content_type
    )
    if is_static_asset and response.status_code == 200:
        response.headers["Cache-Control"] = "public, max-age=2592000"

    return response


@app.exception_handler(psycopg2.OperationalError)
def handle_pg_operational_error(
    _request: Request, _exc: psycopg2.OperationalError
) -> JSONResponse:
    """Handle PostgreSQL operational errors with structured JSON."""
    return JSONResponse(
        status_code=status.HTTP_503_SERVICE_UNAVAILABLE,
        content={
            "status": "error",
            "message": "PostgreSQL connection was lost or is unavailable.",
        },
    )


@app.exception_handler(psycopg2.Error)
def handle_pg_error(_request: Request, exc: psycopg2.Error) -> JSONResponse:
    """Handle unexpected PostgreSQL errors cleanly."""
    return JSONResponse(
        status_code=status.HTTP_500_INTERNAL_SERVER_ERROR,
        content={
            "status": "error",
            "message": "A database error occurred.",
            "detail": str(exc).strip(),
        },
    )


# ---------------------------------------------------------------------------
# Auth Dependency
# ---------------------------------------------------------------------------
def get_current_user(
    authorization: Optional[str] = Header(default=None),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Validate Bearer JWT/session token, enforce token_version kill-switch against DB, and return active user."""
    if not authorization:
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Authentication required. Please log in.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    scheme, _, token = authorization.partition(" ")
    clean_token = token.strip()
    if scheme.lower() != "bearer" or not clean_token:
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Invalid authorization header format.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    if clean_token in REVOKED_TOKENS:
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Session has been logged out. Please log in again.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    token_payload = _decode_access_token(clean_token)
    session_user = ACTIVE_SESSIONS.get(clean_token)
    if token_payload is not None:
        try:
            user_id = int(token_payload.get("uid") or token_payload.get("sub") or 0)
            token_version = int(token_payload.get("token_version", -1))
        except (TypeError, ValueError):
            user_id = 0
            token_version = -1
    elif session_user is not None:
        user_id = int(session_user.get("id") or 0)
        token_version = int(session_user.get("token_version", -1))
    else:
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Session expired or invalid. Please log in again.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    if user_id <= 0 or token_version < 1:
        ACTIVE_SESSIONS.pop(clean_token, None)
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Session expired or invalid. Please log in again.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT id, username, display_name, full_name, email, avatar_url, role,
                   COALESCE(token_version, 1) AS token_version
            FROM users
            WHERE id = %s;
            """,
            (user_id,),
        )
        db_user = cur.fetchone()

    if db_user is None or int(db_user.get("token_version") or 1) != token_version:
        ACTIVE_SESSIONS.pop(clean_token, None)
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Session has been invalidated. Please sign in again.",
            headers={"WWW-Authenticate": "Bearer"},
        )

    resolved_full_name = (
        db_user.get("full_name") or db_user.get("display_name") or db_user["username"]
    ).strip()
    user_info = {
        "id": db_user["id"],
        "username": db_user["username"],
        "display_name": resolved_full_name,
        "full_name": resolved_full_name,
        "email": db_user.get("email"),
        "avatar_url": db_user.get("avatar_url"),
        "role": db_user["role"],
        "token_version": int(db_user.get("token_version") or 1),
    }
    ACTIVE_SESSIONS[clean_token] = user_info
    return user_info


def _require_owner_role(current_user: dict[str, Any]) -> None:
    """Restrict permanent destructive actions exclusively to the foundation OWNER."""
    if str(current_user.get("role") or "").strip().upper() != "OWNER":
        raise HTTPException(
            status_code=status.HTTP_403_FORBIDDEN,
            detail="Only the foundation owner can permanently delete records.",
        )


def _extract_bearer_token(authorization: Optional[str]) -> Optional[str]:
    if not authorization:
        return None
    scheme, _, token = authorization.partition(" ")
    if scheme.lower() == "bearer" and token.strip():
        return token.strip()
    return None


# ---------------------------------------------------------------------------
# Pydantic Schemas (Request & Response)
# ---------------------------------------------------------------------------
def _strip_non_empty(value: str, field_label: str) -> str:
    cleaned = value.strip()
    if not cleaned:
        raise ValueError(f"{field_label} cannot be empty.")
    return cleaned


def _normalize_upper(value: Any) -> Any:
    if isinstance(value, str):
        return value.strip().upper()
    return value


_EMAIL_REGEX = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]+$")


def _validate_email(value: str) -> str:
    cleaned = _strip_non_empty(value, "Client email")
    if not _EMAIL_REGEX.match(cleaned):
        raise ValueError("Invalid client email format.")
    return cleaned


class LoginRequest(BaseModel):
    """Credentials payload for user sign-in."""

    username: str = Field(..., min_length=1, max_length=50, examples=["kanauly"])
    password: str = Field(..., min_length=1, max_length=128)

    @field_validator("username")
    @classmethod
    def normalize_username(cls, value: str) -> str:
        return _strip_non_empty(value, "Username").lower()


class ForgotPasswordOtpRequest(BaseModel):
    """Step 1 payload: request a 6-digit OTP by username or registered email."""

    identifier: str = Field(..., min_length=1, max_length=255)

    @field_validator("identifier")
    @classmethod
    def normalize_identifier(cls, value: str) -> str:
        return _strip_non_empty(value, "Username or Email")


class ForgotPasswordVerifyOtpRequest(BaseModel):
    """Step 2 payload: verify 6-digit OTP and obtain a short-lived reset token."""

    identifier: str = Field(..., min_length=1, max_length=255)
    otp_code: str = Field(..., min_length=1, max_length=12)

    @field_validator("identifier")
    @classmethod
    def normalize_identifier(cls, value: str) -> str:
        return _strip_non_empty(value, "Username or Email")

    @field_validator("otp_code")
    @classmethod
    def normalize_otp_code(cls, value: str) -> str:
        cleaned = re.sub(r"\s+", "", value or "")
        if not re.fullmatch(r"\d{6}", cleaned):
            raise ValueError("OTP code must be exactly 6 digits.")
        return cleaned


class ForgotPasswordResetConfirmRequest(BaseModel):
    """Step 3 payload: reset password using verified one-time reset_token."""

    reset_token: str = Field(..., min_length=1, max_length=512)
    new_password: str = Field(..., min_length=1, max_length=128)
    confirm_password: str = Field(..., min_length=1, max_length=128)

    @field_validator("reset_token")
    @classmethod
    def normalize_reset_token(cls, value: str) -> str:
        return _strip_non_empty(value, "Reset token")


class UserProfileUpdate(BaseModel):
    """Profile update payload; username and role are permanently locked and ignored."""

    model_config = ConfigDict(extra="ignore")

    full_name: str = Field(..., min_length=1, max_length=255)
    email: Optional[str] = Field(default=None, max_length=255)
    avatar_url: Optional[str] = Field(default=None)

    @field_validator("full_name")
    @classmethod
    def validate_full_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Full name")

    @field_validator("email")
    @classmethod
    def validate_profile_email(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        if not cleaned:
            return None
        if not _EMAIL_REGEX.match(cleaned):
            raise ValueError("Invalid email format.")
        return cleaned.lower()

    @field_validator("avatar_url")
    @classmethod
    def validate_avatar_url(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        if not cleaned:
            return None
        if len(cleaned) > 500_000:
            raise ValueError("Avatar image payload is too large (max ~350 KB).")
        lowered = cleaned.lower()
        if not (
            lowered.startswith("data:image/")
            or lowered.startswith("https://")
            or lowered.startswith("http://")
        ):
            raise ValueError("Avatar must be a valid data:image/ URI or http(s) URL.")
        return cleaned


class ChangePasswordRequest(BaseModel):
    """Self-service password change payload for authenticated user."""

    current_password: str = Field(..., min_length=1, max_length=128)
    new_password: str = Field(..., min_length=1, max_length=128)
    confirm_password: str = Field(..., min_length=1, max_length=128)


class UserOut(BaseModel):
    """Public user profile representation."""

    id: int
    username: str
    display_name: str
    full_name: Optional[str] = None
    email: Optional[str] = None
    avatar_url: Optional[str] = None
    role: str


class WalletCreate(BaseModel):
    """Payload to create a new wallet with group and opening balance."""

    name: str = Field(..., min_length=1, max_length=100, examples=["School Petty Cash"])
    wallet_group: WalletGroupLiteral = Field(
        default="FOUNDATION", examples=["PETTY_CASH"]
    )
    balance: Decimal = Field(
        default=Decimal("0.00"),
        ge=Decimal("0.00"),
        max_digits=15,
        decimal_places=2,
        examples=["5000000.00"],
    )

    @field_validator("name")
    @classmethod
    def validate_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Wallet name")

    @field_validator("wallet_group", mode="before")
    @classmethod
    def normalize_wallet_group(cls, value: Any) -> Any:
        return _normalize_upper(value)


class WalletUpdate(BaseModel):
    """Payload to update an existing wallet."""

    name: str = Field(..., min_length=1, max_length=100)
    wallet_group: WalletGroupLiteral
    balance: Optional[Decimal] = Field(
        default=None,
        ge=Decimal("0.00"),
        max_digits=15,
        decimal_places=2,
    )

    @field_validator("name")
    @classmethod
    def validate_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Wallet name")

    @field_validator("wallet_group", mode="before")
    @classmethod
    def normalize_wallet_group(cls, value: Any) -> Any:
        return _normalize_upper(value)


class WalletOut(BaseModel):
    """Wallet database representation."""

    id: int
    name: str
    wallet_group: WalletGroupLiteral = "FOUNDATION"
    balance: Decimal


class CategoryCreate(BaseModel):
    """Payload to create an Income or Expense category."""

    name: str = Field(..., min_length=1, max_length=100, examples=["Tuition Fee"])
    type: Literal["INCOME", "EXPENSE"] = Field(..., examples=["INCOME"])
    account_code: Optional[str] = Field(
        default=None, max_length=10, examples=["4105"]
    )

    @field_validator("name")
    @classmethod
    def validate_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Category name")

    @field_validator("type", mode="before")
    @classmethod
    def normalize_type(cls, value: Any) -> Any:
        return _normalize_upper(value)

    @field_validator("account_code")
    @classmethod
    def validate_account_code(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = str(value).strip()
        if not cleaned:
            return None
        if len(cleaned) > 10 or not re.fullmatch(r"[A-Za-z0-9]{1,10}", cleaned):
            raise ValueError(
                "Account code must contain only letters and numbers (no spaces), max 10 characters."
            )
        return cleaned.upper()


class CategoryUpdate(CategoryCreate):
    """Payload to update an existing category."""

    pass


class CategoryOut(BaseModel):
    """Category database representation."""

    id: int
    name: str
    type: Literal["INCOME", "EXPENSE"]
    account_code: Optional[str] = None


class CoaAccountOut(BaseModel):
    """Master Chart of Accounts entry."""

    account_code: str
    account_name: str
    account_type: str
    normal_balance: str
    financial_statement: str
    parent_code: Optional[str] = None
    root_code: Optional[str] = None
    created_at: Optional[datetime] = None


class TransactionBase(BaseModel):
    """Base fields for cash transactions."""

    wallet_id: int = Field(..., gt=0, examples=[1])
    category_id: int = Field(..., gt=0, examples=[1])
    type: Literal["INCOME", "EXPENSE"] = Field(..., examples=["INCOME"])
    amount: Decimal = Field(
        ...,
        gt=Decimal("0.00"),
        max_digits=15,
        decimal_places=2,
        examples=["500000.00"],
    )
    date: dt_date = Field(default_factory=dt_date.today, examples=["2026-11-28"])
    description: Optional[str] = Field(default=None, max_length=500, examples=["Tuition payment"])

    @field_validator("type", mode="before")
    @classmethod
    def normalize_type(cls, value: Any) -> Any:
        return _normalize_upper(value)

    @field_validator("description")
    @classmethod
    def normalize_description(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        return cleaned if cleaned else None


class TransactionCreate(TransactionBase):
    """Payload to record a new cash transaction."""

    ref_invoice_id: Optional[int] = Field(default=None, gt=0)


class TransactionUpdate(TransactionBase):
    """Payload to update an existing cash transaction."""

    pass


class TransactionOut(BaseModel):
    """Transaction database representation."""

    id: int
    wallet_id: int
    category_id: int
    type: Literal["INCOME", "EXPENSE"]
    amount: Decimal
    date: dt_date
    description: Optional[str] = None
    ref_invoice_id: Optional[int] = None
    created_by: Optional[str] = None


class TransactionDetailOut(TransactionOut):
    """Transaction representation enriched with wallet, category, and optional linked invoice details."""

    wallet_name: str
    wallet_group: WalletGroupLiteral = "FOUNDATION"
    category_name: str
    ref_invoice_client_name: Optional[str] = None
    ref_invoice_email: Optional[str] = None
    ref_invoice_client_phone: Optional[str] = None
    ref_invoice_due_date: Optional[dt_date] = None
    ref_invoice_status: Optional[str] = None
    ref_invoice_email_sent_count: int = 0
    ref_invoice_last_email_sent_at: Optional[datetime] = None


class TrashTransactionOut(BaseModel):
    """Soft-deleted transaction entry in the Trash Bin."""

    id: int
    wallet_id: Optional[int] = None
    wallet_name: str
    wallet_group: WalletGroupLiteral = "FOUNDATION"
    category_id: Optional[int] = None
    category_name: str
    type: Literal["INCOME", "EXPENSE"]
    amount: Decimal
    date: dt_date
    ref_invoice_id: Optional[int] = None
    created_by: Optional[str] = None
    deleted_at: datetime
    deleted_by: Optional[str] = None
    days_remaining: int


class InvoiceItemCreate(BaseModel):
    """Line item payload for creating an invoice."""

    description: str = Field(
        ..., min_length=1, max_length=255, examples=["November Tuition Fee"]
    )
    price: Decimal = Field(
        ...,
        ge=Decimal("0.00"),
        max_digits=15,
        decimal_places=2,
        examples=["350000.00"],
    )

    @field_validator("description")
    @classmethod
    def validate_description(cls, value: str) -> str:
        return _strip_non_empty(value, "Item description")


class InvoiceItemOut(BaseModel):
    """Invoice line item database representation."""

    id: int
    invoice_id: int
    description: str
    price: Decimal


class InvoiceCreate(BaseModel):
    """Payload to create a new invoice with line items."""

    client_name: str = Field(..., min_length=1, max_length=150, examples=["Parent of Student A"])
    client_email: str = Field(
        ..., min_length=3, max_length=255, examples=["parent@example.com"]
    )
    client_phone: Optional[str] = Field(
        default=None, max_length=30, examples=["081234567890"]
    )
    due_date: dt_date = Field(..., examples=["2026-12-05"])
    items: list[InvoiceItemCreate] = Field(..., min_length=1)

    @field_validator("client_name")
    @classmethod
    def validate_client_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Client name")

    @field_validator("client_email")
    @classmethod
    def validate_client_email(cls, value: str) -> str:
        return _validate_email(value)

    @field_validator("client_phone")
    @classmethod
    def validate_client_phone(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        return cleaned if cleaned else None


class InvoiceOut(BaseModel):
    """Invoice header database representation."""

    id: int
    client_name: str
    client_email: str
    client_phone: Optional[str] = None
    amount: Decimal
    due_date: dt_date
    status: Literal["UNPAID", "PAID"]
    created_by: Optional[str] = None
    created_at: Optional[datetime] = None
    email_sent_count: int = 0
    last_email_sent_at: Optional[datetime] = None


class SchoolSettingsBase(BaseModel):
    """Shared school letterhead & email reminder configuration fields."""

    school_name: str = Field(..., min_length=1, max_length=150)
    foundation_name: str = Field(..., min_length=1, max_length=150)
    school_address: Optional[str] = ""
    school_phone: Optional[str] = Field(default="", max_length=50)
    school_email: Optional[str] = Field(default="", max_length=120)
    bank_details: Optional[str] = ""
    footer_note: Optional[str] = ""
    email_payment_note: Optional[str] = ""
    email_reminder_note: Optional[str] = ""
    email_footer_note: Optional[str] = ""
    smtp_email: Optional[str] = Field(default="", max_length=150)
    auto_reminder_enabled: bool = True
    reminder_days_before: int = Field(default=3, ge=0, le=30)

    @field_validator("school_name")
    @classmethod
    def validate_school_name(cls, value: str) -> str:
        return _strip_non_empty(value, "School name")

    @field_validator("foundation_name")
    @classmethod
    def validate_foundation_name(cls, value: str) -> str:
        return _strip_non_empty(value, "Foundation name")

    @field_validator(
        "school_address",
        "school_phone",
        "school_email",
        "bank_details",
        "footer_note",
        "email_payment_note",
        "email_reminder_note",
        "email_footer_note",
        "smtp_email",
    )
    @classmethod
    def normalize_optional_text(cls, value: Optional[str]) -> str:
        return (value or "").strip()


class SchoolSettingsUpdate(SchoolSettingsBase):
    """Payload to update letterhead, bank details, Gmail SMTP, and reminder settings."""

    smtp_app_password: Optional[str] = Field(default=None, max_length=150)

    @field_validator("smtp_app_password")
    @classmethod
    def normalize_smtp_password(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        return cleaned if cleaned else None


class SchoolSettingsOut(SchoolSettingsBase):
    """Public school letterhead & email settings representation (never exposes raw SMTP password)."""

    id: int = 1
    has_smtp_password: bool = False


class SendInvoiceEmailRequest(BaseModel):
    """Optional payload when manually sending an invoice/receipt email."""

    client_email: Optional[str] = Field(default=None, max_length=255)

    @field_validator("client_email")
    @classmethod
    def validate_optional_client_email(cls, value: Optional[str]) -> Optional[str]:
        if value is None:
            return None
        cleaned = value.strip()
        if not cleaned:
            return None
        return _validate_email(cleaned)


class InvoiceEmailLogOut(BaseModel):
    """Email delivery log entry for an invoice or receipt."""

    id: int
    invoice_id: int
    email_type: Literal["INVOICE", "RECEIPT", "APPROACHING", "DUE_TODAY", "OVERDUE"]
    recipient_email: str
    sent_at: datetime
    """School letterhead & invoice settings representation."""

    id: int = 1


class InvoiceDetailOut(InvoiceOut):
    """Invoice representation including line items."""

    items: list[InvoiceItemOut]


class TrashInvoiceOut(InvoiceDetailOut):
    """Soft-deleted invoice entry in the Trash Bin."""

    deleted_at: datetime
    deleted_by: Optional[str] = None
    days_remaining: int


class InvoicePayRequest(BaseModel):
    """Payload to mark an invoice as paid and record income."""

    wallet_id: int = Field(..., gt=0, examples=[1])
    category_id: int = Field(..., gt=0, examples=[1])
    date: dt_date = Field(default_factory=dt_date.today, examples=["2026-11-28"])


class ProfitLossPeriod(BaseModel):
    """Date range for the Profit & Loss report."""

    start_date: Optional[dt_date] = None
    end_date: Optional[dt_date] = None


class CategoryBreakdownItem(BaseModel):
    """Aggregated transaction total per category."""

    category_id: int
    category_name: str
    type: Literal["INCOME", "EXPENSE"]
    total: Decimal


class ProfitLossBreakdown(BaseModel):
    """Income and Expense breakdown by category."""

    income: list[CategoryBreakdownItem]
    expense: list[CategoryBreakdownItem]


class ProfitLossOut(BaseModel):
    """Profit & Loss statement response."""

    period: ProfitLossPeriod
    total_income: Decimal
    total_expense: Decimal
    net_profit: Decimal
    breakdown: ProfitLossBreakdown


class WalletGroupSummary(BaseModel):
    """Subtotal balance for a wallet group."""

    wallet_group: WalletGroupLiteral
    label: str
    total_balance: Decimal


class BalanceSheetOut(BaseModel):
    """Simple Balance Sheet response including wallet group subtotals."""

    cash_and_bank: Decimal
    petty_cash_balance: Decimal
    foundation_balance: Decimal
    personal_balance: Decimal
    wallet_groups: list[WalletGroupSummary]
    accounts_receivable: Decimal
    total_assets: Decimal
    unpaid_invoice_count: int


# ---------------------------------------------------------------------------
# Public Routes: Frontend, Logo, Health Check & Authentication
# ---------------------------------------------------------------------------
@app.get("/", include_in_schema=False)
def serve_frontend() -> FileResponse:
    """Serve the main single-page application (index.html)."""
    index_path = BASE_DIR / "index.html"
    if not index_path.exists():
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail="Frontend file index.html was not found.",
        )
    return FileResponse(index_path)


@app.get("/logo", include_in_schema=False)
def serve_logo() -> FileResponse:
    """Serve the transparent auto-cropped school logo (or fallback source image)."""
    converted_path = BASE_DIR / CONVERTED_LOGO_FILENAME
    if converted_path.exists():
        return FileResponse(converted_path, media_type="image/png")

    prepared = prepare_school_logo()
    if prepared is not None and prepared.exists():
        return FileResponse(prepared, media_type="image/png")

    raise HTTPException(
        status_code=status.HTTP_404_NOT_FOUND,
        detail="School logo file was not found.",
    )


def _resolve_favicon_response() -> FileResponse:
    """Resolve and return the square 128x128 TEC favicon image."""
    favicon_path = BASE_DIR / CONVERTED_FAVICON_FILENAME
    if favicon_path.exists():
        return FileResponse(favicon_path, media_type="image/png")

    prepared = prepare_school_favicon()
    if prepared is not None and prepared.exists():
        return FileResponse(prepared, media_type="image/png")

    raise HTTPException(
        status_code=status.HTTP_404_NOT_FOUND,
        detail="School favicon file was not found.",
    )


@app.get("/favicon.png", include_in_schema=False)
def serve_favicon_png() -> FileResponse:
    """Serve the square 128x128 transparent PNG favicon."""
    return _resolve_favicon_response()


@app.get("/favicon.ico", include_in_schema=False)
def serve_favicon_ico() -> FileResponse:
    """Serve the TEC favicon on /favicon.ico for automatic browser requests."""
    return _resolve_favicon_response()


@app.get("/api/health", tags=["Health"])
def health_check(conn: psycopg2.extensions.connection = Depends(get_db)) -> dict[str, Any]:
    """Check API availability and PostgreSQL connectivity."""
    with conn.cursor() as cur:
        cur.execute("SELECT 1 AS ok;")
        cur.fetchone()

    return {
        "status": "success",
        "message": "Accounting DancingBeeSchool API is running normally.",
        "database": "connected",
    }


def _build_rfc_mime_email(
    *,
    smtp_email: str,
    recipient_email: str,
    subject: str,
    plain_body: str,
    html_body: str,
    sender_label: str = "Keuangan Dancing Bee School",
    attachment_bytes: Optional[bytes] = None,
    attachment_filename: Optional[str] = None,
) -> MIMEMultipart:
    """Build an RFC-compliant multipart email with text/plain + text/html and optional PDF."""
    alternative_part = MIMEMultipart("alternative")
    alternative_part.attach(MIMEText(plain_body, "plain", "utf-8"))
    alternative_part.attach(MIMEText(html_body, "html", "utf-8"))

    if attachment_bytes is not None and attachment_filename:
        msg = MIMEMultipart("mixed")
        msg.attach(alternative_part)
        pdf_part = MIMEApplication(attachment_bytes, _subtype="pdf")
        pdf_part.add_header("Content-Disposition", "attachment", filename=attachment_filename)
        msg.attach(pdf_part)
    else:
        msg = alternative_part

    msg["From"] = formataddr((sender_label, smtp_email))
    msg["To"] = recipient_email
    msg["Reply-To"] = smtp_email
    msg["Subject"] = subject
    msg["Date"] = formatdate(localtime=True)
    msg["Message-ID"] = make_msgid(domain="gmail.com")
    return msg


def _send_system_html_email(
    cur: Any,
    recipient_email: str,
    subject: str,
    plain_body: str,
    html_body: str,
) -> None:
    """Send a transactional system email (OTP / security notification) via Gmail SMTP settings."""
    settings_raw = _get_school_settings_raw(cur)
    smtp_email = (settings_raw.get("smtp_email") or "").strip()
    smtp_password = (settings_raw.get("smtp_app_password") or "").strip()
    if not smtp_email or not smtp_password:
        raise RuntimeError("Gmail SMTP settings are not configured.")

    msg = _build_rfc_mime_email(
        smtp_email=smtp_email,
        recipient_email=recipient_email,
        subject=subject,
        plain_body=plain_body,
        html_body=html_body,
    )

    with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=25) as server:
        server.login(smtp_email, smtp_password)
        server.send_message(msg)


@app.post("/login", tags=["Auth"])
@app.post("/api/login", tags=["Auth"])
def login(
    payload: LoginRequest,
    request: Request = None,
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Authenticate a user with anti-brute-force rate limiting and issue a versioned JWT."""
    client_ip = _get_client_ip(request)
    username_lower = payload.username.strip().lower()

    wait_seconds = _check_login_rate_limit(username_lower, client_ip)
    if wait_seconds is not None:
        wait_label = _format_wait_duration(wait_seconds)
        try:
            with conn.cursor() as cur:
                _record_auth_audit(
                    cur,
                    username_lower,
                    "LOGIN_LOCKED",
                    client_ip,
                    f"Blocked login attempt while locked ({wait_label} remaining).",
                )
            conn.commit()
        except Exception:
            conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_429_TOO_MANY_REQUESTS,
            detail=(
                "Too many failed login attempts. "
                f"Please wait {wait_label} before trying again."
            ),
        )

    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT id, username, display_name, full_name, email, avatar_url, role,
                   password_hash, COALESCE(token_version, 1) AS token_version
            FROM users
            WHERE LOWER(username) = LOWER(%s);
            """,
            (username_lower,),
        )
        user_row = cur.fetchone()

    if user_row is None or not _verify_password(payload.password, user_row["password_hash"]):
        locked_for = _register_login_failure(username_lower, client_ip)
        try:
            with conn.cursor() as cur:
                _record_auth_audit(
                    cur,
                    username_lower,
                    "LOGIN_LOCKED" if locked_for else "LOGIN_FAILED",
                    client_ip,
                    (
                        "Reached 5 failed login attempts; locked for 10 minutes."
                        if locked_for
                        else "Invalid username or password."
                    ),
                )
            conn.commit()
        except Exception:
            conn.rollback()

        if locked_for is not None:
            wait_label = _format_wait_duration(locked_for)
            raise HTTPException(
                status_code=status.HTTP_429_TOO_MANY_REQUESTS,
                detail=(
                    "Too many failed login attempts (5/5). "
                    f"Please wait {wait_label} before trying again."
                ),
            )
        raise HTTPException(
            status_code=status.HTTP_401_UNAUTHORIZED,
            detail="Invalid username or password.",
        )

    _clear_login_failures(username_lower, client_ip)
    try:
        with conn.cursor() as cur:
            _record_auth_audit(
                cur,
                user_row["username"],
                "LOGIN_SUCCESS",
                client_ip,
                "User signed in successfully.",
            )
        conn.commit()
    except Exception:
        conn.rollback()

    resolved_full_name = (
        user_row.get("full_name") or user_row.get("display_name") or user_row["username"]
    ).strip()
    token_version = int(user_row.get("token_version") or 1)
    user_info = {
        "id": user_row["id"],
        "username": user_row["username"],
        "display_name": resolved_full_name,
        "full_name": resolved_full_name,
        "email": user_row.get("email"),
        "avatar_url": user_row.get("avatar_url"),
        "role": user_row["role"],
        "token_version": token_version,
    }
    token = _create_access_token(user_info)
    ACTIVE_SESSIONS[token] = user_info

    return {
        "status": "success",
        "message": f"Welcome back, {resolved_full_name}.",
        "data": {
            "token": token,
            "access_token": token,
            "user": UserOut(**user_info),
        },
    }


@app.post("/auth/forgot-password/request-otp", tags=["Auth"])
def request_forgot_password_otp(
    payload: ForgotPasswordOtpRequest,
    request: Request = None,
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Step 1: Generate and email a 6-digit OTP without leaking account existence."""
    neutral_response = {
        "status": "success",
        "message": "Jika akun terdaftar dan memiliki email aktif, kode OTP 6 digit telah dikirimkan.",
    }
    client_ip = _get_client_ip(request)
    identifier = payload.identifier.strip()
    otp_email_payload: Optional[tuple[str, str, str, str]] = None

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, username, display_name, full_name, email, role
                FROM users
                WHERE LOWER(username) = LOWER(%s)
                   OR LOWER(COALESCE(email, '')) = LOWER(%s)
                LIMIT 1;
                """,
                (identifier, identifier),
            )
            user_row = cur.fetchone()

            if user_row is not None:
                user_email = (user_row.get("email") or "").strip()
                if user_email and _EMAIL_REGEX.match(user_email):
                    cur.execute(
                        """
                        SELECT created_at
                        FROM password_reset_otps
                        WHERE user_id = %s
                          AND created_at > NOW() - INTERVAL '60 seconds'
                        ORDER BY created_at DESC, id DESC
                        LIMIT 1;
                        """,
                        (user_row["id"],),
                    )
                    recent_otp = cur.fetchone()
                    if recent_otp is None:
                        cur.execute(
                            """
                            UPDATE password_reset_otps
                            SET used = TRUE
                            WHERE user_id = %s AND used = FALSE;
                            """,
                            (user_row["id"],),
                        )
                        otp_code = f"{secrets.randbelow(1_000_000):06d}"
                        otp_hash = _hash_otp_or_token(otp_code)
                        cur.execute(
                            """
                            INSERT INTO password_reset_otps (user_id, otp_hash, expires_at, used)
                            VALUES (%s, %s, NOW() + INTERVAL '10 minutes', FALSE);
                            """,
                            (user_row["id"], otp_hash),
                        )
                        _record_auth_audit(
                            cur,
                            user_row["username"],
                            "OTP_REQUESTED",
                            client_ip,
                            f"6-digit OTP issued to {user_email}.",
                        )
                        display = (
                            user_row.get("full_name") or user_row.get("display_name") or user_row["username"]
                        ).strip()
                        subject = "Password Reset Verification Code - Dancing Bee School"
                        plain_body = (
                            f"Dear {display},\n\n"
                            f"Here is your 6-digit verification code (OTP) to reset the password for account {user_row['username']}:\n\n"
                            f"Verification Code: {otp_code}\n\n"
                            f"This code is valid for 10 minutes and can only be used once.\n"
                            f"If you did not request a password reset, please disregard this email or contact IT Support.\n\n"
                            f"Best regards,\n"
                            f"Finance & Administration\n"
                            f"Dancing Bee School - Yayasan Tunas Eduka Chatura\n"
                            f"Administration Portal: https://tec-accounting.my.id"
                        )
                        html_body = f"""<!DOCTYPE html>
<html lang="en">
  <body style="margin:0;padding:24px;background:#f4f6f9;font-family:Arial,Helvetica,sans-serif;color:#0f172a;">
    <div style="max-width:560px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:12px;overflow:hidden;">
      <div style="background:#4f46e5;padding:18px 24px;color:#ffffff;">
        <div style="font-size:11px;font-weight:700;letter-spacing:0.6px;opacity:0.9;">YAYASAN TUNAS EDUKA CHATURA</div>
        <div style="font-size:17px;font-weight:700;margin-top:2px;">Dancing Bee School</div>
        <div style="font-size:12px;opacity:0.9;margin-top:2px;">Password Reset Verification</div>
      </div>
      <div style="padding:24px;font-size:14px;line-height:1.6;">
        <p style="margin-top:0;">Dear <strong>{html_escape(display)}</strong>,</p>
        <p>Please use the 6-digit verification code below to continue resetting the password for your account (<strong>{html_escape(user_row['username'])}</strong>):</p>
        <div style="margin:20px 0;padding:16px;text-align:center;background:#eef2ff;border:1px solid #c7d2fe;border-radius:10px;font-size:28px;font-weight:700;letter-spacing:6px;color:#312e81;">
          {html_escape(otp_code)}
        </div>
        <p style="font-size:13px;color:#475569;">This verification code is valid for <strong>10 minutes</strong> and may only be used once. Please keep this code confidential.</p>
        <p style="font-size:13px;color:#475569;">If you did not request a password reset, please disregard this message.</p>
        <p style="margin:20px 0 0 0;font-size:13px;color:#334155;">
          Best regards,<br />
          <strong>Finance &amp; Administration</strong><br />
          Dancing Bee School - Yayasan Tunas Eduka Chatura
        </p>
        <p style="margin-top:14px;margin-bottom:0;font-size:12px;color:#64748b;">
          Administration Portal: <a href="https://tec-accounting.my.id" style="color:#4f46e5;text-decoration:none;">https://tec-accounting.my.id</a>
        </p>
      </div>
    </div>
  </body>
</html>"""
                        otp_email_payload = (user_email, subject, plain_body, html_body)
        conn.commit()
    except Exception:
        conn.rollback()
        return neutral_response

    if otp_email_payload is not None:
        recipient_email, subject, plain_body, html_body = otp_email_payload
        try:
            with conn.cursor() as cur:
                _send_system_html_email(cur, recipient_email, subject, plain_body, html_body)
        except Exception as exc:
            logger.warning("Failed to send OTP email safely (masked from response): %s", exc)

    return neutral_response


@app.post("/auth/forgot-password/verify-otp", tags=["Auth"])
def verify_forgot_password_otp(
    payload: ForgotPasswordVerifyOtpRequest,
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Step 2: Verify 6-digit OTP (max 3 attempts) and issue a 5-minute reset_token."""
    identifier = payload.identifier.strip()
    candidate_hash = _hash_otp_or_token(payload.otp_code)

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, username
                FROM users
                WHERE LOWER(username) = LOWER(%s)
                   OR LOWER(COALESCE(email, '')) = LOWER(%s)
                LIMIT 1;
                """,
                (identifier, identifier),
            )
            user_row = cur.fetchone()
            if user_row is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Kode OTP tidak valid atau sudah kedaluwarsa. Silakan minta OTP baru.",
                )

            cur.execute(
                """
                SELECT id, otp_hash, attempts
                FROM password_reset_otps
                WHERE user_id = %s
                  AND used = FALSE
                  AND expires_at > NOW()
                ORDER BY created_at DESC, id DESC
                LIMIT 1
                FOR UPDATE;
                """,
                (user_row["id"],),
            )
            otp_row = cur.fetchone()
            if otp_row is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Kode OTP tidak ditemukan atau sudah kedaluwarsa. Silakan minta OTP baru.",
                )

            if not hmac.compare_digest(candidate_hash, otp_row["otp_hash"]):
                new_attempts = int(otp_row.get("attempts") or 0) + 1
                burned = new_attempts >= 3
                cur.execute(
                    """
                    UPDATE password_reset_otps
                    SET attempts = %s, used = %s
                    WHERE id = %s;
                    """,
                    (new_attempts, burned, otp_row["id"]),
                )
                conn.commit()
                if burned:
                    raise HTTPException(
                        status_code=status.HTTP_400_BAD_REQUEST,
                        detail="Kode OTP salah 3 kali dan telah hangus. Silakan minta kode OTP baru.",
                    )
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail=f"Kode OTP salah. Sisa percobaan: {3 - new_attempts} kali.",
                )

            reset_token = secrets.token_urlsafe(32)
            reset_token_hash = _hash_otp_or_token(reset_token)
            cur.execute(
                """
                UPDATE password_reset_otps
                SET used = TRUE,
                    reset_token_hash = %s,
                    reset_token_expires_at = NOW() + INTERVAL '5 minutes'
                WHERE id = %s;
                """,
                (reset_token_hash, otp_row["id"]),
            )
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "OTP berhasil diverifikasi.",
        "reset_token": reset_token,
    }


@app.post("/auth/forgot-password/reset", tags=["Auth"])
def confirm_forgot_password_reset(
    payload: ForgotPasswordResetConfirmRequest,
    request: Request = None,
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Step 3: Validate reset_token, update password, bump token_version, and notify OWNER."""
    if payload.new_password != payload.confirm_password:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="New password and confirmation do not match.",
        )
    _validate_password_strength(payload.new_password)

    client_ip = _get_client_ip(request)
    token_hash = _hash_otp_or_token(payload.reset_token)
    owner_alert_emails: list[str] = []
    target_username = ""
    target_display = ""
    target_role = ""

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT p.id AS otp_id, p.user_id,
                       u.username, u.display_name, u.full_name, u.role
                FROM password_reset_otps p
                JOIN users u ON u.id = p.user_id
                WHERE p.reset_token_hash = %s
                  AND p.reset_token_expires_at > NOW()
                FOR UPDATE OF p, u;
                """,
                (token_hash,),
            )
            row = cur.fetchone()
            if row is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Reset token tidak valid atau sudah kedaluwarsa. Silakan ulangi verifikasi OTP.",
                )

            cur.execute(
                """
                UPDATE password_reset_otps
                SET reset_token_hash = NULL,
                    reset_token_expires_at = NULL,
                    used = TRUE
                WHERE id = %s;
                """,
                (row["otp_id"],),
            )
            new_hash = _hash_password(payload.new_password)
            cur.execute(
                """
                UPDATE users
                SET password_hash = %s,
                    token_version = COALESCE(token_version, 1) + 1
                WHERE id = %s;
                """,
                (new_hash, row["user_id"]),
            )
            _record_auth_audit(
                cur,
                row["username"],
                "PASSWORD_RESET",
                client_ip,
                "Password reset completed via 3-step OTP flow.",
            )

            target_username = row["username"]
            target_display = (row.get("full_name") or row.get("display_name") or row["username"]).strip()
            target_role = str(row["role"] or "").strip().upper()
            if target_role != "OWNER":
                cur.execute(
                    """
                    SELECT email
                    FROM users
                    WHERE UPPER(role) = 'OWNER'
                      AND TRIM(COALESCE(email, '')) <> '';
                    """
                )
                owner_alert_emails = [
                    r["email"].strip()
                    for r in cur.fetchall()
                    if r.get("email") and _EMAIL_REGEX.match(r["email"].strip())
                ]
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    _clear_login_failures(target_username.lower(), client_ip)
    stale_tokens = [
        tok
        for tok, session_user in ACTIVE_SESSIONS.items()
        if str(session_user.get("username") or "").lower() == target_username.lower()
    ]
    for tok in stale_tokens:
        ACTIVE_SESSIONS.pop(tok, None)

    if owner_alert_emails:
        event_time = datetime.now().strftime("%d %b %Y %H:%M:%S WIB")
        subject = f"Account Security Notice ({target_username}) - Dancing Bee School"
        plain_body = (
            f"Dear Foundation Owner,\n\n"
            f"This is an automated security notice confirming that the password for the following account was updated via OTP verification:\n"
            f"- Username : {target_username}\n"
            f"- Name     : {target_display}\n"
            f"- Role     : {target_role}\n"
            f"- Time     : {event_time}\n\n"
            f"All previous login sessions for this account have been automatically signed out.\n"
            f"If you do not recognize this activity, please contact IT Support (Farrel Arya Putra - 089515398259).\n\n"
            f"Best regards,\n"
            f"Finance & Administration\n"
            f"Dancing Bee School - Yayasan Tunas Eduka Chatura\n"
            f"Administration Portal: https://tec-accounting.my.id"
        )
        html_body = f"""<!DOCTYPE html>
<html lang="en">
  <body style="margin:0;padding:24px;background:#f4f6f9;font-family:Arial,Helvetica,sans-serif;color:#0f172a;">
    <div style="max-width:560px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:12px;overflow:hidden;">
      <div style="background:#b45309;padding:18px 24px;color:#ffffff;">
        <div style="font-size:16px;font-weight:700;">Account Security Notice</div>
        <div style="font-size:12px;opacity:0.9;margin-top:2px;">Dancing Bee School — Yayasan Tunas Eduka Chatura</div>
      </div>
      <div style="padding:24px;font-size:14px;line-height:1.6;">
        <p style="margin-top:0;">The password for the following account was recently updated through OTP verification:</p>
        <table style="width:100%;border-collapse:collapse;background:#f8fafc;border:1px solid #e2e8f0;border-radius:8px;font-size:13px;">
          <tr><td style="padding:8px 12px;color:#64748b;font-weight:600;">Username</td><td style="padding:8px 12px;font-weight:700;">{html_escape(target_username)}</td></tr>
          <tr><td style="padding:8px 12px;color:#64748b;font-weight:600;">Name</td><td style="padding:8px 12px;">{html_escape(target_display)}</td></tr>
          <tr><td style="padding:8px 12px;color:#64748b;font-weight:600;">Role</td><td style="padding:8px 12px;">{html_escape(target_role)}</td></tr>
          <tr><td style="padding:8px 12px;color:#64748b;font-weight:600;">Time</td><td style="padding:8px 12px;">{html_escape(event_time)}</td></tr>
        </table>
        <p style="margin-top:16px;font-size:13px;color:#475569;">All active login sessions on other devices for this account have been signed out automatically.</p>
        <p style="margin:18px 0 0 0;font-size:13px;color:#334155;">
          Best regards,<br />
          <strong>Finance &amp; Administration</strong><br />
          Dancing Bee School - Yayasan Tunas Eduka Chatura
        </p>
        <p style="margin-top:12px;margin-bottom:0;font-size:12px;color:#64748b;">
          Administration Portal: <a href="https://tec-accounting.my.id" style="color:#4f46e5;text-decoration:none;">https://tec-accounting.my.id</a>
        </p>
      </div>
    </div>
  </body>
</html>"""
        for owner_email in owner_alert_emails:
            try:
                with conn.cursor() as cur:
                    _send_system_html_email(cur, owner_email, subject, plain_body, html_body)
            except Exception as exc:
                logger.warning("Failed to send owner reset alert to %s: %s", owner_email, exc)

    return {
        "status": "success",
        "message": "Password berhasil diperbarui. Silakan login kembali dengan password baru Anda.",
    }


@app.post("/auth/logout", tags=["Auth"])
@app.post("/api/logout", tags=["Auth"])
def logout(
    authorization: Optional[str] = Header(default=None),
    _current_user: dict[str, Any] = Depends(get_current_user),
) -> dict[str, Any]:
    """Invalidate the current Bearer session token."""
    token = _extract_bearer_token(authorization)
    if token:
        ACTIVE_SESSIONS.pop(token, None)
        REVOKED_TOKENS.add(token)

    return {
        "status": "success",
        "message": "You have been logged out.",
    }


@app.get("/auth/me", tags=["Auth"])
@app.get("/api/me", tags=["Auth"])
def get_me(current_user: dict[str, Any] = Depends(get_current_user)) -> dict[str, Any]:
    """Return the currently authenticated user's profile."""
    return {
        "status": "success",
        "data": UserOut(**current_user),
    }


@app.put("/auth/profile", tags=["Auth"])
def update_my_profile(
    payload: UserProfileUpdate,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Update full_name, email, and avatar_url; username and role remain permanently locked."""
    user_id = int(current_user["id"])
    try:
        with conn.cursor() as cur:
            if payload.email is not None:
                cur.execute(
                    """
                    SELECT id
                    FROM users
                    WHERE LOWER(COALESCE(email, '')) = LOWER(%s)
                      AND id <> %s
                    LIMIT 1;
                    """,
                    (payload.email, user_id),
                )
                if cur.fetchone() is not None:
                    raise HTTPException(
                        status_code=status.HTTP_400_BAD_REQUEST,
                        detail="Email address is already used by another account.",
                    )

            cur.execute(
                """
                UPDATE users
                SET full_name = %s,
                    display_name = %s,
                    email = %s,
                    avatar_url = %s
                WHERE id = %s
                RETURNING id, username, display_name, full_name, email, avatar_url, role;
                """,
                (
                    payload.full_name,
                    payload.full_name,
                    payload.email,
                    payload.avatar_url,
                    user_id,
                ),
            )
            updated_row = cur.fetchone()
            if updated_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="User account not found.",
                )
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    for session_user in ACTIVE_SESSIONS.values():
        if int(session_user.get("id") or 0) == user_id:
            session_user["display_name"] = updated_row["full_name"] or updated_row["display_name"]
            session_user["full_name"] = updated_row["full_name"]
            session_user["email"] = updated_row.get("email")
            session_user["avatar_url"] = updated_row.get("avatar_url")

    return {
        "status": "success",
        "message": "Profile updated successfully.",
        "data": UserOut(**updated_row),
    }


@app.post("/auth/change-password", tags=["Auth"])
def change_my_password(
    payload: ChangePasswordRequest,
    request: Request = None,
    authorization: Optional[str] = Header(default=None),
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Change authenticated user's password, bump token_version, and return a fresh access_token."""
    if payload.new_password != payload.confirm_password:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="New password and confirmation do not match.",
        )
    _validate_password_strength(payload.new_password)

    user_id = int(current_user["id"])
    client_ip = _get_client_ip(request)

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, username, display_name, full_name, email, avatar_url, role,
                       password_hash, COALESCE(token_version, 1) AS token_version
                FROM users
                WHERE id = %s
                FOR UPDATE;
                """,
                (user_id,),
            )
            user_row = cur.fetchone()
            if user_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="User account not found.",
                )
            if not _verify_password(payload.current_password, user_row["password_hash"]):
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Current password is incorrect.",
                )

            new_hash = _hash_password(payload.new_password)
            cur.execute(
                """
                UPDATE users
                SET password_hash = %s,
                    token_version = COALESCE(token_version, 1) + 1
                WHERE id = %s
                RETURNING id, username, display_name, full_name, email, avatar_url, role, token_version;
                """,
                (new_hash, user_id),
            )
            updated_row = cur.fetchone()
            _record_auth_audit(
                cur,
                updated_row["username"],
                "PASSWORD_CHANGED",
                client_ip,
                "User changed password from My Profile; old sessions invalidated.",
            )
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    current_token = _extract_bearer_token(authorization)
    stale_tokens = [
        tok
        for tok, session_user in ACTIVE_SESSIONS.items()
        if int(session_user.get("id") or 0) == user_id
    ]
    for tok in stale_tokens:
        ACTIVE_SESSIONS.pop(tok, None)
        REVOKED_TOKENS.add(tok)
    if current_token:
        REVOKED_TOKENS.add(current_token)

    resolved_full_name = (
        updated_row.get("full_name") or updated_row.get("display_name") or updated_row["username"]
    ).strip()
    new_user_info = {
        "id": updated_row["id"],
        "username": updated_row["username"],
        "display_name": resolved_full_name,
        "full_name": resolved_full_name,
        "email": updated_row.get("email"),
        "avatar_url": updated_row.get("avatar_url"),
        "role": updated_row["role"],
        "token_version": int(updated_row.get("token_version") or 1),
    }
    new_token = _create_access_token(new_user_info)
    ACTIVE_SESSIONS[new_token] = new_user_info

    return {
        "status": "success",
        "message": "Password changed successfully.",
        "data": {
            "access_token": new_token,
            "token": new_token,
            "user": UserOut(**new_user_info),
        },
    }


def _get_school_settings_raw(cur: Any) -> dict[str, Any]:
    """Fetch singleton school_settings row including raw SMTP password for internal sending."""
    cur.execute(
        """
        SELECT id, school_name, foundation_name, school_address,
               school_phone, school_email, bank_details, footer_note,
               email_payment_note, email_reminder_note, email_footer_note,
               smtp_email, smtp_app_password, auto_reminder_enabled, reminder_days_before
        FROM school_settings
        WHERE id = 1;
        """
    )
    row = cur.fetchone()
    if row is None:
        return dict(DEFAULT_SCHOOL_SETTINGS)
    return {
        "id": row["id"],
        "school_name": row["school_name"],
        "foundation_name": row["foundation_name"],
        "school_address": row.get("school_address") or "",
        "school_phone": row.get("school_phone") or "",
        "school_email": row.get("school_email") or "",
        "bank_details": row.get("bank_details") or "",
        "footer_note": row.get("footer_note") or "",
        "email_payment_note": (
            row.get("email_payment_note")
            if row.get("email_payment_note") is not None
            else DEFAULT_SCHOOL_SETTINGS["email_payment_note"]
        ),
        "email_reminder_note": (
            row.get("email_reminder_note")
            if row.get("email_reminder_note") is not None
            else DEFAULT_SCHOOL_SETTINGS["email_reminder_note"]
        ),
        "email_footer_note": (
            row.get("email_footer_note")
            if row.get("email_footer_note") is not None
            else DEFAULT_SCHOOL_SETTINGS["email_footer_note"]
        ),
        "smtp_email": (row.get("smtp_email") or DEFAULT_SCHOOL_SETTINGS["smtp_email"] or "").strip(),
        "smtp_app_password": (row.get("smtp_app_password") or DEFAULT_SCHOOL_SETTINGS["smtp_app_password"] or "").strip(),
        "auto_reminder_enabled": bool(
            True if row.get("auto_reminder_enabled") is None else row.get("auto_reminder_enabled")
        ),
        "reminder_days_before": int(
            3 if row.get("reminder_days_before") is None else row.get("reminder_days_before")
        ),
    }


def _to_public_settings(raw: dict[str, Any]) -> SchoolSettingsOut:
    """Convert raw school_settings dict into public SchoolSettingsOut without raw SMTP password."""
    return SchoolSettingsOut(
        id=raw["id"],
        school_name=raw["school_name"],
        foundation_name=raw["foundation_name"],
        school_address=raw.get("school_address") or "",
        school_phone=raw.get("school_phone") or "",
        school_email=raw.get("school_email") or "",
        bank_details=raw.get("bank_details") or "",
        footer_note=raw.get("footer_note") or "",
        email_payment_note=raw.get("email_payment_note") or "",
        email_reminder_note=raw.get("email_reminder_note") or "",
        email_footer_note=raw.get("email_footer_note") or "",
        smtp_email=raw.get("smtp_email") or "",
        has_smtp_password=bool(raw.get("smtp_app_password")),
        auto_reminder_enabled=bool(raw.get("auto_reminder_enabled", True)),
        reminder_days_before=int(raw.get("reminder_days_before", 3)),
    )


def _get_school_settings(cur: Any) -> SchoolSettingsOut:
    """Fetch public school settings representation."""
    return _to_public_settings(_get_school_settings_raw(cur))


@app.get("/api/settings", tags=["Settings"])
def get_school_settings(
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve school letterhead, invoice bank details, and email reminder settings."""
    with conn.cursor() as cur:
        settings = _get_school_settings(cur)

    return {
        "status": "success",
        "data": settings,
    }


@app.put("/api/settings", tags=["Settings"])
def update_school_settings(
    payload: SchoolSettingsUpdate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Update school letterhead, bank details, Gmail SMTP credentials, and reminder config."""
    try:
        with conn.cursor() as cur:
            existing_raw = _get_school_settings_raw(cur)
            effective_password = (
                payload.smtp_app_password
                if payload.smtp_app_password is not None
                else (existing_raw.get("smtp_app_password") or "")
            )

            cur.execute(
                """
                INSERT INTO school_settings (
                    id, school_name, foundation_name, school_address,
                    school_phone, school_email, bank_details, footer_note,
                    email_payment_note, email_reminder_note, email_footer_note,
                    smtp_email, smtp_app_password, auto_reminder_enabled, reminder_days_before
                )
                VALUES (1, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s, %s)
                ON CONFLICT (id) DO UPDATE SET
                    school_name = EXCLUDED.school_name,
                    foundation_name = EXCLUDED.foundation_name,
                    school_address = EXCLUDED.school_address,
                    school_phone = EXCLUDED.school_phone,
                    school_email = EXCLUDED.school_email,
                    bank_details = EXCLUDED.bank_details,
                    footer_note = EXCLUDED.footer_note,
                    email_payment_note = EXCLUDED.email_payment_note,
                    email_reminder_note = EXCLUDED.email_reminder_note,
                    email_footer_note = EXCLUDED.email_footer_note,
                    smtp_email = EXCLUDED.smtp_email,
                    smtp_app_password = EXCLUDED.smtp_app_password,
                    auto_reminder_enabled = EXCLUDED.auto_reminder_enabled,
                    reminder_days_before = EXCLUDED.reminder_days_before
                RETURNING id, school_name, foundation_name, school_address,
                          school_phone, school_email, bank_details, footer_note,
                          email_payment_note, email_reminder_note, email_footer_note,
                          smtp_email, smtp_app_password, auto_reminder_enabled, reminder_days_before;
                """,
                (
                    payload.school_name,
                    payload.foundation_name,
                    payload.school_address or "",
                    payload.school_phone or "",
                    payload.school_email or "",
                    payload.bank_details or "",
                    payload.footer_note or "",
                    payload.email_payment_note or "",
                    payload.email_reminder_note or "",
                    payload.email_footer_note or "",
                    payload.smtp_email or "",
                    effective_password,
                    payload.auto_reminder_enabled,
                    payload.reminder_days_before,
                ),
            )
            row = cur.fetchone()
        conn.commit()
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Invoice, letterhead & email reminder settings updated.",
        "data": _to_public_settings(row),
    }


# ---------------------------------------------------------------------------
# Wallets CRUD (Protected)
# ---------------------------------------------------------------------------
@app.post("/wallets", status_code=status.HTTP_201_CREATED, tags=["Wallets"])
def create_wallet(
    payload: WalletCreate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Create a new wallet with an account group and opening balance."""
    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                INSERT INTO wallets (name, wallet_group, balance)
                VALUES (%s, %s, %s)
                RETURNING id, name, wallet_group, balance;
                """,
                (payload.name, payload.wallet_group, payload.balance),
            )
            wallet = WalletOut(**cur.fetchone())
    except pg_errors.UniqueViolation as exc:
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=f"A wallet named '{payload.name}' already exists.",
        ) from exc

    return {
        "status": "success",
        "message": "Wallet created successfully.",
        "data": wallet,
    }


@app.get("/wallets", tags=["Wallets"])
def list_wallets(
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve all wallets with their account groups and current balances."""
    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT id, name, COALESCE(wallet_group, 'FOUNDATION') AS wallet_group, balance
            FROM wallets
            ORDER BY id ASC;
            """
        )
        rows = [WalletOut(**row) for row in cur.fetchall()]

    return {
        "status": "success",
        "count": len(rows),
        "data": rows,
    }


@app.put("/wallets/{wallet_id}", tags=["Wallets"])
def update_wallet(
    wallet_id: int,
    payload: WalletUpdate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Update a wallet's name, account group, and optionally its balance."""
    if wallet_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Wallet ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            if payload.balance is not None:
                cur.execute(
                    """
                    UPDATE wallets
                    SET name = %s, wallet_group = %s, balance = %s
                    WHERE id = %s
                    RETURNING id, name, wallet_group, balance;
                    """,
                    (payload.name, payload.wallet_group, payload.balance, wallet_id),
                )
            else:
                cur.execute(
                    """
                    UPDATE wallets
                    SET name = %s, wallet_group = %s
                    WHERE id = %s
                    RETURNING id, name, wallet_group, balance;
                    """,
                    (payload.name, payload.wallet_group, wallet_id),
                )
            updated_row = cur.fetchone()
            if updated_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Wallet with ID {wallet_id} was not found.",
                )
            wallet = WalletOut(**updated_row)
    except pg_errors.UniqueViolation as exc:
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=f"A wallet named '{payload.name}' already exists.",
        ) from exc

    return {
        "status": "success",
        "message": "Wallet updated successfully.",
        "data": wallet,
    }


@app.delete("/wallets/{wallet_id}", tags=["Wallets"])
def delete_wallet(
    wallet_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Delete a wallet only if it has no associated transactions."""
    if wallet_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Wallet ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT id, name FROM wallets WHERE id = %s FOR UPDATE;",
                (wallet_id,),
            )
            wallet_row = cur.fetchone()
            if wallet_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Wallet with ID {wallet_id} was not found.",
                )

            cur.execute(
                "SELECT 1 FROM transactions WHERE wallet_id = %s AND deleted_at IS NULL LIMIT 1;",
                (wallet_id,),
            )
            if cur.fetchone() is not None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot delete this wallet because it still has active transaction records.",
                )

            cur.execute(
                "DELETE FROM wallets WHERE id = %s RETURNING id;",
                (wallet_id,),
            )
            deleted = cur.fetchone()
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Wallet '{wallet_row['name']}' deleted successfully.",
        "data": {"deleted_wallet_id": deleted["id"]},
    }


# ---------------------------------------------------------------------------
# Categories CRUD (Protected)
# ---------------------------------------------------------------------------
def _strip_account_code_prefix(name: str, account_code: Optional[str]) -> str:
    """Remove redundant leading '{account_code} - ' from category/COA names if present."""
    clean = name.strip()
    if not account_code:
        return clean
    for sep in (f"{account_code} - ", f"{account_code}-"):
        if clean.upper().startswith(sep.upper()):
            stripped = clean[len(sep) :].strip()
            if stripped:
                return stripped
    return clean


def _ensure_unique_category_account_code(
    cur: Any,
    account_code: Optional[str],
    exclude_category_id: Optional[int] = None,
) -> None:
    """Verify that account_code is not already used by another category."""
    if not account_code:
        return
    if exclude_category_id is not None:
        cur.execute(
            "SELECT id FROM categories WHERE account_code = %s AND id <> %s LIMIT 1;",
            (account_code, exclude_category_id),
        )
    else:
        cur.execute(
            "SELECT id FROM categories WHERE account_code = %s LIMIT 1;",
            (account_code,),
        )
    if cur.fetchone() is not None:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail=f"Account code '{account_code}' is already used by another category.",
        )


def _sync_category_to_coa(
    cur: Any,
    account_code: Optional[str],
    clean_name: str,
    category_type: Literal["INCOME", "EXPENSE"],
) -> None:
    """Upsert a category with an account_code into the master coa_accounts table."""
    if not account_code:
        return

    normal_balance = "Kredit" if category_type == "INCOME" else "Debit"
    root_code: Optional[str] = None
    if len(account_code) == 4 and account_code.isdigit():
        root_code = None if account_code.endswith("000") else f"{account_code[0]}000"

    parent_code = root_code
    if len(account_code) >= 2:
        cur.execute(
            """
            SELECT account_code
            FROM coa_accounts
            WHERE account_type = 'Header'
              AND LEFT(account_code, 2) = %s
              AND account_code <> %s
            ORDER BY account_code ASC
            LIMIT 1;
            """,
            (account_code[:2], account_code),
        )
        header_row = cur.fetchone()
        if header_row is not None:
            parent_code = header_row["account_code"]

    cur.execute(
        """
        INSERT INTO coa_accounts (
            account_code, account_name, account_type, normal_balance,
            financial_statement, parent_code, root_code
        )
        VALUES (%s, %s, 'Posting', %s, 'Laba Rugi', %s, %s)
        ON CONFLICT (account_code) DO UPDATE SET
            account_name = EXCLUDED.account_name,
            account_type = EXCLUDED.account_type,
            normal_balance = EXCLUDED.normal_balance,
            financial_statement = EXCLUDED.financial_statement,
            parent_code = EXCLUDED.parent_code,
            root_code = EXCLUDED.root_code;
        """,
        (account_code, clean_name, normal_balance, parent_code, root_code),
    )


@app.post("/categories", status_code=status.HTTP_201_CREATED, tags=["Categories"])
def create_category(
    payload: CategoryCreate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Create a new INCOME or EXPENSE category and optionally sync to coa_accounts."""
    clean_name = _strip_account_code_prefix(payload.name, payload.account_code)
    try:
        with conn.cursor() as cur:
            _ensure_unique_category_account_code(cur, payload.account_code)
            _sync_category_to_coa(cur, payload.account_code, clean_name, payload.type)

            cur.execute(
                """
                INSERT INTO categories (name, type, account_code)
                VALUES (%s, %s, %s)
                RETURNING id, name, type, account_code;
                """,
                (clean_name, payload.type, payload.account_code),
            )
            category = CategoryOut(**cur.fetchone())
        conn.commit()
    except pg_errors.UniqueViolation as exc:
        conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=f"Category '{clean_name}' ({payload.type}) already exists.",
        ) from exc
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Category created successfully.",
        "data": category,
    }


@app.get("/coa", tags=["COA"])
def list_coa_accounts(
    financial_statement: Optional[str] = Query(
        default=None,
        description="Optional filter by financial statement (Neraca or Laba Rugi).",
    ),
    account_type: Optional[str] = Query(
        default=None,
        description="Optional filter by account type (Header or Posting).",
    ),
    search: Optional[str] = Query(
        default=None,
        description="Optional substring search across account_code or account_name.",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve master Chart of Accounts sorted by account_code ASC."""
    conditions: list[str] = []
    params: list[Any] = []

    if financial_statement is not None and financial_statement.strip():
        conditions.append("financial_statement = %s")
        params.append(financial_statement.strip())
    if account_type is not None and account_type.strip():
        conditions.append("account_type = %s")
        params.append(account_type.strip())
    if search is not None and search.strip():
        term = f"%{search.strip()}%"
        conditions.append("(account_code ILIKE %s OR account_name ILIKE %s)")
        params.extend([term, term])

    where_clause = f"WHERE {' AND '.join(conditions)}" if conditions else ""
    query = f"""
        SELECT account_code, account_name, account_type, normal_balance,
               financial_statement, parent_code, root_code, created_at
        FROM coa_accounts
        {where_clause}
        ORDER BY account_code ASC;
    """

    with conn.cursor() as cur:
        cur.execute(query, tuple(params))
        rows = [CoaAccountOut(**row) for row in cur.fetchall()]

    return {
        "status": "success",
        "count": len(rows),
        "data": rows,
    }


@app.get("/categories", tags=["Categories"])
def list_categories(
    category_type: Optional[Literal["INCOME", "EXPENSE"]] = Query(
        default=None,
        alias="type",
        description="Optional filter by category type: INCOME or EXPENSE.",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve all categories ordered by COA account_code ASC then name ASC."""
    with conn.cursor() as cur:
        if category_type is not None:
            cur.execute(
                """
                SELECT id, name, type, account_code
                FROM categories
                WHERE type = %s
                ORDER BY COALESCE(account_code, '9999') ASC, name ASC;
                """,
                (category_type,),
            )
        else:
            cur.execute(
                """
                SELECT id, name, type, account_code
                FROM categories
                ORDER BY COALESCE(account_code, '9999') ASC, name ASC;
                """
            )
        rows = [CategoryOut(**row) for row in cur.fetchall()]

    return {
        "status": "success",
        "count": len(rows),
        "data": rows,
    }


@app.put("/categories/{category_id}", tags=["Categories"])
def update_category(
    category_id: int,
    payload: CategoryUpdate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Update a category's name or type (type change blocked if conflicting transactions exist)."""
    if category_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Category ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT id, name, type FROM categories WHERE id = %s FOR UPDATE;",
                (category_id,),
            )
            existing = cur.fetchone()
            if existing is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Category with ID {category_id} was not found.",
                )

            if existing["type"] != payload.type:
                cur.execute(
                    "SELECT 1 FROM transactions WHERE category_id = %s AND deleted_at IS NULL LIMIT 1;",
                    (category_id,),
                )
                if cur.fetchone() is not None:
                    raise HTTPException(
                        status_code=status.HTTP_400_BAD_REQUEST,
                        detail=(
                            "Cannot change category type because existing transactions "
                            "already reference this category."
                        ),
                    )

            _ensure_unique_category_account_code(
                cur, payload.account_code, exclude_category_id=category_id
            )
            clean_name = _strip_account_code_prefix(payload.name, payload.account_code)
            _sync_category_to_coa(cur, payload.account_code, clean_name, payload.type)

            cur.execute(
                """
                UPDATE categories
                SET name = %s, type = %s, account_code = %s
                WHERE id = %s
                RETURNING id, name, type, account_code;
                """,
                (clean_name, payload.type, payload.account_code, category_id),
            )
            category = CategoryOut(**cur.fetchone())
        conn.commit()
    except pg_errors.UniqueViolation as exc:
        conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=f"Category '{clean_name}' ({payload.type}) already exists.",
        ) from exc
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Category updated successfully.",
        "data": category,
    }


@app.delete("/categories/{category_id}", tags=["Categories"])
def delete_category(
    category_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Delete a category only if it is not referenced by any transaction."""
    if category_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Category ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                "SELECT id, name FROM categories WHERE id = %s FOR UPDATE;",
                (category_id,),
            )
            cat_row = cur.fetchone()
            if cat_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Category with ID {category_id} was not found.",
                )

            cur.execute(
                "SELECT 1 FROM transactions WHERE category_id = %s AND deleted_at IS NULL LIMIT 1;",
                (category_id,),
            )
            if cur.fetchone() is not None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot delete this category because it is still used in active transactions.",
                )

            cur.execute(
                "DELETE FROM categories WHERE id = %s RETURNING id;",
                (category_id,),
            )
            deleted = cur.fetchone()
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Category '{cat_row['name']}' deleted successfully.",
        "data": {"deleted_category_id": deleted["id"]},
    }


# ---------------------------------------------------------------------------
# Internal Cash Accounting Helpers
# ---------------------------------------------------------------------------
def _signed_amount(tx_type: Literal["INCOME", "EXPENSE"], amount: Decimal) -> Decimal:
    """Return signed amount (+ for INCOME, - for EXPENSE)."""
    return amount if tx_type == "INCOME" else -amount


def _lock_wallet_or_404(cur: Any, wallet_id: int) -> dict[str, Any]:
    """Lock a wallet row (FOR UPDATE) or raise 404 if missing."""
    cur.execute(
        """
        SELECT id, name, COALESCE(wallet_group, 'FOUNDATION') AS wallet_group, balance
        FROM wallets
        WHERE id = %s
        FOR UPDATE;
        """,
        (wallet_id,),
    )
    wallet_row = cur.fetchone()
    if wallet_row is None:
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Wallet with ID {wallet_id} was not found.",
        )
    return wallet_row


def _validate_category_for_type(
    cur: Any, category_id: int, tx_type: Literal["INCOME", "EXPENSE"]
) -> dict[str, Any]:
    """Verify the category exists and matches the transaction type."""
    cur.execute(
        "SELECT id, name, type FROM categories WHERE id = %s;",
        (category_id,),
    )
    category_row = cur.fetchone()
    if category_row is None:
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Category with ID {category_id} was not found.",
        )

    if category_row["type"] != tx_type:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail=(
                f"Transaction type '{tx_type}' does not match category "
                f"'{category_row['name']}' ({category_row['type']})."
            ),
        )
    return category_row


def _apply_wallet_balance_delta(
    cur: Any, wallet_id: int, balance_delta: Decimal
) -> WalletOut:
    """Add or subtract a delta from wallet balance and return updated wallet."""
    cur.execute(
        """
        UPDATE wallets
        SET balance = balance + %s
        WHERE id = %s
        RETURNING id, name, COALESCE(wallet_group, 'FOUNDATION') AS wallet_group, balance;
        """,
        (balance_delta, wallet_id),
    )
    updated_wallet_row = cur.fetchone()
    if updated_wallet_row is None:
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail=f"Failed to update balance: wallet ID {wallet_id} was not found.",
        )
    return WalletOut(**updated_wallet_row)


def _record_cash_transaction(
    cur: Any,
    *,
    wallet_id: int,
    category_id: int,
    tx_type: Literal["INCOME", "EXPENSE"],
    amount: Decimal,
    tx_date: dt_date,
    description: Optional[str] = None,
    ref_invoice_id: Optional[int] = None,
    created_by: Optional[str] = None,
) -> tuple[TransactionOut, WalletOut]:
    """Validate wallet/category, insert transaction, and update wallet balance atomically."""
    _lock_wallet_or_404(cur, wallet_id)
    _validate_category_for_type(cur, category_id, tx_type)

    cur.execute(
        """
        INSERT INTO transactions (
            wallet_id, category_id, type, amount, date, description, ref_invoice_id, created_by
        )
        VALUES (%s, %s, %s, %s, %s, %s, %s, %s)
        RETURNING id, wallet_id, category_id, type, amount, date, description, ref_invoice_id, created_by;
        """,
        (wallet_id, category_id, tx_type, amount, tx_date, description, ref_invoice_id, created_by),
    )
    transaction = TransactionOut(**cur.fetchone())
    updated_wallet = _apply_wallet_balance_delta(
        cur, wallet_id, _signed_amount(tx_type, amount)
    )
    return transaction, updated_wallet


# ---------------------------------------------------------------------------
# Cash Transactions CRUD (Protected)
# ---------------------------------------------------------------------------
@app.post("/transactions", status_code=status.HTTP_201_CREATED, tags=["Transactions"])
def create_transaction(
    payload: TransactionCreate,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Record a cash transaction and automatically update the target wallet balance."""
    try:
        with conn.cursor() as cur:
            transaction, updated_wallet = _record_cash_transaction(
                cur,
                wallet_id=payload.wallet_id,
                category_id=payload.category_id,
                tx_type=payload.type,
                amount=payload.amount,
                tx_date=payload.date,
                description=payload.description,
                ref_invoice_id=payload.ref_invoice_id,
                created_by=current_user["display_name"],
            )
        conn.commit()
    except pg_errors.ForeignKeyViolation as exc:
        conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_404_NOT_FOUND,
            detail="Referenced invoice (ref_invoice_id) was not found.",
        ) from exc
    except pg_errors.UniqueViolation as exc:
        conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=(
                f"Invoice #{payload.ref_invoice_id} already has a settlement transaction."
            ),
        ) from exc
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Transaction recorded and wallet balance updated.",
        "data": {
            "transaction": transaction,
            "wallet": updated_wallet,
        },
    }


@app.get("/transactions", tags=["Transactions"])
def list_transactions(
    tx_type: Optional[Literal["INCOME", "EXPENSE"]] = Query(
        default=None,
        alias="type",
        description="Optional filter by transaction type: INCOME or EXPENSE.",
    ),
    wallet_id: Optional[int] = Query(
        default=None, gt=0, description="Optional filter by wallet ID."
    ),
    category_id: Optional[int] = Query(
        default=None, gt=0, description="Optional filter by category ID."
    ),
    limit: Optional[int] = Query(
        default=None,
        ge=1,
        le=500,
        description="Limit the number of latest active transactions (e.g. 50 for Dashboard).",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve active cash transactions ordered from newest to oldest."""
    conditions: list[str] = ["t.deleted_at IS NULL"]
    params: list[Any] = []

    if tx_type is not None:
        conditions.append("t.type = %s")
        params.append(tx_type)
    if wallet_id is not None:
        conditions.append("t.wallet_id = %s")
        params.append(wallet_id)
    if category_id is not None:
        conditions.append("t.category_id = %s")
        params.append(category_id)

    where_clause = f"WHERE {' AND '.join(conditions)}" if conditions else ""
    limit_clause = "LIMIT %s" if limit is not None else ""
    if limit is not None:
        params.append(limit)

    query = f"""
        SELECT
            t.id,
            t.wallet_id,
            w.name AS wallet_name,
            COALESCE(w.wallet_group, 'FOUNDATION') AS wallet_group,
            t.category_id,
            c.name AS category_name,
            t.type,
            t.amount,
            t.date,
            t.description,
            t.ref_invoice_id,
            t.created_by,
            i.client_name AS ref_invoice_client_name,
            i.client_email AS ref_invoice_email,
            i.client_phone AS ref_invoice_client_phone,
            i.due_date AS ref_invoice_due_date,
            i.status AS ref_invoice_status,
            COALESCE(el.email_sent_count, 0)::int AS ref_invoice_email_sent_count,
            el.last_email_sent_at AS ref_invoice_last_email_sent_at
        FROM transactions t
        JOIN wallets w ON w.id = t.wallet_id
        JOIN categories c ON c.id = t.category_id
        LEFT JOIN invoices i ON i.id = t.ref_invoice_id AND i.deleted_at IS NULL
        LEFT JOIN (
            SELECT
                invoice_id,
                COUNT(*)::int AS email_sent_count,
                MAX(sent_at) AS last_email_sent_at
            FROM invoice_email_logs
            GROUP BY invoice_id
        ) el ON el.invoice_id = t.ref_invoice_id
        {where_clause}
        ORDER BY t.date DESC, t.id DESC
        {limit_clause};
    """

    with conn.cursor() as cur:
        cur.execute(query, tuple(params))
        rows = [TransactionDetailOut(**row) for row in cur.fetchall()]

    return {
        "status": "success",
        "count": len(rows),
        "data": rows,
    }


@app.put("/transactions/{transaction_id}", tags=["Transactions"])
def update_transaction(
    transaction_id: int,
    payload: TransactionUpdate,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Update a transaction by reversing its old wallet impact and applying the new one."""
    if transaction_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Transaction ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, wallet_id, category_id, type, amount, date, description, ref_invoice_id, created_by
                FROM transactions
                WHERE id = %s AND deleted_at IS NULL
                FOR UPDATE;
                """,
                (transaction_id,),
            )
            old_tx = cur.fetchone()
            if old_tx is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Transaction with ID {transaction_id} was not found.",
                )

            if old_tx["ref_invoice_id"] is not None and (
                payload.amount != old_tx["amount"] or payload.type != old_tx["type"]
            ):
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Amount and type of an invoice settlement transaction cannot be modified.",
                )

            _validate_category_for_type(cur, payload.category_id, payload.type)

            # Lock old and new wallets in ascending ID order to prevent deadlocks
            for wid in sorted({old_tx["wallet_id"], payload.wallet_id}):
                _lock_wallet_or_404(cur, wid)

            reverse_delta = -_signed_amount(old_tx["type"], old_tx["amount"])
            _apply_wallet_balance_delta(cur, old_tx["wallet_id"], reverse_delta)

            apply_delta = _signed_amount(payload.type, payload.amount)
            updated_wallet = _apply_wallet_balance_delta(
                cur, payload.wallet_id, apply_delta
            )

            cur.execute(
                """
                UPDATE transactions
                SET wallet_id = %s,
                    category_id = %s,
                    type = %s,
                    amount = %s,
                    date = %s,
                    description = COALESCE(%s, description)
                WHERE id = %s
                RETURNING id, wallet_id, category_id, type, amount, date, description, ref_invoice_id, created_by;
                """,
                (
                    payload.wallet_id,
                    payload.category_id,
                    payload.type,
                    payload.amount,
                    payload.date,
                    payload.description,
                    transaction_id,
                ),
            )
            updated_tx = TransactionOut(**cur.fetchone())

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Transaction updated and wallet balances recalculated.",
        "data": {
            "transaction": updated_tx,
            "wallet": updated_wallet,
        },
    }


@app.delete("/transactions/{transaction_id}", tags=["Transactions"])
def delete_transaction(
    transaction_id: int,
    invoice_action: Literal["unpaid", "delete"] = Query(
        default="unpaid",
        description=(
            "Action for the linked invoice when ref_invoice_id is present: "
            "'unpaid' (revert to UNPAID) or 'delete' (move invoice to Trash Bin)."
        ),
    ),
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Soft-delete a cash transaction (move to Trash Bin), reverse wallet balance, and handle linked invoice."""
    if transaction_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Transaction ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, wallet_id, category_id, type, amount, date, ref_invoice_id
                FROM transactions
                WHERE id = %s AND deleted_at IS NULL
                FOR UPDATE;
                """,
                (transaction_id,),
            )
            tx_row = cur.fetchone()
            if tx_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Transaction with ID {transaction_id} was not found.",
                )

            _lock_wallet_or_404(cur, tx_row["wallet_id"])

            ref_invoice_id = tx_row["ref_invoice_id"]
            inv_row = None
            if ref_invoice_id is not None:
                cur.execute(
                    "SELECT id, status, deleted_at FROM invoices WHERE id = %s FOR UPDATE;",
                    (ref_invoice_id,),
                )
                inv_row = cur.fetchone()

            reversal_delta = -_signed_amount(tx_row["type"], tx_row["amount"])
            updated_wallet = _apply_wallet_balance_delta(
                cur, tx_row["wallet_id"], reversal_delta
            )

            actor = current_user["display_name"]
            cur.execute(
                """
                UPDATE transactions
                SET deleted_at = NOW(), deleted_by = %s
                WHERE id = %s
                RETURNING id;
                """,
                (actor, transaction_id),
            )
            deleted = cur.fetchone()

            applied_invoice_action: Optional[str] = None
            if inv_row is not None:
                if invoice_action == "unpaid":
                    cur.execute(
                        "UPDATE invoices SET status = 'UNPAID', deleted_at = NULL, deleted_by = NULL WHERE id = %s;",
                        (ref_invoice_id,),
                    )
                else:
                    cur.execute(
                        """
                        UPDATE invoices
                        SET deleted_at = NOW(), deleted_by = %s
                        WHERE id = %s;
                        """,
                        (actor, ref_invoice_id),
                    )
                applied_invoice_action = invoice_action

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Transaction moved to Trash Bin and wallet balance reversed.",
        "data": {
            "deleted_transaction_id": deleted["id"],
            "wallet": updated_wallet,
            "ref_invoice_id": ref_invoice_id,
            "invoice_action": applied_invoice_action,
        },
    }


# ---------------------------------------------------------------------------
# Invoices & Receipts (Protected)
# ---------------------------------------------------------------------------
@app.post("/invoices", status_code=status.HTTP_201_CREATED, tags=["Invoices"])
def create_invoice(
    payload: InvoiceCreate,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Create a new UNPAID invoice along with its line items."""
    total_amount = sum((item.price for item in payload.items), Decimal("0.00"))
    if total_amount <= Decimal("0.00"):
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice total amount must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                INSERT INTO invoices (
                    client_name, client_email, client_phone, amount, due_date, status, created_by
                )
                VALUES (%s, %s, %s, %s, %s, 'UNPAID', %s)
                RETURNING id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at;
                """,
                (
                    payload.client_name,
                    payload.client_email,
                    payload.client_phone,
                    total_amount,
                    payload.due_date,
                    current_user["display_name"],
                ),
            )
            invoice_row = cur.fetchone()

            saved_items: list[InvoiceItemOut] = []
            for item in payload.items:
                cur.execute(
                    """
                    INSERT INTO invoice_items (invoice_id, description, price)
                    VALUES (%s, %s, %s)
                    RETURNING id, invoice_id, description, price;
                    """,
                    (invoice_row["id"], item.description, item.price),
                )
                saved_items.append(InvoiceItemOut(**cur.fetchone()))

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    invoice_detail = InvoiceDetailOut(**invoice_row, items=saved_items)
    return {
        "status": "success",
        "message": "Invoice created successfully.",
        "data": invoice_detail,
    }


@app.get("/invoices", tags=["Invoices"])
def list_invoices(
    invoice_status: Optional[Literal["UNPAID", "PAID"]] = Query(
        default=None,
        alias="status",
        description="Optional filter by invoice status: UNPAID or PAID.",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve active invoices along with their line items."""
    with conn.cursor() as cur:
        if invoice_status is not None:
            cur.execute(
                """
                SELECT
                    i.id,
                    i.client_name,
                    i.client_email,
                    i.client_phone,
                    i.amount,
                    i.due_date,
                    i.status,
                    i.created_by,
                    i.created_at,
                    COALESCE(el.email_sent_count, 0)::int AS email_sent_count,
                    el.last_email_sent_at
                FROM invoices i
                LEFT JOIN (
                    SELECT
                        invoice_id,
                        COUNT(*)::int AS email_sent_count,
                        MAX(sent_at) AS last_email_sent_at
                    FROM invoice_email_logs
                    GROUP BY invoice_id
                ) el ON el.invoice_id = i.id
                WHERE i.status = %s AND i.deleted_at IS NULL
                ORDER BY i.id DESC;
                """,
                (invoice_status,),
            )
        else:
            cur.execute(
                """
                SELECT
                    i.id,
                    i.client_name,
                    i.client_email,
                    i.client_phone,
                    i.amount,
                    i.due_date,
                    i.status,
                    i.created_by,
                    i.created_at,
                    COALESCE(el.email_sent_count, 0)::int AS email_sent_count,
                    el.last_email_sent_at
                FROM invoices i
                LEFT JOIN (
                    SELECT
                        invoice_id,
                        COUNT(*)::int AS email_sent_count,
                        MAX(sent_at) AS last_email_sent_at
                    FROM invoice_email_logs
                    GROUP BY invoice_id
                ) el ON el.invoice_id = i.id
                WHERE i.deleted_at IS NULL
                ORDER BY i.id DESC;
                """
            )
        invoice_rows = cur.fetchall()

        items_by_invoice: dict[int, list[InvoiceItemOut]] = {}
        if invoice_rows:
            invoice_ids = [row["id"] for row in invoice_rows]
            cur.execute(
                """
                SELECT id, invoice_id, description, price
                FROM invoice_items
                WHERE invoice_id = ANY(%s)
                ORDER BY id ASC;
                """,
                (invoice_ids,),
            )
            for item_row in cur.fetchall():
                item = InvoiceItemOut(**item_row)
                items_by_invoice.setdefault(item.invoice_id, []).append(item)

    result = [
        InvoiceDetailOut(**row, items=items_by_invoice.get(row["id"], []))
        for row in invoice_rows
    ]
    return {
        "status": "success",
        "count": len(result),
        "data": result,
    }


@app.delete("/invoices/{invoice_id}", tags=["Invoices"])
def delete_invoice(
    invoice_id: int,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Soft-delete an UNPAID invoice (move to Trash Bin; line items preserved for restore)."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, client_name, status
                FROM invoices
                WHERE id = %s AND deleted_at IS NULL
                FOR UPDATE;
                """,
                (invoice_id,),
            )
            inv_row = cur.fetchone()
            if inv_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Invoice with ID {invoice_id} was not found.",
                )

            if inv_row["status"] == "PAID":
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Paid invoices must be reversed from the corresponding cash transaction.",
                )

            cur.execute(
                """
                UPDATE invoices
                SET deleted_at = NOW(), deleted_by = %s
                WHERE id = %s
                RETURNING id;
                """,
                (current_user["display_name"], invoice_id),
            )
            deleted = cur.fetchone()

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Invoice #{deleted['id']} ({inv_row['client_name']}) moved to Trash Bin.",
        "data": {
            "deleted_invoice_id": deleted["id"],
        },
    }


@app.post("/invoices/{invoice_id}/pay", tags=["Invoices"])
def pay_invoice(
    invoice_id: int,
    payload: InvoicePayRequest,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Mark an invoice as PAID, record an INCOME transaction, and credit the chosen wallet."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at
                FROM invoices
                WHERE id = %s AND deleted_at IS NULL
                FOR UPDATE;
                """,
                (invoice_id,),
            )
            invoice_row = cur.fetchone()
            if invoice_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Invoice with ID {invoice_id} was not found.",
                )

            if invoice_row["status"] == "PAID":
                raise HTTPException(
                    status_code=status.HTTP_409_CONFLICT,
                    detail=f"Invoice #{invoice_id} is already marked as PAID.",
                )

            if invoice_row["amount"] <= Decimal("0.00"):
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Invoice amount must be greater than 0 to process payment.",
                )

            cur.execute(
                """
                UPDATE invoices
                SET status = 'PAID'
                WHERE id = %s
                RETURNING id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at;
                """,
                (invoice_id,),
            )
            paid_invoice = InvoiceOut(**cur.fetchone())

            transaction, updated_wallet = _record_cash_transaction(
                cur,
                wallet_id=payload.wallet_id,
                category_id=payload.category_id,
                tx_type="INCOME",
                amount=paid_invoice.amount,
                tx_date=payload.date,
                ref_invoice_id=invoice_id,
                created_by=current_user["display_name"],
            )

        conn.commit()
    except pg_errors.UniqueViolation as exc:
        conn.rollback()
        raise HTTPException(
            status_code=status.HTTP_409_CONFLICT,
            detail=f"Invoice #{invoice_id} already has a settlement transaction.",
        ) from exc
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Invoice marked as PAID, income transaction recorded, and wallet credited.",
        "data": {
            "invoice": paid_invoice,
            "transaction": transaction,
            "wallet": updated_wallet,
        },
    }


def _pdf_text(value: Any) -> str:
    """Sanitize text to Latin-1 compatible characters for core PDF fonts."""
    text = str(value or "")
    replacements = {
        "\u2014": "-",
        "\u2013": "-",
        "\u2018": "'",
        "\u2019": "'",
        "\u201c": '"',
        "\u201d": '"',
        "\u2022": "*",
        "\u2026": "...",
    }
    for src_ch, dst_ch in replacements.items():
        text = text.replace(src_ch, dst_ch)
    return text.encode("latin-1", "replace").decode("latin-1")


def _format_idr(amount: Decimal) -> str:
    """Format monetary Decimal into clean IDR string for PDF tables."""
    quantized = Decimal(amount or 0)
    if quantized == quantized.to_integral_value():
        return f"Rp {quantized:,.0f}"
    return f"Rp {quantized:,.2f}"


def _build_invoice_pdf_bytes(
    invoice: dict[str, Any],
    items: list[dict[str, Any]],
    settings: SchoolSettingsOut,
) -> tuple[bytes, str]:
    """Render an A4 English Invoice (INV-xxxxxx) or Official Receipt (RCP-xxxxxx) PDF."""
    try:
        from fpdf import FPDF
        from fpdf.enums import XPos, YPos
    except ImportError as exc:
        raise HTTPException(
            status_code=status.HTTP_500_INTERNAL_SERVER_ERROR,
            detail="The 'fpdf2' library is not installed. Run: pip install fpdf2",
        ) from exc

    inv_id = int(invoice["id"])
    is_paid = invoice["status"] == "PAID"
    doc_no = f"RCP-{inv_id:06d}" if is_paid else f"INV-{inv_id:06d}"
    doc_title = "OFFICIAL RECEIPT" if is_paid else "INVOICE"
    status_label = "PAID" if is_paid else "UNPAID"

    created_val = invoice.get("created_at")
    if isinstance(created_val, datetime):
        issue_date_str = created_val.strftime("%d %b %Y")
    elif isinstance(created_val, dt_date):
        issue_date_str = created_val.strftime("%d %b %Y")
    else:
        issue_date_str = dt_date.today().strftime("%d %b %Y")

    due_val = invoice.get("due_date")
    due_date_str = due_val.strftime("%d %b %Y") if hasattr(due_val, "strftime") else str(due_val or "-")

    pdf = FPDF(orientation="P", unit="mm", format="A4")
    pdf.set_margins(15, 15, 15)
    pdf.set_auto_page_break(auto=True, margin=18)
    pdf.add_page()

    # 1. Letterhead (Kop Surat) with proportional logo sizing and dynamic text column
    logo_path = BASE_DIR / CONVERTED_LOGO_FILENAME
    if not logo_path.exists():
        logo_path = prepare_school_logo() or Path("")

    logo_x = 15.0
    logo_y = 14.0
    logo_w = 0.0
    logo_h = 0.0
    text_x = 15.0

    if logo_path and logo_path.exists():
        img_w, img_h = 245, 100
        try:
            from PIL import Image

            with Image.open(logo_path) as im:
                if im.width > 0 and im.height > 0:
                    img_w, img_h = im.width, im.height
        except Exception:
            img_w, img_h = 245, 100

        max_logo_w = 48.0
        logo_h = 18.0
        logo_w = logo_h * (img_w / img_h)
        if logo_w > max_logo_w:
            logo_w = max_logo_w
            logo_h = logo_w * (img_h / img_w)

        try:
            pdf.image(str(logo_path), x=logo_x, y=logo_y, w=logo_w, h=logo_h)
            text_x = logo_x + logo_w + 6.0
        except Exception:
            logo_w = 0.0
            logo_h = 0.0
            text_x = 15.0

    text_w = max(40.0, 195.0 - text_x)

    pdf.set_xy(text_x, logo_y)
    pdf.set_font("Helvetica", "B", 15)
    pdf.set_text_color(15, 23, 42)
    pdf.multi_cell(text_w, 6.5, _pdf_text(settings.school_name))

    pdf.set_x(text_x)
    pdf.set_font("Helvetica", "B", 10)
    pdf.set_text_color(67, 56, 202)
    foundation_label = (settings.foundation_name or "").strip() or DEFAULT_SCHOOL_SETTINGS["foundation_name"]
    pdf.multi_cell(text_w, 5.0, _pdf_text(foundation_label))

    pdf.set_font("Helvetica", "", 8.5)
    pdf.set_text_color(71, 85, 105)
    if settings.school_address:
        pdf.set_x(text_x)
        pdf.multi_cell(text_w, 4.2, _pdf_text(settings.school_address))

    contact_parts = []
    if settings.school_phone:
        contact_parts.append(f"Phone / WA: {settings.school_phone}")
    if settings.school_email:
        contact_parts.append(f"Email: {settings.school_email}")
    if contact_parts:
        pdf.set_x(text_x)
        pdf.multi_cell(text_w, 4.2, _pdf_text(" | ".join(contact_parts)))

    header_bottom_y = max(logo_y + logo_h, pdf.get_y()) + 5.0
    pdf.set_draw_color(203, 213, 225)
    pdf.set_line_width(0.4)
    pdf.line(15.0, header_bottom_y, 195.0, header_bottom_y)

    # 2. Document Title & Status Badge
    title_y = header_bottom_y + 7.0
    pdf.set_xy(15.0, title_y)
    pdf.set_font("Helvetica", "B", 18)
    pdf.set_text_color(15, 23, 42)
    pdf.cell(125.0, 9.0, doc_title)

    # Status Pill
    pdf.set_xy(155.0, title_y + 0.5)
    pdf.set_font("Helvetica", "B", 10)
    if is_paid:
        pdf.set_fill_color(220, 252, 231)
        pdf.set_text_color(21, 128, 61)
    else:
        pdf.set_fill_color(254, 243, 199)
        pdf.set_text_color(180, 83, 9)
    pdf.cell(40.0, 8.0, status_label, border=0, align="C", fill=True, new_x=XPos.LMARGIN, new_y=YPos.NEXT)

    # 3. Dynamic-Height Bill To (Left) & Document Metadata (Right)
    meta_top_y = title_y + 13.0
    bill_box_x = 15.0
    bill_box_w = 98.0
    bill_pad_x = 3.5
    bill_inner_w = bill_box_w - (2 * bill_pad_x)

    det_box_x = 117.0
    det_box_w = 78.0
    det_pad_x = 3.5

    client_name_text = _pdf_text(invoice["client_name"])
    email_text = _pdf_text(f"Email: {invoice['client_email']}") if invoice.get("client_email") else ""
    phone_text = _pdf_text(f"WhatsApp: {invoice['client_phone']}") if invoice.get("client_phone") else ""

    pdf.set_font("Helvetica", "B", 10.5)
    name_lines = pdf.multi_cell(bill_inner_w, 5.2, client_name_text, dry_run=True, output="LINES")
    left_text_h = max(1, len(name_lines)) * 5.2

    pdf.set_font("Helvetica", "", 9.0)
    email_lines: list[str] = []
    if email_text:
        email_lines = pdf.multi_cell(bill_inner_w, 4.6, email_text, dry_run=True, output="LINES")
        left_text_h += max(1, len(email_lines)) * 4.6
    phone_lines: list[str] = []
    if phone_text:
        phone_lines = pdf.multi_cell(bill_inner_w, 4.6, phone_text, dry_run=True, output="LINES")
        left_text_h += max(1, len(phone_lines)) * 4.6

    details_rows = [
        ("Document No:", doc_no),
        ("Issue Date:", issue_date_str),
        ("Due Date:", due_date_str),
        ("Status:", status_label),
    ]
    right_text_h = len(details_rows) * 5.2
    meta_header_h = 7.5
    meta_box_h = meta_header_h + max(left_text_h, right_text_h) + 3.5

    pdf.set_fill_color(248, 250, 252)
    pdf.set_draw_color(226, 232, 240)
    pdf.set_line_width(0.3)
    pdf.rect(bill_box_x, meta_top_y, bill_box_w, meta_box_h, style="DF")
    pdf.rect(det_box_x, meta_top_y, det_box_w, meta_box_h, style="DF")

    pdf.set_xy(bill_box_x + bill_pad_x, meta_top_y + 2.5)
    pdf.set_font("Helvetica", "B", 8.0)
    pdf.set_text_color(100, 116, 139)
    pdf.cell(bill_inner_w, 4.0, "BILL TO")

    pdf.set_xy(det_box_x + det_pad_x, meta_top_y + 2.5)
    pdf.cell(det_box_w - (2 * det_pad_x), 4.0, "DOCUMENT DETAILS")

    cur_left_y = meta_top_y + meta_header_h
    pdf.set_xy(bill_box_x + bill_pad_x, cur_left_y)
    pdf.set_font("Helvetica", "B", 10.5)
    pdf.set_text_color(15, 23, 42)
    pdf.multi_cell(bill_inner_w, 5.2, client_name_text)

    pdf.set_font("Helvetica", "", 9.0)
    pdf.set_text_color(71, 85, 105)
    if email_text:
        pdf.set_x(bill_box_x + bill_pad_x)
        pdf.multi_cell(bill_inner_w, 4.6, email_text)
    if phone_text:
        pdf.set_x(bill_box_x + bill_pad_x)
        pdf.multi_cell(bill_inner_w, 4.6, phone_text)

    right_y = meta_top_y + meta_header_h
    label_w = 27.0
    val_w = det_box_w - (2 * det_pad_x) - label_w
    for label, val in details_rows:
        pdf.set_xy(det_box_x + det_pad_x, right_y)
        pdf.set_font("Helvetica", "", 9.0)
        pdf.set_text_color(100, 116, 139)
        pdf.cell(label_w, 5.2, label)
        pdf.set_font("Helvetica", "B", 9.0)
        pdf.set_text_color(15, 23, 42)
        pdf.cell(val_w, 5.2, _pdf_text(val), align="R")
        right_y += 5.2

    # 4. Line Items Table (Total Width = 180mm)
    table_y = meta_top_y + meta_box_h + 7.0
    pdf.set_xy(15.0, table_y)
    pdf.set_fill_color(30, 41, 59)
    pdf.set_text_color(255, 255, 255)
    pdf.set_font("Helvetica", "B", 9.5)

    col_widths = [12.0, 88.0, 14.0, 33.0, 33.0]
    pdf.cell(col_widths[0], 8.5, "No", border=0, align="C", fill=True)
    pdf.cell(col_widths[1], 8.5, "Description", border=0, align="L", fill=True)
    pdf.cell(col_widths[2], 8.5, "Qty", border=0, align="C", fill=True)
    pdf.cell(col_widths[3], 8.5, "Unit Price (IDR)", border=0, align="R", fill=True)
    pdf.cell(col_widths[4], 8.5, "Subtotal (IDR)", border=0, align="R", fill=True, new_x=XPos.LMARGIN, new_y=YPos.NEXT)

    pdf.set_font("Helvetica", "", 9.5)
    pdf.set_draw_color(226, 232, 240)
    if items:
        for idx, item in enumerate(items, start=1):
            row_fill = idx % 2 == 0
            if row_fill:
                pdf.set_fill_color(248, 250, 252)
            else:
                pdf.set_fill_color(255, 255, 255)

            price_str = _format_idr(Decimal(item["price"]))
            pdf.set_x(15.0)
            pdf.set_text_color(15, 23, 42)
            pdf.cell(col_widths[0], 8.0, str(idx), border="B", align="C", fill=True)
            pdf.cell(col_widths[1], 8.0, _pdf_text(item["description"])[:60], border="B", align="L", fill=True)
            pdf.cell(col_widths[2], 8.0, "1", border="B", align="C", fill=True)
            pdf.cell(col_widths[3], 8.0, price_str, border="B", align="R", fill=True)
            pdf.cell(col_widths[4], 8.0, price_str, border="B", align="R", fill=True, new_x=XPos.LMARGIN, new_y=YPos.NEXT)
    else:
        pdf.set_x(15.0)
        pdf.cell(180.0, 8.0, "No line items recorded.", border="B", align="C", new_x=XPos.LMARGIN, new_y=YPos.NEXT)

    # Total Amount Row
    pdf.ln(1.5)
    pdf.set_x(15.0)
    if is_paid:
        pdf.set_fill_color(236, 253, 245)
        pdf.set_text_color(6, 95, 70)
    else:
        pdf.set_fill_color(238, 242, 255)
        pdf.set_text_color(30, 41, 59)
    pdf.set_font("Helvetica", "B", 10.5)
    pdf.cell(col_widths[0] + col_widths[1] + col_widths[2] + col_widths[3], 10.0, "Total Amount (IDR)", border=0, align="R", fill=True)
    pdf.cell(col_widths[4], 10.0, _format_idr(Decimal(invoice["amount"])), border=0, align="R", fill=True, new_x=XPos.LMARGIN, new_y=YPos.NEXT)

    # 5. Dynamic-Height Payment Information Box & Footer Note
    if settings.bank_details:
        pay_box_x = 15.0
        pay_box_w = 180.0
        pay_pad_x = 4.0
        pay_inner_w = pay_box_w - (2 * pay_pad_x)
        pay_title_h = 7.5
        pay_line_h = 5.0
        pay_bottom_pad = 3.5

        bank_text = _pdf_text(settings.bank_details)
        pdf.set_font("Helvetica", "", 9.0)
        bank_lines = pdf.multi_cell(
            pay_inner_w, pay_line_h, bank_text, dry_run=True, output="LINES"
        )
        bank_content_h = max(1, len(bank_lines)) * pay_line_h
        pay_box_h = pay_title_h + bank_content_h + pay_bottom_pad

        pay_box_y = pdf.get_y() + 8.0
        if pay_box_y + pay_box_h > pdf.page_break_trigger:
            pdf.add_page()
            pay_box_y = 15.0

        pdf.set_fill_color(248, 250, 252)
        pdf.set_draw_color(203, 213, 225)
        pdf.set_line_width(0.3)
        pdf.rect(pay_box_x, pay_box_y, pay_box_w, pay_box_h, style="DF")

        pdf.set_xy(pay_box_x + pay_pad_x, pay_box_y + 2.5)
        pdf.set_font("Helvetica", "B", 9.0)
        pdf.set_text_color(51, 65, 85)
        pdf.cell(pay_inner_w, 4.5, "PAYMENT INFORMATION")

        pdf.set_xy(pay_box_x + pay_pad_x, pay_box_y + pay_title_h)
        pdf.set_font("Helvetica", "", 9.0)
        pdf.set_text_color(71, 85, 105)
        pdf.multi_cell(pay_inner_w, pay_line_h, bank_text)
        pdf.set_y(pay_box_y + pay_box_h)

    if settings.footer_note:
        pdf.ln(8.0)
        pdf.set_x(15.0)
        pdf.set_font("Helvetica", "I", 9.0)
        pdf.set_text_color(100, 116, 139)
        pdf.multi_cell(180.0, 5.0, _pdf_text(settings.footer_note), align="C")

    return bytes(pdf.output()), doc_no


# ---------------------------------------------------------------------------
# Zoho Books Style Email Sending & Automatic Due-Date Reminders
# ---------------------------------------------------------------------------
EmailTypeLiteral = Literal["INVOICE", "RECEIPT", "APPROACHING", "DUE_TODAY", "OVERDUE"]


def _format_rupiah_id(value: Decimal) -> str:
    """Format Decimal IDR amount using Indonesian separators (e.g. Rp 750.000)."""
    quantized = value.quantize(Decimal("0.01"))
    whole = int(quantized)
    cents = int(abs((quantized - Decimal(whole)) * 100))
    whole_str = f"{abs(whole):,}".replace(",", ".")
    sign = "-" if quantized < 0 else ""
    if cents:
        return f"{sign}Rp {whole_str},{cents:02d}"
    return f"{sign}Rp {whole_str}"


def _format_date_en(value: Any) -> str:
    """Format date/datetime cleanly in English (e.g. 02 Dec 2026)."""
    if isinstance(value, datetime):
        return value.date().strftime("%d %b %Y")
    if isinstance(value, dt_date):
        return value.strftime("%d %b %Y")
    return str(value or "-")


def _normalize_wa_phone(raw_phone: Optional[str]) -> str:
    """Normalize local Indonesian phone number into wa.me digits (e.g. 62812...)."""
    digits = re.sub(r"\D+", "", raw_phone or "")
    if not digits:
        return ""
    if digits.startswith("0"):
        digits = f"62{digits[1:]}"
    elif digits.startswith("8"):
        digits = f"62{digits}"
    return digits if len(digits) >= 9 else ""


def _compose_zoho_email(
    invoice: dict[str, Any],
    settings_raw: dict[str, Any],
    email_type: EmailTypeLiteral,
    items: Optional[list[dict[str, Any]]] = None,
) -> tuple[str, str, str]:
    """Build structured 600px full-English administrative HTML + synchronized plain-text email."""
    inv_id = int(invoice["id"])
    total_amount = Decimal(invoice.get("amount") or 0)
    school_name = (settings_raw.get("school_name") or DEFAULT_SCHOOL_SETTINGS["school_name"]).strip()
    foundation_name = (
        settings_raw.get("foundation_name") or DEFAULT_SCHOOL_SETTINGS["foundation_name"]
    ).strip()
    subtitle_address = (
        settings_raw.get("school_address") or DEFAULT_SCHOOL_SETTINGS["school_address"]
    ).strip()

    client_name = (invoice.get("client_name") or "Parent / Guardian").strip()
    is_receipt = email_type == "RECEIPT"
    is_reminder = email_type in ("APPROACHING", "DUE_TODAY", "OVERDUE")
    doc_no = f"RCP-{inv_id:06d}" if is_receipt else f"INV-{inv_id:06d}"

    created_val = invoice.get("created_at")
    issue_date_str = (
        _format_date_en(created_val)
        if isinstance(created_val, (datetime, dt_date))
        else _format_date_en(dt_date.today())
    )
    due_date_str = _format_date_en(invoice.get("due_date"))

    raw_paid = Decimal(invoice.get("paid_amount") or 0)
    if is_receipt or str(invoice.get("status") or "").upper() == "PAID":
        paid_amount = max(total_amount, raw_paid)
        remaining_amount = Decimal("0.00")
    else:
        paid_amount = max(Decimal("0.00"), min(raw_paid, total_amount))
        remaining_amount = max(Decimal("0.00"), total_amount - paid_amount)

    hero_label = (
        "TOTAL PAID"
        if is_receipt
        else ("BALANCE DUE" if paid_amount > 0 else "TOTAL AMOUNT")
    )
    hero_amount_val = paid_amount if is_receipt else remaining_amount
    hero_amount_str = _format_rupiah_id(hero_amount_val)
    total_amount_str = _format_rupiah_id(total_amount)
    paid_amount_str = _format_rupiah_id(paid_amount)
    remaining_amount_str = _format_rupiah_id(remaining_amount)

    # Clean English subject lines & visual status badges
    if is_receipt:
        subject = f"Receipt - #{doc_no} ({school_name})"
        badge_text = "PAID"
        badge_bg, badge_fg, badge_border = "#dcfce7", "#166534", "#86efac"
        hero_bg, hero_border, hero_accent = "#ecfdf5", "#a7f3d0", "#047857"
    elif email_type == "OVERDUE":
        subject = f"Reminder - #{doc_no} ({school_name})"
        badge_text = "OVERDUE"
        badge_bg, badge_fg, badge_border = "#fee2e2", "#991b1b", "#fca5a5"
        hero_bg, hero_border, hero_accent = "#fff1f2", "#fecdd3", "#be123c"
    elif email_type == "DUE_TODAY":
        subject = f"Reminder - #{doc_no} ({school_name})"
        badge_text = "DUE TODAY"
        badge_bg, badge_fg, badge_border = "#fee2e2", "#991b1b", "#fca5a5"
        hero_bg, hero_border, hero_accent = "#fff1f2", "#fecdd3", "#be123c"
    elif email_type == "APPROACHING":
        subject = f"Reminder - #{doc_no} ({school_name})"
        badge_text = "UNPAID"
        badge_bg, badge_fg, badge_border = "#fef3c7", "#92400e", "#fcd34d"
        hero_bg, hero_border, hero_accent = "#fffbeb", "#fde68a", "#b45309"
    else:
        subject = f"Invoice #{doc_no} - {school_name}"
        badge_text = "UNPAID"
        badge_bg, badge_fg, badge_border = "#fef3c7", "#92400e", "#fcd34d"
        hero_bg, hero_border, hero_accent = "#eef2ff", "#c7d2fe", "#4338ca"

    intro_messages = {
        "INVOICE": (
            f"Please find below the details of your school administration invoice from {school_name}. "
            "The official PDF invoice is attached to this email for your records."
        ),
        "APPROACHING": (
            f"This is a friendly reminder regarding your administration invoice from {school_name}, "
            "which is approaching its scheduled due date."
        ),
        "DUE_TODAY": (
            f"This is a friendly reminder regarding your administration invoice from {school_name}, "
            "which is due today."
        ),
        "OVERDUE": (
            f"This is a gentle reminder regarding your administration invoice from {school_name}, "
            "which is past its scheduled due date."
        ),
        "RECEIPT": (
            f"Thank you for your payment. Your transaction has been recorded as paid in full at {school_name}. "
            "Below is your payment summary, and the official PDF receipt is attached to this email."
        ),
    }
    intro_text = intro_messages[email_type]

    email_payment_note = (
        settings_raw.get("email_payment_note")
        or DEFAULT_SCHOOL_SETTINGS.get("email_payment_note")
        or ""
    ).strip()
    email_reminder_note = (
        settings_raw.get("email_reminder_note")
        or DEFAULT_SCHOOL_SETTINGS.get("email_reminder_note")
        or ""
    ).strip()
    email_footer_note = (
        settings_raw.get("email_footer_note")
        or DEFAULT_SCHOOL_SETTINGS.get("email_footer_note")
        or ""
    ).strip()

    # Build normalized line items from invoice_items (fallback to single summary line)
    normalized_items: list[dict[str, Any]] = []
    for raw_item in items or []:
        desc = str(raw_item.get("description") or "School Administration Fee").strip()
        qty_raw = raw_item.get("qty") if raw_item.get("qty") is not None else raw_item.get("quantity")
        try:
            qty = max(1, int(qty_raw)) if qty_raw is not None else 1
        except (TypeError, ValueError):
            qty = 1
        unit_price = Decimal(raw_item.get("price") or raw_item.get("unit_price") or 0)
        subtotal = Decimal(raw_item.get("subtotal")) if raw_item.get("subtotal") is not None else (unit_price * qty)
        normalized_items.append(
            {
                "description": desc,
                "qty": qty,
                "unit_price": unit_price,
                "subtotal": subtotal,
            }
        )

    if not normalized_items:
        normalized_items.append(
            {
                "description": "School Administration Fee",
                "qty": 1,
                "unit_price": total_amount,
                "subtotal": total_amount,
            }
        )

    item_rows_html_parts: list[str] = []
    item_lines_plain: list[str] = []
    for idx, it in enumerate(normalized_items, start=1):
        unit_str = _format_rupiah_id(it["unit_price"])
        sub_str = _format_rupiah_id(it["subtotal"])
        row_bg = "#ffffff" if idx % 2 == 1 else "#f8fafc"
        item_rows_html_parts.append(
            f"""
            <tr style="background:{row_bg};">
              <td style="padding:10px 8px;border-bottom:1px solid #e2e8f0;color:#64748b;text-align:center;font-size:13px;">{idx}</td>
              <td style="padding:10px 8px;border-bottom:1px solid #e2e8f0;color:#0f172a;font-weight:500;font-size:13px;">{html_escape(it['description'])}</td>
              <td style="padding:10px 8px;border-bottom:1px solid #e2e8f0;color:#475569;text-align:center;font-size:13px;">{it['qty']}</td>
              <td style="padding:10px 8px;border-bottom:1px solid #e2e8f0;color:#475569;text-align:right;white-space:nowrap;font-size:13px;">{html_escape(unit_str)}</td>
              <td style="padding:10px 8px;border-bottom:1px solid #e2e8f0;color:#0f172a;font-weight:600;text-align:right;white-space:nowrap;font-size:13px;">{html_escape(sub_str)}</td>
            </tr>"""
        )
        item_lines_plain.append(
            f"  {idx}. {it['description']} ({it['qty']} x {unit_str}) = {sub_str}"
        )

    items_rows_html = "".join(item_rows_html_parts)
    items_plain_block = "\n".join(item_lines_plain)

    # Totals summary rows (HTML & plain)
    summary_totals_html = f"""
      <tr>
        <td colspan="4" style="padding:8px;text-align:right;color:#475569;font-size:13px;">Total Amount</td>
        <td style="padding:8px;text-align:right;color:#0f172a;font-weight:600;white-space:nowrap;font-size:13px;">{html_escape(total_amount_str)}</td>
      </tr>"""
    summary_totals_plain = [f"Total Amount   : {total_amount_str}"]

    if paid_amount > 0 or is_receipt:
        summary_totals_html += f"""
      <tr>
        <td colspan="4" style="padding:6px 8px;text-align:right;color:#047857;font-size:13px;">Amount Paid</td>
        <td style="padding:6px 8px;text-align:right;color:#047857;font-weight:600;white-space:nowrap;font-size:13px;">{html_escape(paid_amount_str)}</td>
      </tr>"""
        summary_totals_plain.append(f"Amount Paid    : {paid_amount_str}")

    if not is_receipt:
        summary_totals_html += f"""
      <tr style="background:#f8fafc;">
        <td colspan="4" style="padding:10px 8px;border-top:1px solid #cbd5e1;text-align:right;color:#0f172a;font-weight:700;font-size:14px;">Balance Due</td>
        <td style="padding:10px 8px;border-top:1px solid #cbd5e1;text-align:right;color:{hero_accent};font-weight:700;white-space:nowrap;font-size:14px;">{html_escape(remaining_amount_str)}</td>
      </tr>"""
        summary_totals_plain.append(f"Balance Due    : {remaining_amount_str}")
    else:
        summary_totals_html += """
      <tr style="background:#ecfdf5;">
        <td colspan="4" style="padding:10px 8px;border-top:1px solid #a7f3d0;text-align:right;color:#166534;font-weight:700;font-size:14px;">Payment Status</td>
        <td style="padding:10px 8px;border-top:1px solid #a7f3d0;text-align:right;color:#166534;font-weight:700;font-size:14px;">Paid in Full</td>
      </tr>"""
        summary_totals_plain.append("Payment Status : Paid in Full")

    # Payment instructions & confirmation box (only for unpaid / reminder)
    payment_info_raw = (
        settings_raw.get("payment_instructions")
        or settings_raw.get("bank_details")
        or settings_raw.get("bank_info")
        or DEFAULT_SCHOOL_SETTINGS["bank_details"]
    ).strip()
    pdf_footer_raw = (
        settings_raw.get("invoice_notes")
        or settings_raw.get("footer_note")
        or settings_raw.get("invoice_footer")
        or ""
    ).strip()
    closing_note_raw = email_footer_note or pdf_footer_raw

    school_phone_raw = (settings_raw.get("school_phone") or "").strip()
    wa_digits = _normalize_wa_phone(school_phone_raw)
    reply_email = (
        settings_raw.get("school_email") or settings_raw.get("smtp_email") or ""
    ).strip()

    reminder_note_html = ""
    reminder_note_plain = ""
    if is_reminder and email_reminder_note:
        reminder_note_html = (
            f'<div style="margin:0 0 18px 0;padding:12px 14px;background:#fffbeb;border-left:4px solid #f59e0b;border-radius:6px;font-size:13px;color:#78350f;">'
            f"{html_escape(email_reminder_note).replace(chr(10), '<br />')}"
            f"</div>"
        )
        reminder_note_plain = f"{email_reminder_note}\n\n"

    if not is_receipt:
        payment_lines_html = html_escape(payment_info_raw).replace("\n", "<br />")
        payment_note_html = (
            f'<p style="margin:10px 0 0 0;font-size:13px;color:#334155;">{html_escape(email_payment_note).replace(chr(10), "<br />")}</p>'
            if email_payment_note
            else ""
        )
        payment_note_plain = f"\n{email_payment_note}\n" if email_payment_note else "\n"

        if wa_digits:
            wa_message = url_quote(
                f"Hello {school_name} Admin, I would like to confirm payment for invoice {doc_no} under {client_name}."
            )
            wa_href = f"https://wa.me/{wa_digits}?text={wa_message}"
            confirm_html = (
                f'<div style="margin-top:14px;">'
                f'<a href="{wa_href}" style="display:inline-block;background:#059669;color:#ffffff;text-decoration:none;font-size:13px;font-weight:600;padding:10px 16px;border-radius:8px;">'
                f"Confirm Payment via WhatsApp</a>"
                f"</div>"
            )
            confirm_plain = (
                f"Confirm payment via WhatsApp ({school_phone_raw}): {wa_href}"
            )
        else:
            reply_label = html_escape(reply_email) if reply_email else "this email"
            confirm_html = (
                '<p style="margin:10px 0 0 0;font-size:13px;color:#334155;">'
                f"After completing the transfer, please reply directly to this email (<strong>{reply_label}</strong>) with your proof of payment attached."
                "</p>"
            )
            confirm_plain = (
                f"Please confirm your payment by replying to this email ({reply_email or 'Reply-To'}) with your transfer receipt."
            )

        disregard_text = "If you have already made this payment, please kindly disregard this reminder."
        disregard_html = (
            f'<p style="margin:16px 0 0 0;font-size:13px;color:#475569;">{disregard_text}</p>'
            if is_reminder
            else ""
        )
        disregard_plain = f"\n{disregard_text}\n" if is_reminder else ""

        payment_box_html = f"""
        <div style="margin-top:20px;padding:16px;background:#f8fafc;border:1px solid #e2e8f0;border-radius:10px;">
          <div style="font-size:12px;font-weight:700;letter-spacing:0.4px;color:#0f172a;margin-bottom:8px;">PAYMENT &amp; CONFIRMATION INSTRUCTIONS</div>
          <div style="font-size:13px;color:#334155;line-height:1.55;">{payment_lines_html}</div>
          {payment_note_html}
          <p style="margin:10px 0 0 0;font-size:13px;color:#475569;">
            Please include invoice number <strong>{html_escape(doc_no)}</strong> in the transfer reference for faster verification.
          </p>
          {confirm_html}
        </div>
        {disregard_html}"""

        payment_box_plain = (
            f"\nPAYMENT & CONFIRMATION INSTRUCTIONS:\n"
            f"{payment_info_raw}"
            f"{payment_note_plain}"
            f"Please include invoice number {doc_no} in the transfer reference for faster verification.\n"
            f"{confirm_plain}\n"
            f"{disregard_plain}"
        )
    else:
        payment_box_html = f"""
        <div style="margin-top:20px;padding:14px 16px;background:#ecfdf5;border:1px solid #a7f3d0;border-radius:10px;font-size:13px;color:#065f46;">
          Your payment has been recorded as paid in full in {html_escape(school_name)}'s administration system. The official PDF receipt is attached to this email for your records.
        </div>"""
        payment_box_plain = (
            f"\nNote:\nYour payment has been recorded as paid in full in {school_name}'s administration system. "
            "The official PDF receipt is attached for your records.\n"
        )

    closing_note_html = (
        f'<p style="margin:16px 0 0 0;font-size:13px;color:#475569;font-style:italic;">{html_escape(closing_note_raw).replace(chr(10), "<br />")}</p>'
        if closing_note_raw
        else ""
    )
    closing_note_plain = f"\n{closing_note_raw}\n" if closing_note_raw else ""

    doc_label_title = "RECEIPT#" if is_receipt else "INVOICE#"
    due_row_html = (
        f'<div style="font-size:12px;color:#475569;margin-top:4px;">DATED: <strong style="color:#0f172a;">{html_escape(issue_date_str)}</strong></div>'
        if is_receipt
        else (
            f'<div style="font-size:12px;color:#475569;margin-top:4px;">DATED: <strong style="color:#0f172a;">{html_escape(issue_date_str)}</strong></div>'
            f'<div style="font-size:12px;color:#475569;margin-top:4px;">DUE DATE: <strong style="color:{hero_accent};">{html_escape(due_date_str)}</strong></div>'
        )
    )

    plain_header_meta = (
        f"RECEIPT# : {doc_no}\n"
        f"DATED    : {issue_date_str}"
        if is_receipt
        else (
            f"INVOICE# : {doc_no}\n"
            f"DATED    : {issue_date_str}\n"
            f"DUE DATE : {due_date_str}"
        )
    )

    plain_body = (
        f"{foundation_name.upper()}\n"
        f"{school_name} - {subtitle_address}\n"
        f"Status: {badge_text}\n\n"
        f"Dear {client_name},\n\n"
        f"{intro_text}\n\n"
        f"{reminder_note_plain}"
        f"{plain_header_meta}\n"
        f"{hero_label} : {hero_amount_str}\n\n"
        f"Invoice Items:\n"
        f"{items_plain_block}\n\n"
        + "\n".join(summary_totals_plain)
        + "\n"
        + payment_box_plain
        + closing_note_plain
        + f"\nBest regards,\n"
        f"Finance & Administration\n"
        f"{school_name} - {foundation_name}\n"
        f"Portal: https://tec-accounting.my.id\n"
    )

    html_body = f"""<!DOCTYPE html>
<html lang="en">
  <body style="margin:0;padding:24px 12px;background-color:#f4f6f9;font-family:Arial,Helvetica,sans-serif;color:#0f172a;">
    <table role="presentation" cellpadding="0" cellspacing="0" width="100%" style="max-width:600px;margin:0 auto;background:#ffffff;border:1px solid #e2e8f0;border-radius:12px;overflow:hidden;">
      <tr>
        <td style="padding:22px 24px;border-bottom:1px solid #e2e8f0;background:#ffffff;">
          <table role="presentation" cellpadding="0" cellspacing="0" width="100%">
            <tr>
              <td style="vertical-align:top;">
                <div style="font-size:11px;font-weight:700;letter-spacing:0.6px;color:#4f46e5;">{html_escape(foundation_name.upper())}</div>
                <div style="font-size:20px;font-weight:700;color:#0f172a;margin-top:3px;">{html_escape(school_name)}</div>
                <div style="font-size:12px;color:#64748b;margin-top:2px;">{html_escape(subtitle_address)}</div>
              </td>
              <td style="vertical-align:top;text-align:right;white-space:nowrap;">
                <span style="display:inline-block;padding:5px 12px;border-radius:999px;background:{badge_bg};color:{badge_fg};border:1px solid {badge_border};font-size:11px;font-weight:700;letter-spacing:0.4px;">
                  {html_escape(badge_text)}
                </span>
              </td>
            </tr>
          </table>
        </td>
      </tr>
      <tr>
        <td style="padding:24px;font-size:14px;line-height:1.6;color:#1e293b;">
          <p style="margin:0 0 12px 0;">Dear <strong>{html_escape(client_name)}</strong>,</p>
          <p style="margin:0 0 18px 0;">{html_escape(intro_text)}</p>
          {reminder_note_html}

          <!-- Hero Amount Card -->
          <table role="presentation" cellpadding="0" cellspacing="0" width="100%" style="background:{hero_bg};border:1px solid {hero_border};border-radius:10px;margin-bottom:20px;">
            <tr>
              <td style="padding:16px 18px;vertical-align:middle;">
                <div style="font-size:12px;font-weight:700;letter-spacing:0.4px;color:#475569;">{html_escape(hero_label)}</div>
                <div style="font-size:26px;font-weight:700;color:{hero_accent};line-height:1.2;margin-top:4px;">{html_escape(hero_amount_str)}</div>
              </td>
              <td style="padding:16px 18px;vertical-align:middle;text-align:right;">
                <div style="font-size:11px;font-weight:700;letter-spacing:0.4px;color:#64748b;">{html_escape(doc_label_title)}</div>
                <div style="font-size:14px;font-weight:700;color:#0f172a;margin-top:2px;">{html_escape(doc_no)}</div>
                {due_row_html}
              </td>
            </tr>
          </table>

          <!-- Itemized Table -->
          <div style="font-size:13px;font-weight:700;color:#0f172a;margin-bottom:8px;">Invoice Items</div>
          <table role="presentation" cellpadding="0" cellspacing="0" width="100%" style="border-collapse:collapse;border:1px solid #e2e8f0;border-radius:8px;overflow:hidden;">
            <thead>
              <tr style="background:#f8fafc;color:#475569;font-size:12px;">
                <th style="padding:10px 8px;border-bottom:1px solid #e2e8f0;text-align:center;width:36px;">NO</th>
                <th style="padding:10px 8px;border-bottom:1px solid #e2e8f0;text-align:left;">ITEM</th>
                <th style="padding:10px 8px;border-bottom:1px solid #e2e8f0;text-align:center;width:44px;">QTY</th>
                <th style="padding:10px 8px;border-bottom:1px solid #e2e8f0;text-align:right;">UNIT PRICE</th>
                <th style="padding:10px 8px;border-bottom:1px solid #e2e8f0;text-align:right;">SUBTOTAL</th>
              </tr>
            </thead>
            <tbody>
              {items_rows_html}
            </tbody>
            <tfoot>
              {summary_totals_html}
            </tfoot>
          </table>

          {payment_box_html}
          {closing_note_html}

          <p style="margin:22px 0 0 0;font-size:13px;color:#334155;">
            Best regards,<br />
            <strong>Finance &amp; Administration</strong><br />
            {html_escape(school_name)} - {html_escape(foundation_name)}
          </p>
          <p style="margin:12px 0 0 0;font-size:12px;color:#64748b;">
            Portal: <a href="https://tec-accounting.my.id" style="color:#4f46e5;text-decoration:none;">https://tec-accounting.my.id</a>
          </p>
        </td>
      </tr>
    </table>
  </body>
</html>"""

    return subject, plain_body, html_body


def send_invoice_email_sync(
    invoice_row: dict[str, Any],
    items: list[dict[str, Any]],
    settings_raw: dict[str, Any],
    email_type: EmailTypeLiteral,
) -> tuple[str, str]:
    """Send an Invoice or Official Receipt email with attached PDF via Gmail SMTP SSL."""
    recipient_email = (invoice_row.get("client_email") or "").strip()
    if not recipient_email:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Recipient email (client_email) is empty. Please add an email address first.",
        )

    smtp_email = (settings_raw.get("smtp_email") or "").strip()
    smtp_password = (settings_raw.get("smtp_app_password") or "").strip()
    if not smtp_email or not smtp_password:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Gmail SMTP sender email and App Password are not configured yet. Update them in Invoice Settings.",
        )

    pdf_bytes, doc_no = _build_invoice_pdf_bytes(
        invoice_row, items, _to_public_settings(settings_raw)
    )
    subject, plain_body, html_body = _compose_zoho_email(
        invoice_row, settings_raw, email_type, items=items
    )

    msg = _build_rfc_mime_email(
        smtp_email=smtp_email,
        recipient_email=recipient_email,
        subject=subject,
        plain_body=plain_body,
        html_body=html_body,
        attachment_bytes=pdf_bytes,
        attachment_filename=f"{doc_no}.pdf",
    )

    try:
        with smtplib.SMTP_SSL("smtp.gmail.com", 465, timeout=25) as server:
            server.login(smtp_email, smtp_password)
            server.send_message(msg)
    except smtplib.SMTPAuthenticationError as exc:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Gmail SMTP authentication failed. Check your Sender Gmail Address and 16-character App Password.",
        ) from exc
    except (smtplib.SMTPException, OSError) as exc:
        raise HTTPException(
            status_code=status.HTTP_502_BAD_GATEWAY,
            detail=f"Failed to send email via Gmail SMTP: {exc}",
        ) from exc

    return recipient_email, subject


def _execute_due_date_reminders(
    conn: psycopg2.extensions.connection,
    *,
    force_smtp_error: bool = False,
) -> dict[str, Any]:
    """Evaluate active UNPAID invoices and send due-date reminder emails once per day per type."""
    with conn.cursor() as cur:
        settings_raw = _get_school_settings_raw(cur)

    smtp_email = (settings_raw.get("smtp_email") or "").strip()
    smtp_password = (settings_raw.get("smtp_app_password") or "").strip()
    if not smtp_email or not smtp_password:
        if force_smtp_error:
            raise HTTPException(
                status_code=status.HTTP_400_BAD_REQUEST,
                detail="Gmail SMTP settings (Sender Email & App Password) must be configured before running reminders.",
            )
        return {"sent_count": 0, "skipped_count": 0, "failed_count": 0, "details": []}

    reminder_days = max(0, int(settings_raw.get("reminder_days_before") or 3))
    today = dt_date.today()

    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at
            FROM invoices
            WHERE deleted_at IS NULL
              AND status = 'UNPAID'
              AND TRIM(COALESCE(client_email, '')) <> ''
            ORDER BY due_date ASC, id ASC;
            """
        )
        unpaid_invoices = cur.fetchall()

    sent_count = 0
    skipped_count = 0
    failed_count = 0
    details: list[dict[str, Any]] = []

    for inv in unpaid_invoices:
        due_date = inv["due_date"]
        diff_days = (due_date - today).days
        if diff_days < 0:
            email_type: EmailTypeLiteral = "OVERDUE"
        elif diff_days == 0:
            email_type = "DUE_TODAY"
        elif 1 <= diff_days <= reminder_days:
            email_type = "APPROACHING"
        else:
            continue

        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT 1
                FROM invoice_email_logs
                WHERE invoice_id = %s
                  AND email_type = %s
                  AND DATE(sent_at) = CURRENT_DATE
                LIMIT 1;
                """,
                (inv["id"], email_type),
            )
            already_sent_today = cur.fetchone() is not None

        if already_sent_today:
            skipped_count += 1
            details.append(
                {
                    "invoice_id": inv["id"],
                    "email_type": email_type,
                    "status": "skipped_already_sent_today",
                }
            )
            continue

        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, invoice_id, description, price
                FROM invoice_items
                WHERE invoice_id = %s
                ORDER BY id ASC;
                """,
                (inv["id"],),
            )
            items = cur.fetchall()

        try:
            recipient_email, _subject = send_invoice_email_sync(
                inv, items, settings_raw, email_type
            )
            with conn.cursor() as cur:
                cur.execute(
                    """
                    INSERT INTO invoice_email_logs (invoice_id, email_type, recipient_email)
                    VALUES (%s, %s, %s);
                    """,
                    (inv["id"], email_type, recipient_email),
                )
            conn.commit()
            sent_count += 1
            details.append(
                {
                    "invoice_id": inv["id"],
                    "email_type": email_type,
                    "recipient_email": recipient_email,
                    "status": "sent",
                }
            )
        except Exception as exc:
            conn.rollback()
            failed_count += 1
            err_msg = exc.detail if isinstance(exc, HTTPException) else str(exc)
            details.append(
                {
                    "invoice_id": inv["id"],
                    "email_type": email_type,
                    "status": "failed",
                    "error": err_msg,
                }
            )

    return {
        "sent_count": sent_count,
        "skipped_count": skipped_count,
        "failed_count": failed_count,
        "details": details,
    }


async def _auto_reminder_loop() -> None:
    """Background scheduler checking every 60 minutes during business hours (08:00-17:00)."""
    await asyncio.sleep(10)
    while True:
        try:
            now_local = datetime.now()
            if 8 <= now_local.hour <= 17:
                def _run_once() -> None:
                    try:
                        conn = _open_pg_connection()
                    except psycopg2.OperationalError:
                        return
                    try:
                        with conn.cursor() as cur:
                            settings_raw = _get_school_settings_raw(cur)
                        if settings_raw.get("auto_reminder_enabled", True):
                            _execute_due_date_reminders(conn, force_smtp_error=False)
                    finally:
                        conn.close()

                await asyncio.to_thread(_run_once)
        except asyncio.CancelledError:
            raise
        except Exception:
            pass
        await asyncio.sleep(3600)


@app.post("/invoices/run-reminders", tags=["Invoices"])
def run_due_date_reminders(
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Manually trigger due-date reminder checks across all active UNPAID invoices."""
    result = _execute_due_date_reminders(conn, force_smtp_error=True)
    return {
        "status": "success",
        "message": (
            f"Reminder check complete: {result['sent_count']} sent, "
            f"{result['skipped_count']} already sent today, {result['failed_count']} failed."
        ),
        "data": result,
    }


@app.post("/invoices/{invoice_id}/send-email", tags=["Invoices"])
def send_invoice_email_endpoint(
    invoice_id: int,
    payload: Optional[SendInvoiceEmailRequest] = Body(default=None),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Manually email an Invoice PDF (UNPAID) or Official Receipt PDF (PAID) via Gmail SMTP."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            cur.execute(
                """
                SELECT id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at
                FROM invoices
                WHERE id = %s AND deleted_at IS NULL
                FOR UPDATE;
                """,
                (invoice_id,),
            )
            invoice_row = cur.fetchone()
            if invoice_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail=f"Invoice with ID {invoice_id} was not found.",
                )

            if payload and payload.client_email:
                cur.execute(
                    """
                    UPDATE invoices
                    SET client_email = %s
                    WHERE id = %s
                    RETURNING id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at;
                    """,
                    (payload.client_email, invoice_id),
                )
                invoice_row = cur.fetchone()

            if not (invoice_row.get("client_email") or "").strip():
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Invoice has no client_email. Please provide a recipient email address.",
                )

            cur.execute(
                """
                SELECT id, invoice_id, description, price
                FROM invoice_items
                WHERE invoice_id = %s
                ORDER BY id ASC;
                """,
                (invoice_id,),
            )
            items = cur.fetchall()
            settings_raw = _get_school_settings_raw(cur)

            email_type: EmailTypeLiteral = "RECEIPT" if invoice_row["status"] == "PAID" else "INVOICE"
            recipient_email, subject = send_invoice_email_sync(
                invoice_row, items, settings_raw, email_type
            )

            cur.execute(
                """
                INSERT INTO invoice_email_logs (invoice_id, email_type, recipient_email)
                VALUES (%s, %s, %s)
                RETURNING id, invoice_id, email_type, recipient_email, sent_at;
                """,
                (invoice_id, email_type, recipient_email),
            )
            log_row = InvoiceEmailLogOut(**cur.fetchone())

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    doc_label = "Official Receipt" if email_type == "RECEIPT" else "Invoice"
    return {
        "status": "success",
        "message": f"{doc_label} PDF sent to {recipient_email}.",
        "data": {
            "log": log_row,
            "subject": subject,
        },
    }


@app.get("/invoices/{invoice_id}/email-logs", tags=["Invoices"])
def list_invoice_email_logs(
    invoice_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Retrieve sent email history for a specific active invoice."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    with conn.cursor() as cur:
        cur.execute(
            "SELECT id FROM invoices WHERE id = %s AND deleted_at IS NULL;",
            (invoice_id,),
        )
        if cur.fetchone() is None:
            raise HTTPException(
                status_code=status.HTTP_404_NOT_FOUND,
                detail=f"Invoice with ID {invoice_id} was not found.",
            )

        cur.execute(
            """
            SELECT id, invoice_id, email_type, recipient_email, sent_at
            FROM invoice_email_logs
            WHERE invoice_id = %s
            ORDER BY sent_at DESC, id DESC;
            """,
            (invoice_id,),
        )
        logs = [InvoiceEmailLogOut(**row) for row in cur.fetchall()]

    return {
        "status": "success",
        "count": len(logs),
        "data": logs,
    }


@app.get("/invoices/{invoice_id}/pdf", tags=["Invoices"])
def download_invoice_pdf(
    invoice_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> Response:
    """Generate and return a printable PDF Invoice (INV-xxxxxx) or Official Receipt (RCP-xxxxxx)."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    with conn.cursor() as cur:
        cur.execute(
            """
            SELECT id, client_name, client_email, client_phone, amount, due_date, status, created_by, created_at
            FROM invoices
            WHERE id = %s AND deleted_at IS NULL;
            """,
            (invoice_id,),
        )
        invoice_row = cur.fetchone()
        if invoice_row is None:
            raise HTTPException(
                status_code=status.HTTP_404_NOT_FOUND,
                detail=f"Invoice with ID {invoice_id} was not found.",
            )

        cur.execute(
            """
            SELECT id, invoice_id, description, price
            FROM invoice_items
            WHERE invoice_id = %s
            ORDER BY id ASC;
            """,
            (invoice_id,),
        )
        items = cur.fetchall()
        settings = _get_school_settings(cur)

    pdf_bytes, doc_no = _build_invoice_pdf_bytes(invoice_row, items, settings)
    return Response(
        content=pdf_bytes,
        media_type="application/pdf",
        headers={
            "Content-Disposition": f'attachment; filename="{doc_no}.pdf"',
        },
    )


# ---------------------------------------------------------------------------
# Trash Bin Management (30-Day Retention, Restore & Permanent Delete)
# ---------------------------------------------------------------------------
@app.get("/trash", tags=["Trash Bin"])
def list_trash(
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Purge expired items older than 30 days and return all soft-deleted records."""
    with conn.cursor() as cur:
        purge_expired_trash(cur)

        cur.execute(
            """
            SELECT
                t.id,
                t.wallet_id,
                COALESCE(w.name, 'Deleted Wallet') AS wallet_name,
                COALESCE(w.wallet_group, 'FOUNDATION') AS wallet_group,
                t.category_id,
                COALESCE(c.name, 'Deleted Category') AS category_name,
                t.type,
                t.amount,
                t.date,
                t.ref_invoice_id,
                t.created_by,
                t.deleted_at,
                t.deleted_by,
                LEAST(30, GREATEST(0, 30 - FLOOR(EXTRACT(EPOCH FROM (NOW() - t.deleted_at)) / 86400)))::int AS days_remaining
            FROM transactions t
            LEFT JOIN wallets w ON w.id = t.wallet_id
            LEFT JOIN categories c ON c.id = t.category_id
            WHERE t.deleted_at IS NOT NULL
            ORDER BY t.deleted_at DESC, t.id DESC;
            """
        )
        trashed_transactions = [TrashTransactionOut(**row) for row in cur.fetchall()]

        cur.execute(
            """
            SELECT
                id,
                client_name,
                client_email,
                client_phone,
                amount,
                due_date,
                status,
                created_by,
                created_at,
                deleted_at,
                deleted_by,
                LEAST(30, GREATEST(0, 30 - FLOOR(EXTRACT(EPOCH FROM (NOW() - deleted_at)) / 86400)))::int AS days_remaining
            FROM invoices
            WHERE deleted_at IS NOT NULL
            ORDER BY deleted_at DESC, id DESC;
            """
        )
        invoice_rows = cur.fetchall()

        items_by_invoice: dict[int, list[InvoiceItemOut]] = {}
        if invoice_rows:
            invoice_ids = [row["id"] for row in invoice_rows]
            cur.execute(
                """
                SELECT id, invoice_id, description, price
                FROM invoice_items
                WHERE invoice_id = ANY(%s)
                ORDER BY id ASC;
                """,
                (invoice_ids,),
            )
            for item_row in cur.fetchall():
                item = InvoiceItemOut(**item_row)
                items_by_invoice.setdefault(item.invoice_id, []).append(item)

        trashed_invoices = [
            TrashInvoiceOut(**row, items=items_by_invoice.get(row["id"], []))
            for row in invoice_rows
        ]
    conn.commit()

    total_count = len(trashed_transactions) + len(trashed_invoices)
    return {
        "status": "success",
        "count": total_count,
        "data": {
            "total_count": total_count,
            "retention_days": 30,
            "transactions": trashed_transactions,
            "invoices": trashed_invoices,
        },
    }


@app.post("/trash/transactions/{transaction_id}/restore", tags=["Trash Bin"])
def restore_trashed_transaction(
    transaction_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Restore a soft-deleted transaction, re-apply wallet impact, and relink invoice if valid."""
    if transaction_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Transaction ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            purge_expired_trash(cur)

            cur.execute(
                """
                SELECT id, wallet_id, category_id, type, amount, date, ref_invoice_id, created_by
                FROM transactions
                WHERE id = %s AND deleted_at IS NOT NULL
                FOR UPDATE;
                """,
                (transaction_id,),
            )
            tx_row = cur.fetchone()
            if tx_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="Transaction was not found in Trash Bin (it may have expired or already been restored).",
                )

            if tx_row["wallet_id"] is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot restore transaction because its wallet has been deleted.",
                )
            cur.execute(
                "SELECT id, name, COALESCE(wallet_group, 'FOUNDATION') AS wallet_group, balance FROM wallets WHERE id = %s FOR UPDATE;",
                (tx_row["wallet_id"],),
            )
            if cur.fetchone() is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot restore transaction because its wallet has been deleted.",
                )

            if tx_row["category_id"] is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot restore transaction because its category has been deleted.",
                )
            cur.execute(
                "SELECT id, name, type FROM categories WHERE id = %s;",
                (tx_row["category_id"],),
            )
            cat_row = cur.fetchone()
            if cat_row is None:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot restore transaction because its category has been deleted.",
                )
            if cat_row["type"] != tx_row["type"]:
                raise HTTPException(
                    status_code=status.HTTP_400_BAD_REQUEST,
                    detail="Cannot restore transaction because its category type no longer matches.",
                )

            ref_invoice_id = tx_row["ref_invoice_id"]
            if ref_invoice_id is not None:
                cur.execute(
                    "SELECT id, status, deleted_at FROM invoices WHERE id = %s FOR UPDATE;",
                    (ref_invoice_id,),
                )
                inv_row = cur.fetchone()
                if inv_row is None:
                    raise HTTPException(
                        status_code=status.HTTP_400_BAD_REQUEST,
                        detail=f"Cannot restore transaction because linked Invoice #{ref_invoice_id} no longer exists.",
                    )

                cur.execute(
                    """
                    SELECT id
                    FROM transactions
                    WHERE ref_invoice_id = %s AND deleted_at IS NULL AND id <> %s
                    LIMIT 1;
                    """,
                    (ref_invoice_id, transaction_id),
                )
                other_active_tx = cur.fetchone()
                if (inv_row["deleted_at"] is None and inv_row["status"] == "PAID") or other_active_tx is not None:
                    raise HTTPException(
                        status_code=status.HTTP_400_BAD_REQUEST,
                        detail=f"Cannot restore transaction because linked Invoice #{ref_invoice_id} is already marked as PAID by another transaction.",
                    )

                cur.execute(
                    """
                    UPDATE invoices
                    SET deleted_at = NULL, deleted_by = NULL, status = 'PAID'
                    WHERE id = %s;
                    """,
                    (ref_invoice_id,),
                )

            apply_delta = _signed_amount(tx_row["type"], tx_row["amount"])
            updated_wallet = _apply_wallet_balance_delta(cur, tx_row["wallet_id"], apply_delta)

            cur.execute(
                """
                UPDATE transactions
                SET deleted_at = NULL, deleted_by = NULL
                WHERE id = %s
                RETURNING id, wallet_id, category_id, type, amount, date, ref_invoice_id, created_by;
                """,
                (transaction_id,),
            )
            restored_tx = TransactionOut(**cur.fetchone())

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Transaction restored and wallet balance updated.",
        "data": {
            "transaction": restored_tx,
            "wallet": updated_wallet,
        },
    }


@app.post("/trash/invoices/{invoice_id}/restore", tags=["Trash Bin"])
def restore_trashed_invoice(
    invoice_id: int,
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Restore a soft-deleted invoice back to active UNPAID status."""
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            purge_expired_trash(cur)

            cur.execute(
                "SELECT id, client_name FROM invoices WHERE id = %s AND deleted_at IS NOT NULL FOR UPDATE;",
                (invoice_id,),
            )
            if cur.fetchone() is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="Invoice was not found in Trash Bin (it may have expired or already been restored).",
                )

            cur.execute(
                """
                UPDATE invoices
                SET deleted_at = NULL, deleted_by = NULL, status = 'UNPAID'
                WHERE id = %s
                RETURNING id, client_name, client_email, amount, due_date, status, created_by;
                """,
                (invoice_id,),
            )
            restored_invoice = InvoiceOut(**cur.fetchone())

        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Invoice #{restored_invoice.id} ({restored_invoice.client_name}) restored as Unpaid.",
        "data": restored_invoice,
    }


@app.delete("/trash/transactions/{transaction_id}", tags=["Trash Bin"])
def permanently_delete_transaction(
    transaction_id: int,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Permanently delete a soft-deleted transaction from the database (OWNER only)."""
    _require_owner_role(current_user)
    if transaction_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Transaction ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            purge_expired_trash(cur)

            cur.execute(
                """
                DELETE FROM transactions
                WHERE id = %s AND deleted_at IS NOT NULL
                RETURNING id;
                """,
                (transaction_id,),
            )
            deleted = cur.fetchone()
            if deleted is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="Transaction was not found in Trash Bin.",
                )
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Transaction #{deleted['id']} permanently deleted.",
        "data": {"deleted_transaction_id": deleted["id"]},
    }


@app.delete("/trash/invoices/{invoice_id}", tags=["Trash Bin"])
def permanently_delete_invoice(
    invoice_id: int,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Permanently delete a soft-deleted invoice and its line items from the database (OWNER only)."""
    _require_owner_role(current_user)
    if invoice_id <= 0:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="Invoice ID must be greater than 0.",
        )

    try:
        with conn.cursor() as cur:
            purge_expired_trash(cur)

            cur.execute(
                """
                SELECT id, client_name
                FROM invoices
                WHERE id = %s AND deleted_at IS NOT NULL
                FOR UPDATE;
                """,
                (invoice_id,),
            )
            inv_row = cur.fetchone()
            if inv_row is None:
                raise HTTPException(
                    status_code=status.HTTP_404_NOT_FOUND,
                    detail="Invoice was not found in Trash Bin.",
                )

            cur.execute(
                "DELETE FROM invoice_items WHERE invoice_id = %s;",
                (invoice_id,),
            )
            cur.execute(
                "DELETE FROM invoices WHERE id = %s AND deleted_at IS NOT NULL RETURNING id;",
                (invoice_id,),
            )
            deleted = cur.fetchone()
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": f"Invoice #{deleted['id']} ({inv_row['client_name']}) permanently deleted.",
        "data": {"deleted_invoice_id": deleted["id"]},
    }


@app.delete("/trash/empty", tags=["Trash Bin"])
def empty_trash(
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Permanently delete all items currently in the Trash Bin (OWNER only)."""
    _require_owner_role(current_user)
    try:
        with conn.cursor() as cur:
            cur.execute("DELETE FROM transactions WHERE deleted_at IS NOT NULL;")
            deleted_tx_count = cur.rowcount or 0

            cur.execute(
                """
                DELETE FROM invoice_items
                WHERE invoice_id IN (
                    SELECT id FROM invoices WHERE deleted_at IS NOT NULL
                );
                """
            )
            cur.execute("DELETE FROM invoices WHERE deleted_at IS NOT NULL;")
            deleted_inv_count = cur.rowcount or 0
        conn.commit()
    except HTTPException:
        conn.rollback()
        raise
    except Exception:
        conn.rollback()
        raise

    return {
        "status": "success",
        "message": "Trash Bin emptied permanently.",
        "data": {
            "deleted_transactions": deleted_tx_count,
            "deleted_invoices": deleted_inv_count,
        },
    }


# ---------------------------------------------------------------------------
# Financial Reports & Excel Export (Protected)
# ---------------------------------------------------------------------------
def _validate_date_range(
    start_date: Optional[dt_date], end_date: Optional[dt_date]
) -> None:
    if start_date is not None and end_date is not None and start_date > end_date:
        raise HTTPException(
            status_code=status.HTTP_400_BAD_REQUEST,
            detail="start_date cannot be later than end_date.",
        )


def _build_date_filter(
    start_date: Optional[dt_date],
    end_date: Optional[dt_date],
    column: str = "t.date",
) -> tuple[str, tuple[Any, ...]]:
    conditions: list[str] = ["t.deleted_at IS NULL"]
    params: list[Any] = []
    if start_date is not None:
        conditions.append(f"{column} >= %s")
        params.append(start_date)
    if end_date is not None:
        conditions.append(f"{column} <= %s")
        params.append(end_date)
    where_clause = f"WHERE {' AND '.join(conditions)}"
    return where_clause, tuple(params)


def _query_profit_loss(
    cur: Any, start_date: Optional[dt_date], end_date: Optional[dt_date]
) -> ProfitLossOut:
    where_clause, query_params = _build_date_filter(start_date, end_date, "t.date")

    summary_query = f"""
        SELECT
            COALESCE(SUM(t.amount) FILTER (WHERE t.type = 'INCOME'), 0.00) AS total_income,
            COALESCE(SUM(t.amount) FILTER (WHERE t.type = 'EXPENSE'), 0.00) AS total_expense,
            COALESCE(SUM(t.amount) FILTER (WHERE t.type = 'INCOME'), 0.00)
                - COALESCE(SUM(t.amount) FILTER (WHERE t.type = 'EXPENSE'), 0.00) AS net_profit
        FROM transactions t
        {where_clause};
    """

    breakdown_query = f"""
        SELECT
            c.id AS category_id,
            c.name AS category_name,
            t.type,
            COALESCE(SUM(t.amount), 0.00) AS total
        FROM transactions t
        JOIN categories c ON c.id = t.category_id
        {where_clause}
        GROUP BY c.id, c.name, t.type
        ORDER BY t.type ASC, total DESC, c.name ASC;
    """

    cur.execute(summary_query, query_params)
    summary_row = cur.fetchone()

    cur.execute(breakdown_query, query_params)
    breakdown_rows = cur.fetchall()

    income_items: list[CategoryBreakdownItem] = []
    expense_items: list[CategoryBreakdownItem] = []
    for row in breakdown_rows:
        item = CategoryBreakdownItem(**row)
        if item.type == "INCOME":
            income_items.append(item)
        else:
            expense_items.append(item)

    return ProfitLossOut(
        period=ProfitLossPeriod(start_date=start_date, end_date=end_date),
        total_income=summary_row["total_income"],
        total_expense=summary_row["total_expense"],
        net_profit=summary_row["net_profit"],
        breakdown=ProfitLossBreakdown(income=income_items, expense=expense_items),
    )


def _query_balance_sheet(cur: Any) -> BalanceSheetOut:
    query = """
        WITH cash_summary AS (
            SELECT
                COALESCE(SUM(balance), 0.00) AS cash_and_bank,
                COALESCE(SUM(balance) FILTER (WHERE COALESCE(wallet_group, 'FOUNDATION') = 'PETTY_CASH'), 0.00) AS petty_cash_balance,
                COALESCE(SUM(balance) FILTER (WHERE COALESCE(wallet_group, 'FOUNDATION') = 'FOUNDATION'), 0.00) AS foundation_balance,
                COALESCE(SUM(balance) FILTER (WHERE COALESCE(wallet_group, 'FOUNDATION') = 'PERSONAL'), 0.00) AS personal_balance
            FROM wallets
        ),
        receivable_summary AS (
            SELECT
                COALESCE(SUM(amount), 0.00) AS accounts_receivable,
                COUNT(*) AS unpaid_invoice_count
            FROM invoices
            WHERE status = 'UNPAID' AND deleted_at IS NULL
        )
        SELECT
            c.cash_and_bank,
            c.petty_cash_balance,
            c.foundation_balance,
            c.personal_balance,
            r.accounts_receivable,
            (c.cash_and_bank + r.accounts_receivable) AS total_assets,
            r.unpaid_invoice_count
        FROM cash_summary c
        CROSS JOIN receivable_summary r;
    """
    cur.execute(query)
    row = cur.fetchone()

    wallet_groups = [
        WalletGroupSummary(
            wallet_group="PETTY_CASH",
            label=WALLET_GROUP_LABELS["PETTY_CASH"],
            total_balance=row["petty_cash_balance"],
        ),
        WalletGroupSummary(
            wallet_group="FOUNDATION",
            label=WALLET_GROUP_LABELS["FOUNDATION"],
            total_balance=row["foundation_balance"],
        ),
        WalletGroupSummary(
            wallet_group="PERSONAL",
            label=WALLET_GROUP_LABELS["PERSONAL"],
            total_balance=row["personal_balance"],
        ),
    ]

    return BalanceSheetOut(
        cash_and_bank=row["cash_and_bank"],
        petty_cash_balance=row["petty_cash_balance"],
        foundation_balance=row["foundation_balance"],
        personal_balance=row["personal_balance"],
        wallet_groups=wallet_groups,
        accounts_receivable=row["accounts_receivable"],
        total_assets=row["total_assets"],
        unpaid_invoice_count=row["unpaid_invoice_count"],
    )


def _build_excel_report_bytes(
    profit_loss: ProfitLossOut,
    balance_sheet: BalanceSheetOut,
    wallets: list[WalletOut],
    transactions: list[TransactionDetailOut],
    invoices: list[InvoiceOut],
    settings: Optional[SchoolSettingsOut] = None,
) -> io.BytesIO:
    try:
        from openpyxl import Workbook
        from openpyxl.styles import Alignment, Border, Font, PatternFill, Side
        from openpyxl.utils import get_column_letter
    except ImportError as exc:
        raise HTTPException(
            status_code=status.HTTP_500_INTERNAL_SERVER_ERROR,
            detail="The 'openpyxl' library is not installed. Run: pip install openpyxl",
        ) from exc

    wb = Workbook()
    money_fmt = "#,##0.00"
    thin_side = Side(style="thin", color="CBD5E1")
    cell_border = Border(left=thin_side, right=thin_side, top=thin_side, bottom=thin_side)

    def style_header_row(ws: Any, row_idx: int, col_count: int, fill_hex: str) -> None:
        fill = PatternFill(start_color=fill_hex, end_color=fill_hex, fill_type="solid")
        font = Font(bold=True, color="FFFFFF")
        for col in range(1, col_count + 1):
            cell = ws.cell(row=row_idx, column=col)
            cell.fill = fill
            cell.font = font
            cell.border = cell_border
            cell.alignment = Alignment(vertical="center")

    def auto_fit_columns(ws: Any) -> None:
        for col in ws.columns:
            col_idx = col[0].column
            max_len = 0
            for cell in col:
                val_str = str(cell.value) if cell.value is not None else ""
                if len(val_str) > max_len:
                    max_len = len(val_str)
            ws.column_dimensions[get_column_letter(col_idx)].width = max(14, min(max_len + 4, 48))

    # --- Sheet 1: Financial Report (Profit & Loss + Simple Balance Sheet) ---
    ws1 = wb.active
    ws1.title = "Financial Report"

    school_name = (
        settings.school_name if settings and settings.school_name else DEFAULT_SCHOOL_SETTINGS["school_name"]
    ).strip()
    foundation_name = (
        settings.foundation_name if settings and settings.foundation_name else DEFAULT_SCHOOL_SETTINGS["foundation_name"]
    ).strip()

    ws1["A1"] = f"FINANCIAL REPORT — {school_name.upper()}"
    ws1["A1"].font = Font(bold=True, size=13, color="0F172A")
    ws1["A2"] = foundation_name
    ws1["A2"].font = Font(bold=True, size=11, color="4338CA")
    start_lbl = profit_loss.period.start_date.strftime("%d %b %Y") if profit_loss.period.start_date else "Beginning"
    end_lbl = profit_loss.period.end_date.strftime("%d %b %Y") if profit_loss.period.end_date else "Present"
    ws1["A3"] = f"Profit & Loss Period: {start_lbl} to {end_lbl}"
    ws1["A3"].font = Font(italic=True, color="475569")

    row = 5
    ws1.cell(row=row, column=1, value="PROFIT & LOSS STATEMENT")
    ws1.cell(row=row, column=2, value="Amount (IDR)")
    style_header_row(ws1, row, 2, "1D4ED8")
    ws1.cell(row=row, column=2).alignment = Alignment(horizontal="right", vertical="center")
    row += 1

    def write_summary_row(
        label: str, amount: Any, bold: bool = False, fill_hex: Optional[str] = None
    ) -> None:
        nonlocal row
        c1 = ws1.cell(row=row, column=1, value=label)
        c2 = ws1.cell(row=row, column=2, value=amount)
        c2.number_format = money_fmt
        c2.alignment = Alignment(horizontal="right")
        c1.border = cell_border
        c2.border = cell_border
        if bold:
            c1.font = Font(bold=True)
            c2.font = Font(bold=True)
        if fill_hex:
            fill = PatternFill(start_color=fill_hex, end_color=fill_hex, fill_type="solid")
            c1.fill = fill
            c2.fill = fill
        row += 1

    ws1.cell(row=row, column=1, value="Income").font = Font(bold=True, color="047857")
    row += 1
    if profit_loss.breakdown.income:
        for item in profit_loss.breakdown.income:
            write_summary_row(f"  - {item.category_name}", item.total)
    else:
        write_summary_row("  - (No income recorded)", Decimal("0.00"))
    write_summary_row("Total Income", profit_loss.total_income, bold=True, fill_hex="ECFDF5")

    row += 1
    ws1.cell(row=row, column=1, value="Expenses").font = Font(bold=True, color="BE123C")
    row += 1
    if profit_loss.breakdown.expense:
        for item in profit_loss.breakdown.expense:
            write_summary_row(f"  - {item.category_name}", item.total)
    else:
        write_summary_row("  - (No expenses recorded)", Decimal("0.00"))
    write_summary_row("Total Expenses", profit_loss.total_expense, bold=True, fill_hex="FFF1F2")

    row += 1
    write_summary_row("Net Profit / Loss", profit_loss.net_profit, bold=True, fill_hex="DBEAFE")

    # Balance Sheet Section grouped by 3 Wallet Groups
    row += 2
    ws1.cell(row=row, column=1, value="SIMPLE BALANCE SHEET (ASSETS)")
    ws1.cell(row=row, column=2, value="Amount (IDR)")
    style_header_row(ws1, row, 2, "6D28D9")
    ws1.cell(row=row, column=2).alignment = Alignment(horizontal="right", vertical="center")
    row += 1

    group_totals = {
        "PETTY_CASH": balance_sheet.petty_cash_balance,
        "FOUNDATION": balance_sheet.foundation_balance,
        "PERSONAL": balance_sheet.personal_balance,
    }
    for group_key in ("PETTY_CASH", "FOUNDATION", "PERSONAL"):
        group_label = WALLET_GROUP_LABELS[group_key]
        ws1.cell(row=row, column=1, value=group_label).font = Font(bold=True, color="334155")
        row += 1
        group_wallets = [w for w in wallets if w.wallet_group == group_key]
        if group_wallets:
            for wallet in group_wallets:
                write_summary_row(f"  - {wallet.name}", wallet.balance)
        else:
            write_summary_row(f"  - (No {group_label.lower()} wallets)", Decimal("0.00"))
        write_summary_row(
            f"{group_label} Subtotal",
            group_totals[group_key],
            bold=True,
            fill_hex="F8FAFC",
        )

    write_summary_row("Total Cash & Bank", balance_sheet.cash_and_bank, bold=True, fill_hex="F5F3FF")
    write_summary_row(
        f"Accounts Receivable ({balance_sheet.unpaid_invoice_count} Unpaid Invoices)",
        balance_sheet.accounts_receivable,
    )
    write_summary_row("Total Assets", balance_sheet.total_assets, bold=True, fill_hex="EDE9FE")

    auto_fit_columns(ws1)

    # --- Sheet 2: Transaction History ---
    ws2 = wb.create_sheet(title="Transaction History")
    tx_headers = [
        "ID",
        "Date",
        "Category",
        "Wallet",
        "Account Group",
        "Type",
        "Amount (IDR)",
        "Invoice Ref",
        "Input By",
    ]
    ws2.append(tx_headers)
    style_header_row(ws2, 1, len(tx_headers), "0F172A")
    ws2.cell(row=1, column=7).alignment = Alignment(horizontal="right", vertical="center")

    for tx in transactions:
        ws2.append([
            tx.id,
            tx.date.strftime("%d %b %Y"),
            tx.category_name,
            tx.wallet_name,
            WALLET_GROUP_LABELS.get(tx.wallet_group, tx.wallet_group),
            tx.type,
            tx.amount,
            f"Invoice #{tx.ref_invoice_id}" if tx.ref_invoice_id else "-",
            tx.created_by or "-",
        ])
        cur_row = ws2.max_row
        for c in range(1, len(tx_headers) + 1):
            ws2.cell(row=cur_row, column=c).border = cell_border
        amt_cell = ws2.cell(row=cur_row, column=7)
        amt_cell.number_format = money_fmt
        amt_cell.alignment = Alignment(horizontal="right")

    auto_fit_columns(ws2)

    # --- Sheet 3: Invoice List ---
    ws3 = wb.create_sheet(title="Invoice List")
    inv_headers = [
        "ID",
        "Client Name",
        "Client Email",
        "Due Date",
        "Amount (IDR)",
        "Status",
        "Input By",
    ]
    ws3.append(inv_headers)
    style_header_row(ws3, 1, len(inv_headers), "B45309")
    ws3.cell(row=1, column=5).alignment = Alignment(horizontal="right", vertical="center")

    for inv in invoices:
        ws3.append([
            inv.id,
            inv.client_name,
            inv.client_email,
            inv.due_date.strftime("%d %b %Y"),
            inv.amount,
            "Paid" if inv.status == "PAID" else "Unpaid",
            inv.created_by or "-",
        ])
        cur_row = ws3.max_row
        for c in range(1, len(inv_headers) + 1):
            ws3.cell(row=cur_row, column=c).border = cell_border
        amt_cell = ws3.cell(row=cur_row, column=5)
        amt_cell.number_format = money_fmt
        amt_cell.alignment = Alignment(horizontal="right")

    auto_fit_columns(ws3)

    buffer = io.BytesIO()
    wb.save(buffer)
    buffer.seek(0)
    return buffer


@app.get("/reports/profit-loss", tags=["Reports"])
def get_profit_loss_report(
    start_date: Optional[dt_date] = Query(
        default=None,
        description="Filter start date (YYYY-MM-DD).",
    ),
    end_date: Optional[dt_date] = Query(
        default=None,
        description="Filter end date (YYYY-MM-DD).",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Generate the Profit & Loss statement with category breakdown via SQL aggregation."""
    _validate_date_range(start_date, end_date)
    with conn.cursor() as cur:
        report = _query_profit_loss(cur, start_date, end_date)

    return {
        "status": "success",
        "data": report,
    }


@app.get("/reports/balance-sheet", tags=["Reports"])
def get_balance_sheet_report(
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> dict[str, Any]:
    """Generate the Simple Balance Sheet grouped by wallet categories via SQL aggregation."""
    with conn.cursor() as cur:
        report = _query_balance_sheet(cur)

    return {
        "status": "success",
        "data": report,
    }


@app.get("/reports/export-excel", tags=["Reports"])
def export_excel_report(
    start_date: Optional[dt_date] = Query(
        default=None,
        description="Filter start date for Profit & Loss and Transaction History (YYYY-MM-DD).",
    ),
    end_date: Optional[dt_date] = Query(
        default=None,
        description="Filter end date for Profit & Loss and Transaction History (YYYY-MM-DD).",
    ),
    _current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> StreamingResponse:
    """Export Financial Report, Transaction History, and Invoice List as an Excel (.xlsx) file."""
    _validate_date_range(start_date, end_date)
    where_clause, query_params = _build_date_filter(start_date, end_date, "t.date")

    with conn.cursor() as cur:
        profit_loss = _query_profit_loss(cur, start_date, end_date)
        balance_sheet = _query_balance_sheet(cur)

        cur.execute(
            """
            SELECT id, name, COALESCE(wallet_group, 'FOUNDATION') AS wallet_group, balance
            FROM wallets
            ORDER BY id ASC;
            """
        )
        wallets = [WalletOut(**row) for row in cur.fetchall()]

        cur.execute(
            f"""
            SELECT
                t.id,
                t.wallet_id,
                w.name AS wallet_name,
                COALESCE(w.wallet_group, 'FOUNDATION') AS wallet_group,
                t.category_id,
                c.name AS category_name,
                t.type,
                t.amount,
                t.date,
                t.ref_invoice_id,
                t.created_by
            FROM transactions t
            JOIN wallets w ON w.id = t.wallet_id
            JOIN categories c ON c.id = t.category_id
            {where_clause}
            ORDER BY t.date DESC, t.id DESC;
            """,
            query_params,
        )
        transactions = [TransactionDetailOut(**row) for row in cur.fetchall()]

        cur.execute(
            """
            SELECT id, client_name, client_email, amount, due_date, status, created_by
            FROM invoices
            WHERE deleted_at IS NULL
            ORDER BY id DESC;
            """
        )
        invoices = [InvoiceOut(**row) for row in cur.fetchall()]
        settings = _get_school_settings(cur)

    excel_buffer = _build_excel_report_bytes(
        profit_loss=profit_loss,
        balance_sheet=balance_sheet,
        wallets=wallets,
        transactions=transactions,
        invoices=invoices,
        settings=settings,
    )

    return StreamingResponse(
        excel_buffer,
        media_type="application/vnd.openxmlformats-officedocument.spreadsheetml.sheet",
        headers={
            "Content-Disposition": 'attachment; filename="Financial_Report_DancingBeeSchool.xlsx"'
        },
    )


# ---------------------------------------------------------------------------
# Developer Maintenance: Exclusive SQL Database Backup (farrel only)
# ---------------------------------------------------------------------------
BACKUP_TABLES_FK_ORDER: tuple[str, ...] = (
    "users",
    "password_reset_otps",
    "auth_audit_logs",
    "school_settings",
    "coa_accounts",
    "wallets",
    "categories",
    "invoices",
    "invoice_items",
    "invoice_email_logs",
    "transactions",
)


def _quote_pg_ident(ident: str) -> str:
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", ident):
        raise ValueError(f"Unsafe SQL identifier: {ident!r}")
    return f'"{ident}"'


def _sql_literal(value: Any) -> str:
    """Serialize Python/PostgreSQL field values safely into PostgreSQL SQL literals."""
    if value is None:
        return "NULL"
    if isinstance(value, bool):
        return "TRUE" if value else "FALSE"
    if isinstance(value, (int, float, Decimal)):
        return str(value)
    if isinstance(value, (datetime, dt_date)):
        return f"'{value.isoformat()}'"
    if isinstance(value, (dict, list)):
        encoded = json.dumps(value, ensure_ascii=False, default=str)
        escaped = encoded.replace("'", "''")
        return f"'{escaped}'"
    if isinstance(value, (bytes, bytearray, memoryview)):
        hex_str = bytes(value).hex()
        return f"decode('{hex_str}', 'hex')"

    text = str(value)
    if "\\" in text or "\n" in text or "\r" in text:
        escaped = (
            text.replace("\\", "\\\\")
            .replace("'", "''")
            .replace("\n", "\\n")
            .replace("\r", "\\r")
        )
        return f"E'{escaped}'"
    escaped = text.replace("'", "''")
    return f"'{escaped}'"


def _run_pg_dump_cli() -> Optional[str]:
    """Try pg_dump --no-owner --no-acl via DATABASE_URL or DB_CONFIG; return None if unavailable."""
    pg_dump_bin = shutil.which("pg_dump")
    if not pg_dump_bin:
        return None

    env = os.environ.copy()
    if DATABASE_URL:
        cmd = [pg_dump_bin, "--no-owner", "--no-acl", DATABASE_URL]
    else:
        cmd = [
            pg_dump_bin,
            "--no-owner",
            "--no-acl",
            f"--host={DB_CONFIG['host']}",
            f"--port={DB_CONFIG['port']}",
            f"--username={DB_CONFIG['user']}",
            f"--dbname={DB_CONFIG['dbname']}",
        ]
        if DB_CONFIG.get("password"):
            env["PGPASSWORD"] = str(DB_CONFIG["password"])

    try:
        proc = subprocess.run(
            cmd,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=60,
            env=env,
        )
    except Exception as exc:
        logger.warning("pg_dump execution failed, falling back to Python SQL dump: %s", exc)
        return None

    if proc.returncode == 0 and proc.stdout and proc.stdout.strip():
        return proc.stdout
    logger.warning(
        "pg_dump exited with code %s, falling back to Python SQL dump.",
        proc.returncode,
    )
    return None


def _build_programmatic_sql_dump(cur: Any) -> str:
    """Build a portable PostgreSQL data backup (.sql) ordered by foreign-key dependencies."""
    cur.execute(
        """
        SELECT tablename
        FROM pg_tables
        WHERE schemaname = 'public'
        ORDER BY tablename ASC;
        """
    )
    existing_tables = {row["tablename"] for row in cur.fetchall() if row.get("tablename")}
    ordered_tables = [t for t in BACKUP_TABLES_FK_ORDER if t in existing_tables]
    for extra in sorted(existing_tables - set(ordered_tables)):
        if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", extra):
            ordered_tables.append(extra)

    timestamp_str = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")
    lines: list[str] = [
        "-- =============================================================================",
        "-- TEC Accounting (Dancing Bee School) - Programmatic PostgreSQL Backup",
        f"-- Generated at: {timestamp_str}",
        "-- =============================================================================",
        "BEGIN;",
        "",
    ]

    if ordered_tables:
        quoted_list = ", ".join(_quote_pg_ident(t) for t in ordered_tables)
        lines.append(f"TRUNCATE TABLE {quoted_list} RESTART IDENTITY CASCADE;")
        lines.append("")

    for table in ordered_tables:
        q_table = _quote_pg_ident(table)
        cur.execute(
            """
            SELECT column_name
            FROM information_schema.columns
            WHERE table_schema = 'public' AND table_name = %s
            ORDER BY ordinal_position ASC;
            """,
            (table,),
        )
        col_meta = [r["column_name"] for r in cur.fetchall() if r.get("column_name")]
        order_clause = " ORDER BY id ASC" if "id" in col_meta else ""
        cur.execute(f"SELECT * FROM {q_table}{order_clause};")
        rows = cur.fetchall()

        lines.append(f"-- Table: {table} ({len(rows)} row(s))")
        if rows:
            cols = list(rows[0].keys())
            q_cols = ", ".join(_quote_pg_ident(c) for c in cols)
            for row in rows:
                vals = ", ".join(_sql_literal(row.get(c)) for c in cols)
                lines.append(f"INSERT INTO {q_table} ({q_cols}) VALUES ({vals});")

        if "id" in (col_meta or (list(rows[0].keys()) if rows else [])):
            lines.append(
                f"SELECT setval(pg_get_serial_sequence('{table}', 'id'), "
                f"COALESCE((SELECT MAX(id) FROM {q_table}), 1), "
                f"(SELECT COUNT(*) > 0 FROM {q_table}));"
            )
        lines.append("")

    lines.append("COMMIT;")
    lines.append("")
    return "\n".join(lines)


@app.get("/api/dev/backup-db", tags=["Developer Maintenance"])
def download_database_backup(
    request: Request = None,
    current_user: dict[str, Any] = Depends(get_current_user),
    conn: psycopg2.extensions.connection = Depends(get_db),
) -> Response:
    """Export PostgreSQL database as a downloadable .sql file (strictly restricted to 'farrel')."""
    if str(current_user.get("username") or "").strip().lower() != "farrel":
        raise HTTPException(
            status_code=status.HTTP_403_FORBIDDEN,
            detail="Access denied. Database backup is strictly restricted to developer account 'farrel'.",
        )

    client_ip = _get_client_ip(request)
    filename = f"tec_accounting_backup_{datetime.now().strftime('%Y%m%d_%H%M')}.sql"

    sql_content = _run_pg_dump_cli()
    backup_method = "pg_dump"
    if sql_content is None:
        backup_method = "programmatic_sql"
        with conn.cursor() as cur:
            sql_content = _build_programmatic_sql_dump(cur)

    sql_bytes = sql_content.encode("utf-8")

    try:
        with conn.cursor() as cur:
            _record_auth_audit(
                cur,
                current_user.get("username"),
                "DB_BACKUP_DOWNLOAD",
                client_ip,
                f"Downloaded {filename} via {backup_method} ({len(sql_bytes)} bytes).",
            )
        conn.commit()
    except Exception:
        conn.rollback()

    return Response(
        content=sql_bytes,
        media_type="application/sql",
        headers={
            "Content-Disposition": f'attachment; filename="{filename}"',
            "Cache-Control": "no-store",
        },
    )
