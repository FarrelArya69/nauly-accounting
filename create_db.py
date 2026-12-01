"""Script pendek untuk membuat database kosong `nauly_accounting` di PostgreSQL lokal."""

import os
from pathlib import Path
import sys
from urllib.parse import urlparse

try:
    from dotenv import load_dotenv

    load_dotenv(Path(__file__).resolve().parent / ".env")
except ImportError:
    pass

try:
    import psycopg2
    from psycopg2.extensions import ISOLATION_LEVEL_AUTOCOMMIT
except ImportError:
    print("Library 'psycopg2' belum terpasang. Jalankan terlebih dahulu:")
    print("  pip install psycopg2-binary")
    sys.exit(1)

DATABASE_URL = os.getenv("DATABASE_URL", "").strip()
if DATABASE_URL:
    parsed = urlparse(DATABASE_URL)
    DB_HOST = parsed.hostname or os.getenv("PGHOST", "localhost")
    DB_PORT = int(parsed.port or os.getenv("PGPORT", "5432"))
    DB_USER = parsed.username or os.getenv("PGUSER", "postgres")
    DB_PASSWORD = parsed.password or os.getenv("PGPASSWORD") or input("Masukkan password user PostgreSQL: ")
    TARGET_DB = (parsed.path or "").lstrip("/") or os.getenv("PGDATABASE", "nauly_accounting")
else:
    DB_HOST = os.getenv("PGHOST", "localhost")
    DB_PORT = int(os.getenv("PGPORT", "5432"))
    DB_USER = os.getenv("PGUSER", "postgres")
    DB_PASSWORD = os.getenv("PGPASSWORD") or input("Masukkan password user PostgreSQL (postgres): ")
    TARGET_DB = os.getenv("PGDATABASE", "nauly_accounting")


def main() -> None:
    """Connect to the default 'postgres' database and create TARGET_DB if missing."""
    conn = psycopg2.connect(
        host=DB_HOST,
        port=DB_PORT,
        user=DB_USER,
        password=DB_PASSWORD,
        dbname="postgres",
    )
    conn.set_isolation_level(ISOLATION_LEVEL_AUTOCOMMIT)

    try:
        with conn.cursor() as cur:
            cur.execute("SELECT 1 FROM pg_database WHERE datname = %s;", (TARGET_DB,))
            exists = cur.fetchone() is not None
            if exists:
                print(f"Database '{TARGET_DB}' sudah ada.")
            else:
                cur.execute(f"CREATE DATABASE {TARGET_DB};")
                print(f"Database '{TARGET_DB}' berhasil dibuat!")
    finally:
        conn.close()


if __name__ == "__main__":
    main()
