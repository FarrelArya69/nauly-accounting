-- =============================================================================
-- Database Schema: Accounting DancingBeeSchool (nauly_accounting)
-- Dialect        : PostgreSQL
-- Reference      : PRD.md (Revisi MVP Final)
-- Note           : Seluruh nominal uang menggunakan tipe data DECIMAL(15, 2)
-- =============================================================================

-- 1. Tabel Dompet / Rekening Kas (Wallets)
CREATE TABLE IF NOT EXISTS wallets (
    id      SERIAL PRIMARY KEY,
    name    VARCHAR(100) NOT NULL UNIQUE,
    balance DECIMAL(15, 2) NOT NULL DEFAULT 0.00
);

-- 2. Tabel Kategori Transaksi (Categories)
CREATE TABLE IF NOT EXISTS categories (
    id   SERIAL PRIMARY KEY,
    name VARCHAR(100) NOT NULL,
    type VARCHAR(10) NOT NULL CHECK (type IN ('INCOME', 'EXPENSE')),
    CONSTRAINT uq_categories_name_type UNIQUE (name, type)
);

-- 3. Tabel Tagihan (Invoices)
-- Dibuat sebelum transactions karena transactions.ref_invoice_id merujuk ke sini
CREATE TABLE IF NOT EXISTS invoices (
    id           SERIAL PRIMARY KEY,
    client_name  VARCHAR(150) NOT NULL,
    client_email VARCHAR(255) NOT NULL,
    amount       DECIMAL(15, 2) NOT NULL CHECK (amount >= 0),
    due_date     DATE NOT NULL,
    status       VARCHAR(10) NOT NULL DEFAULT 'UNPAID' CHECK (status IN ('UNPAID', 'PAID'))
);

-- 4. Tabel Rincian Item Tagihan (Invoice Items)
CREATE TABLE IF NOT EXISTS invoice_items (
    id          SERIAL PRIMARY KEY,
    invoice_id  INTEGER NOT NULL,
    description VARCHAR(255) NOT NULL,
    price       DECIMAL(15, 2) NOT NULL CHECK (price >= 0),
    CONSTRAINT fk_invoice_items_invoice
        FOREIGN KEY (invoice_id)
        REFERENCES invoices (id)
        ON DELETE CASCADE
);

-- 5. Tabel Transaksi Kas / Buku Kas (Transactions)
CREATE TABLE IF NOT EXISTS transactions (
    id             SERIAL PRIMARY KEY,
    wallet_id      INTEGER NOT NULL,
    category_id    INTEGER NOT NULL,
    type           VARCHAR(10) NOT NULL CHECK (type IN ('INCOME', 'EXPENSE')),
    amount         DECIMAL(15, 2) NOT NULL CHECK (amount > 0),
    date           DATE NOT NULL DEFAULT CURRENT_DATE,
    ref_invoice_id INTEGER UNIQUE,
    CONSTRAINT fk_transactions_wallet
        FOREIGN KEY (wallet_id)
        REFERENCES wallets (id)
        ON DELETE RESTRICT,
    CONSTRAINT fk_transactions_category
        FOREIGN KEY (category_id)
        REFERENCES categories (id)
        ON DELETE RESTRICT,
    CONSTRAINT fk_transactions_invoice
        FOREIGN KEY (ref_invoice_id)
        REFERENCES invoices (id)
        ON DELETE SET NULL
);

-- =============================================================================
-- Indexes untuk performa query Dashboard, Laporan Laba Rugi, dan Tagihan
-- =============================================================================
CREATE INDEX IF NOT EXISTS idx_transactions_date ON transactions (date);
CREATE INDEX IF NOT EXISTS idx_transactions_wallet_id ON transactions (wallet_id);
CREATE INDEX IF NOT EXISTS idx_transactions_category_id ON transactions (category_id);
CREATE INDEX IF NOT EXISTS idx_invoices_status_due_date ON invoices (status, due_date);
CREATE INDEX IF NOT EXISTS idx_invoice_items_invoice_id ON invoice_items (invoice_id);
