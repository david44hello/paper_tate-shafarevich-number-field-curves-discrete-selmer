# Cryptographic Timestamp Proof — paper_tate-shafarevich-number-field-curves-discrete-selmer (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tate-shafarevich-number-field-curves-discrete-selmer (v2)`
- **Proof Package Generated:** `2026-12-27 07:20:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7e783ec94d2ace7a3bd2e1233b8edff7a63fdec4de60a3bdf0247aa041f77d90`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 07:20:20 UTC** (signed by DigiCert, serial `0xBA361C37E0FD71356F9C6397C8AB7C47`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 07:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf` | 417,237 | `753099da39a68b4478a0a15880ede8d659e614b45285deb15bc5fc07455752cc` |
| `tate_shafarevich_number_field_curves_discrete_selmer_v2.tex` | 45,809 | `01a059cefd7077e54050dee275b4f458d0f68f0b5ad7a73311713ab309c81f79` |
| `tate_shafarevich_number_field_curves_discrete_selmer_v2_source.zip` | 16,681 | `df4a9d9bf10bc34902efceb44d1089bdcbc5ce89de5fe0dec3f16120f996bbf3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7e783ec94d2ace7a3bd2e1233b8edff7a63fdec4de60a3bdf0247aa041f77d90`) at **`2026-12-27 07:20:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf.tsr` certifies `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf` (SHA-256 `753099da39a68b4478a0a15880ede8d659e614b45285deb15bc5fc07455752cc`) at **`2026-12-27 07:20:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7e783ec94d2ace7a3bd2e1233b8edff7a63fdec4de60a3bdf0247aa041f77d90`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf.ots` certifies `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf` (SHA-256 `753099da39a68b4478a0a15880ede8d659e614b45285deb15bc5fc07455752cc`) — **Pending Bitcoin confirmation — submitted 2026-12-27 07:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25678633
- **GitHub:** https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25678633`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tate-shafarevich-number-field-curves-discrete-selmer (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf` and `tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
