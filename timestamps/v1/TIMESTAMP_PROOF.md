# Cryptographic Timestamp Proof — paper_tate-shafarevich-number-field-curves-discrete-selmer (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tate-shafarevich-number-field-curves-discrete-selmer (v1)`
- **Proof Package Generated:** `2026-12-21 13:12:13 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `46b53a58c4157d6e279232d013010d24ed610eb34fc93c33e24755bd1e236fde`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 13:12:07 UTC** (signed by DigiCert, serial `0x6808BBC2789E52F9AFE64FC8374E0688`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 13:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf` | 416,224 | `5612a7fb2a8eef9d14bce3d176e7ab36055a336066662e56f1de8aed7ba68572` |
| `tate_shafarevich_number_field_curves_discrete_selmer_v1.tex` | 45,283 | `c3ed841d4af48aa8748f4000875ffcc08c08a2eaeb35d93eb09cb95607d0d580` |
| `tate_shafarevich_number_field_curves_discrete_selmer_v1_source.zip` | 16,540 | `ab3ccfd97da03cad4d7a50b7b6c147edc0ddc33acec13344054ad2e9eeecdfb8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `46b53a58c4157d6e279232d013010d24ed610eb34fc93c33e24755bd1e236fde`) at **`2026-12-21 13:12:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf.tsr` certifies `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf` (SHA-256 `5612a7fb2a8eef9d14bce3d176e7ab36055a336066662e56f1de8aed7ba68572`) at **`2026-12-21 13:12:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `46b53a58c4157d6e279232d013010d24ed610eb34fc93c33e24755bd1e236fde`) — **Pending Bitcoin confirmation — submitted 2026-12-21 13:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf.ots` certifies `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf` (SHA-256 `5612a7fb2a8eef9d14bce3d176e7ab36055a336066662e56f1de8aed7ba68572`) — **Pending Bitcoin confirmation — submitted 2026-12-21 13:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25489762
- **GitHub:** https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25489762`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tate-shafarevich-number-field-curves-discrete-selmer (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf` and `tate_shafarevich_number_field_curves_discrete_selmer_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
