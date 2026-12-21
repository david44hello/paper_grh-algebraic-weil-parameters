# Cryptographic Timestamp Proof — paper_grh-algebraic-weil-parameters (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grh-algebraic-weil-parameters (v1)`
- **Proof Package Generated:** `2026-12-21 06:10:01 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `533d81093ea53b536aa75425ad94ceae8b37a9cb845d242fe6cf0463367d15d4`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-21 06:09:53 UTC** (signed by DigiCert, serial `0xEFBB66096CCF4DE5547C4263BE34401A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-21 06:09 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_algebraic_weil_parameters_v1.pdf` | 406,378 | `fd23e81a0414bd0c90922d66373b009bd682af35b3a2e706b5fc1256414788e5` |
| `grh_algebraic_weil_parameters.tex` | 37,827 | `66428021e39d71b5037397a3b85518d519d216c391efc152e990974983a8cb7e` |
| `grh_algebraic_weil_parameters_v1_source.zip` | 14,943 | `6c9332bdbe507f02d84789679cb53951ff0410d6b4b61d0608f048020f5812a4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `533d81093ea53b536aa75425ad94ceae8b37a9cb845d242fe6cf0463367d15d4`) at **`2026-12-21 06:09:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_algebraic_weil_parameters_v1.pdf.tsr` certifies `grh_algebraic_weil_parameters_v1.pdf` (SHA-256 `fd23e81a0414bd0c90922d66373b009bd682af35b3a2e706b5fc1256414788e5`) at **`2026-12-21 06:09:53 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `533d81093ea53b536aa75425ad94ceae8b37a9cb845d242fe6cf0463367d15d4`) — **Pending Bitcoin confirmation — submitted 2026-12-21 06:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `grh_algebraic_weil_parameters_v1.pdf.ots` certifies `grh_algebraic_weil_parameters_v1.pdf` (SHA-256 `fd23e81a0414bd0c90922d66373b009bd682af35b3a2e706b5fc1256414788e5`) — **Pending Bitcoin confirmation — submitted 2026-12-21 06:09 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25473552
- **GitHub:** https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v1
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25473552`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_grh-algebraic-weil-parameters`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grh-algebraic-weil-parameters (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_algebraic_weil_parameters_v1.pdf` and `grh_algebraic_weil_parameters_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
