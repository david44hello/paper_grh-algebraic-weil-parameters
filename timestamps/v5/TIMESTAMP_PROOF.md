# Cryptographic Timestamp Proof — paper_grh-algebraic-weil-parameters (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_grh-algebraic-weil-parameters (v5)`
- **Proof Package Generated:** `2026-12-23 22:10:18 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `f2747592edda69ef2eda9bed70c5a5b76a4cb553a62324f7c9b3030c6646d4ab`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 22:10:16 UTC** (signed by DigiCert, serial `0xDFC4F463CE8724C550512D6DE3CFC5F7`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #981356 at 2026-12-23 22:28:52 UTC** (block hash `00000000000000000000793c868d9fd19e3238974b77a7f8f566e5e1dd4cef29`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `grh_algebraic_weil_parameters_v5.pdf` | 519,232 | `2e85865fda94f512da1fa532a505a3fb44c7fd5203106506171b206994c8e099` |
| `grh_algebraic_weil_parameters_v5.tex` | 61,237 | `4010e7263f8a98fb078cc40eee0491d35c21508f0744d52fa46607bc42f81858` |
| `grh_algebraic_weil_parameters_v5_source.zip` | 61,837 | `afa73b1773579435c50112c42c68bd37c2ace32f2879a06045c8278afd03bd73` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `f2747592edda69ef2eda9bed70c5a5b76a4cb553a62324f7c9b3030c6646d4ab`) at **`2026-12-23 22:10:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `grh_algebraic_weil_parameters_v5.pdf.tsr` certifies `grh_algebraic_weil_parameters_v5.pdf` (SHA-256 `2e85865fda94f512da1fa532a505a3fb44c7fd5203106506171b206994c8e099`) at **`2026-12-23 22:10:16 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `f2747592edda69ef2eda9bed70c5a5b76a4cb553a62324f7c9b3030c6646d4ab`) — **Confirmed in Bitcoin block #981356 at `2026-12-23 22:28:52 UTC`** (block `00000000000000000000793c868d9fd19e3238974b77a7f8f566e5e1dd4cef29`).
- **OpenTimestamps (`.ots`):** `grh_algebraic_weil_parameters_v5.pdf.ots` certifies `grh_algebraic_weil_parameters_v5.pdf` (SHA-256 `2e85865fda94f512da1fa532a505a3fb44c7fd5203106506171b206994c8e099`) — **Confirmed in Bitcoin block #981356 at `2026-12-23 22:28:52 UTC`** (block `00000000000000000000793c868d9fd19e3238974b77a7f8f566e5e1dd4cef29`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25582195
- **GitHub:** https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25582195`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_grh-algebraic-weil-parameters/tree/v5`): `http_520` (Best-effort ping returned HTTP 520 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_grh-algebraic-weil-parameters`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_grh-algebraic-weil-parameters (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `grh_algebraic_weil_parameters_v5.pdf` and `grh_algebraic_weil_parameters_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
