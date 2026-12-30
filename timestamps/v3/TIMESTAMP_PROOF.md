# Cryptographic Timestamp Proof — paper_ding-clutter-3ideal-order11 (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_ding-clutter-3ideal-order11 (v3)`
- **Proof Package Generated:** `2026-12-30 15:35:09 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5f7974efaf5d53b6f7c2c8d0d5507276bc0f6bf18c878f7a485e7a3312ee2a00`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 15:35:07 UTC** (signed by DigiCert, serial `0x30DF8AAEF27F69764F38FE12ABDFC009`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 15:35 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf` | 751,894 | `e26063197bd4b72c113f2223c8b95c842f8a11d0d55e55530d31b4305fac6827` |
| `Goel_Ding_3Ideal_Clutter_Order11_v3.tex` | 204,224 | `c196f7393ba0525d46dd30ab505a88728151ed186877b201cc9accd0a78a1777` |
| `Goel_Ding_3Ideal_Clutter_Order11_v3_source.zip` | 58,949 | `e11774d90eaf2a321846c512202fb020782328e539a1f38a93727089256d8bc3` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5f7974efaf5d53b6f7c2c8d0d5507276bc0f6bf18c878f7a485e7a3312ee2a00`) at **`2026-12-30 15:35:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf.tsr` certifies `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf` (SHA-256 `e26063197bd4b72c113f2223c8b95c842f8a11d0d55e55530d31b4305fac6827`) at **`2026-12-30 15:35:07 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5f7974efaf5d53b6f7c2c8d0d5507276bc0f6bf18c878f7a485e7a3312ee2a00`) — **Pending Bitcoin confirmation — submitted 2026-12-30 15:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf.ots` certifies `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf` (SHA-256 `e26063197bd4b72c113f2223c8b95c842f8a11d0d55e55530d31b4305fac6827`) — **Pending Bitcoin confirmation — submitted 2026-12-30 15:35 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25797160
- **GitHub:** https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25797160`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_ding-clutter-3ideal-order11/tree/v3`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_ding-clutter-3ideal-order11`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_ding-clutter-3ideal-order11 (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf` and `Goel_Ding_3Ideal_Clutter_Order11_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
