# Tate–Shafarevich Finiteness Breaks on Number-Field Curves, Yet the Discrete Selmer Conjecture Holds

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/WSTAR.KKJAC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25678633  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25489761

## Abstract

Let K be the function field of a smooth geometrically integral variety of positive dimension over a finitely generated field k of characteristic zero. We use completions only at the prime divisors of this variety. We prove that the localization map on torsors has finite fibres for every algebraic group with solvable identity component if and only if the transcendence degree of K over the rationals is at least two. On every curve over a number field, for each m>1 we construct a norm-one torus whose Tate–Shafarevich group contains infinitely many independent classes of order m. This answers a question of Harari and Szamuely negatively even over Q(t). For abelian varieties finiteness holds in every positive dimension. In fact specialization of abelian torsors at any one closed point of a smooth base of good reduction has finite kernel. We deduce the discrete Selmer conjecture of Saïdi and Tamagawa and simultaneous specialization for the full Tate module over finitely generated fields of characteristic zero.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/main/lean

## Contents

- `paper/tate_shafarevich_number_field_curves_discrete_selmer_v2.pdf`: the paper (v2, 10 pages).
- `paper/tate_shafarevich_number_field_curves_discrete_selmer_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 13:12:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:20:20 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981809** (`2026-12-27 07:42:47 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
