# Tate–Shafarevich Finiteness Breaks on Number-Field Curves, Yet the Discrete Selmer Conjecture Holds

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Abstract

Let $K$ be the function field of a smooth geometrically integral variety of positive dimension over a finitely generated field $k$ of characteristic zero. We use completions only at the prime divisors of this variety. We prove that the localization map on torsors has finite fibres for every algebraic group with solvable identity component if and only if the transcendence degree of $K$ over the rationals is at least two. On every curve over a number field, for each $m > 1$ we construct a norm-one torus whose Tate–Shafarevich group contains infinitely many independent classes of order $m$. This answers a question of Harari and Szamuely negatively even over $\mathbb{Q}(t)$. For abelian varieties finiteness holds in every positive dimension. In fact specialization of abelian torsors at any one closed point of a smooth base of good reduction has finite kernel. We deduce the discrete Selmer conjecture of Saïdi and Tamagawa and simultaneous specialization for the full Tate module over finitely generated fields of characteristic zero.

## Publication & Chronology

- **Public version:** `v1` (`December 21, 2026, 13:08 UTC`)
- **Zenodo / DataCite DOI (`v1`):** `https://doi.org/10.5281/zenodo.25489762`
- **Zenodo Concept DOI (latest version):** `https://doi.org/10.5281/zenodo.25489761`
- **GitHub release (`v1`):** `https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/v1` (`2026-12-21, 13:06 UTC`)
- **Cryptographic timestamp proofs:** `https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/main/timestamps`
- **MSC 2020:** 11G35 (Primary); 14G25, 11E72, 14K15 (Secondary)

## Formalization Status

Partial Lean 4 (`v4.35.0`) formalization (checked by Lean 4 and `nanoda 0.4.32`; statements compared with `lake comparator`): 23 checked statements (5 unconditional algebraic cores and 18 conditional algebraic, valuation-theoretic, and cohomological deductions) covering Theorems 1.1, 1.2, 3.1, and 4.4, Propositions 2.4, 4.2, and 4.3, Lemmas 2.1, 2.2, 2.3, 3.2, 3.3, and 4.1, Corollary 3.4, the Section 2 torus examples, and the discrete Selmer conjecture of version 1 of the paper, conditional on cited external literature results and six own-paper proof families packaged in the typed arithmetic-geometric input structures (Section 2 local/Kummer/branch setups, Section 3 Brauer/extension/specialization setups, and Section 4 divisor/hyperplane/surface-spreading/solvable setups); see [`lean/README.md`](lean/README.md).

Lean 4 source: https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer/tree/main/lean

## Building the Paper

```bash
pdflatex tate_shafarevich_number_field_curves_discrete_selmer_v1.tex
pdflatex tate_shafarevich_number_field_curves_discrete_selmer_v1.tex
```

## Rights

Manuscript PDF and LaTeX source: Copyright (C) Dave Goel 2026–now. All rights reserved. Lean 4 formalization (`lean/`) and repository documentation: Copyright (C) Dave Goel 2026–now, licensed under the Apache License, Version 2.0 (see [`LICENSE`](LICENSE), [`LICENSE-APACHE`](LICENSE-APACHE), and [`NOTICE`](NOTICE)).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-21 13:12:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981065** (`2026-12-21 13:24:15 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
