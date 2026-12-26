<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Partial formalization: Theorems 1.1, 1.2, 3.1, and 4.4, Propositions 2.4, 4.2, and 4.3, Lemmas 2.1–2.3, 3.2–3.3, and 4.1, Corollary 3.4, the Section 2 torus examples, and the discrete Selmer conjecture have conditional algebraic, valuation-theoretic, and cohomological proofs checked in Lean given cited theorems from the literature together with six families of steps of this paper's own proof packaged in the stated arithmetic-geometric input structures (listed below; no custom axioms), alongside five unconditional algebraic cores.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof step checked by Lean's kernel | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_tate-shafarevich-number-field-curves-discrete-selmer/
<!-- LIVE-LINKS-END -->

# Tate–Shafarevich Finiteness Breaks on Number-Field Curves, Yet the Discrete Selmer Conjecture Holds: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_tate-shafarevich-number-field-curves-discrete-selmer) ([doi:10.5281/zenodo.25489762](https://doi.org/10.5281/zenodo.25489762)).

Theorem numbers as in version 1 of the paper.

This folder contains 23 checked Lean 4 (`v4.35.0`) statements covering Theorems 1.1, 1.2, 3.1, and 4.4; Propositions 2.4, 4.2, and 4.3; Lemmas 2.1, 2.2, 2.3, 3.2, 3.3, and 4.1; Corollary 3.4; the Section 2 torus examples; and the discrete Selmer conjecture (`[ST]`, Conjecture 3.8).

Of the 23 checked statements, 5 algebraic core statements are proved unconditionally (`hensel_principal_unit_root`, `prop_2_4_kummer_quotient_surjective`, `prop_2_4_linear_factors_indep`, `example_2_q_t_branch_square_classes`, `prop_4_2_incidence_dimension_and_pairing`) and 18 statements are proved conditionally given cited external literature theorems and arithmetic-geometric input structures defined inside `RegistryChallenge.lean`, `DiscreteSelmer/Defs/SurfaceSpreading.lean`, and `DiscreteSelmer/Defs/Core.lean` (no custom axioms).

**Mechanical checks vs. mathematical scope:** Lean 4 and `nanoda` verify that the solution library (`DiscreteSelmer` / `RegistrySolution`) proves the 5 unconditional and 18 conditional declarations in `RegistryChallenge.lean` with no custom axioms, and `lake comparator` verifies exact statement equality between challenge and solution. How the 18 conditional declarations relate to the scheme-level statements of version 1 of the paper — including which geometric objects are constructed directly from Mathlib schemes (`DiscreteSelmer/Defs/SurfaceSpreading.lean`) and which external theorems are packaged as typed inputs — is documented explicitly below and in `formalization.yaml` (`fidelity.divergences`).

**Cited external theorems and arithmetic-geometric setups (not formalized in Mathlib; entered as typed inputs):**
- Local reciprocity (`[CFT]`, Ch. I, Theorem 1.1(b)), knot-group finiteness, and Tate's knot-group dual embedding into `Hom(⋀² B, ℚ/ℤ)` (`[FLN]`, Theorem 6.1 and Lemma 6.4);
- Spreading out of smooth geometrically integral fibres and curves to surfaces (`EGA IV₃`, Grothendieck, §§8.8–8.10 / Thm. 8.10.5 pp. 37–39 & Thm. 12.2.4 p. 183: spreading-out DVR pairs `(R_p, S_p)` and scheme-level curve-to-surface spreading `SurfaceSpreadData`), relative étale coordinate DVRs (`EGA IV₄`, Grothendieck, Prop. 17.11.4 p. 79 / Stacks Tag 02GH), regular Kummer radical theory over `k(t)`, and Riemann–Hurwitz branch-disjoint pullback of regular covers over `ℙ¹`;
- Geometric Brauer finiteness (`[Goel]`, Theorem 1.2), open restriction on Brauer groups (`[Qin]`, Proposition 2.1), and the normalized Leray lift (`[GoelPos]`, Section 4);
- Chow `K/k`-trace, Lang–Néron, and Weil generic injectivity on smooth bases (`[AbTrace]`, Section 2 and Theorems 2.1, 6.8, and 6.12), biduality, inversion on `Pic/Pic⁰`, and Poincaré reducibility (`[AbMilne]`, Sections 9–10, 20, and Proposition 12.1), Mordell–Weil over finitely generated fields, Hochschild–Serre, and Kummer sequences;
- Purity of the branch locus (`[AbStacks]`, Tag 0BMB) and properness `A(K_v) = 𝒜(R_v)`;
- Reduction of Conjecture 3.8 to `T_ℓ Sha_U(A) = 0` (`[ST]`, Proposition 3.7);
- Bertini's theorem (`Stacks`, Tag 0G4G), Hilbert irreducibility over finitely generated characteristic-zero fields (Serre, *Topics in Galois Theory*, §3.4), Chevalley's theorem for connected algebraic groups, and trivial `H¹` of twists of unipotent groups in characteristic zero.

**Scope notes (what is proved in Lean vs. packaged in the typed input structures):**
- **Lemmas 2.1–2.3:** Lemma 2.1 proves `(Eˣ)^{m²} ⊆ N_{E'/E}(E'ˣ)` from `[CFT]`, `[FLN]`, `knot_finite`, and self-contained Pontryagin character separation. Lemma 2.2 proves `a^{m² e_v}` and `a^{m³}` are local norms from supplied `e_v > 0`, `inertiaGen` of order `e_v` (deriving `e_v ∣ m`), Lemma 2.1 on residue fields, supplied unit-norm reduction with exponent `e_v`, and unconditional Hensel's lemma (without `IsFractionRing Ow Lw`). Lemma 2.3 constructs `dvrVal` from the supplied spreading-out DVR pair `(R_p, S_p)` in `VerticalSpreadingData` and proves surjectivity, ultrametricity, restriction to `padicValRat p` on `ℚˣ`, and `n ∣ ν_p(N_{L/K} x)` (via the internal proof lemma `ν_p(N_{L/K} x) = [L:K] · w_p(x)`).
- **Proposition 2.4 (`prop_2_4_norm_curve`) and Section 2 examples (`example_2_q_t_seven_dim_torus`, `example_2_everywhere_good_reduction`):** For Proposition 2.4, Lean proves existence of four pairwise disjoint free `Gal(F/k)`-orbits, mod-`m` linear-factor independence in `RatFunc F`, Kummer quotient surjectivity, construction of `L₀ = fixedField (ker φ)` with `Gal(L₀/k(t)) ≃* (ℤ/m)⁴`, and base-field regularity `IsRegularOverBase k L₀`, given regular Kummer radical extension existence (`kummerOverLine`) and Riemann–Hurwitz pullback restricted to regular covers (`pullbackCover`) in `NumberFieldCurveData` (geometric connectedness of `L` is not asserted as a Lean conclusion). For Example 1 (`QSevenDimTorusData`), Lean specifies `L = ℚ(t)(r₀, r₁, r₂)` with `r₀² = t, r₁² = t - 9, r₂² = t - 25` and proves `[L : ℚ(t)] = 8` from the radical presentation and local degree `d ∣ 4` for supplied branch factors of the four indicated kinds (`0, 9, 25, ∞`) via Hensel's lemma given `BranchLocalDVRData`. For Example 2 (`EverywhereGoodReductionData m`), Lean specifies `r i ^ m = f i` generating `L` and proves mod-`m` radical independence of `f_i` in `Kˣ/(Kˣ)^m` and `m ∣ ordAt v (div f_i)`, while Kummer degree (`kummerDeg`), unramifiedness (`unram_of_dvd_ord`), and concrete genus-2 curve / good-reduction torus construction remain external packaged inputs.
- **Lemmas 3.2–3.3, Theorem 1.2, Corollary 3.4, and Discrete Selmer Conjecture:** Lemma 3.2 uses the full geometric Kummer map `H¹(Ū', 𝒜[2]) → H¹(Ū', 𝒜)` before intersecting with `G_k`-invariants to deduce finiteness of `H¹(Ū, 𝒜)^{G_k}` from geometric Brauer finiteness. Lemma 3.3 proves both unique extension and smooth-locus vanishing from Kummer lifting, properness (`intToLoc_inj`, `proper_kummer_diff`), purity (`purity_extend`), and Weil generic injectivity (`smoothToGeneric_inj`). Theorem 1.2 proves finiteness of `Sha_U(A)` on an abstract open/divisor interface (externally implying `Sha_X(A)` finite via `Sha_X(A) ⊆ Sha_U(A)`). Corollary 3.4 Part 1 proves an additive-group isomorphism between the inverse-limit specialization kernel and `SigmaCompletion` from compatible Kummer maps with left injectivity and middle exactness (continuous `π₁`-cohomology identification is external), and Part 2 (`TateHilbertDensityData`) chooses a prime `ℓ` coprime to a torsion annihilator of `A(K)` and proves simultaneous injectivity across all nonempty prime sets from abstract point-selection and mod-`ℓ` Kummer factorization inputs (`hilbert_irred_point`; Zariski-density interpretation is external). `discrete_selmer_conjecture` proves `T_ℓ Sha_U(A) = 0` from Theorem 1.2 and applies `[ST]` Proposition 3.7 (`st_prop_3_7`) on abstractly supplied groups.
- **Lemma 4.1 and Section 4 (`lemma_4_1_hi_constants`, `prop_4_2_hi_special`, `prop_4_3_hi_choices`, `theorem_4_4_hi_solvable`, `theorem_1_1_main`):** Lean models `M ⊗ Div(V)` as `VPrimes →₀ M` and proves orbit-sum finite generation of `B` from intermediate Picard data (`pullback_single`, `principalLift_H`), injectivity of `H¹(R_v, T) → H¹(K_v, T)` from the supplied equivariantly split valuation sequence, and the Shapiro kernel criterion in `GroupH1 F A`. Proposition 4.2 (`SemiabelianGeneralHyperplaneData`) shares a single ambient `H1_K_S` and `integralS` with one-directional transfer `ambientIntegral` into each `H ∈ generalHyperplanes`, derives `|F|`-annihilation on `connect_AD` from `card_nsmul_eq_zero_groupH1`, proves the constants-reduction comparison, and proves finite fibres on `integralS` (taking Bertini hyperplane nonemptiness and nested `proper_connect_int` as typed inputs). Proposition 4.3 (`FiniteChoicesData`) uses genuine Mathlib scheme objects (`DiscreteSelmer/Defs/SurfaceSpreading.lean`: `SmoothQuasiProjectiveSurfaceOverCurve`, `SemiabelianSchemeExtension`, small étale cohomology `groupSchemeEtaleH1Over`, and `RelativeEtaleCoordinateDVR`) and proves in Lean `H¹(R_v, S) ↪ H¹(K_v, S)` (`semiabelian_intToLoc_S_inj`), `Frac(R)`-to-`R` valuative extension of finite-cover points (`valuative_extend_over_dvr` from Mathlib's `IsProper.eq_valuativeCriterion`, closing EGA II Thm. 7.3.8 / Stacks 0BX5), the reduction identity at `vHit` and `R`-integrality of the reduced difference, shared-uniformizer valuation equality, horizontal torus lifting (`semiabelian_lift_integral_at`), and vertical DVR torus lifting (taking EGA IV₃ Thms. 8.10.5 & 12.2.4, Serre §3.4 Thm. 3.4.1, and EGA IV₄ Prop. 17.11.4 / Stacks 02GH together with paper-specific comparison and shared-uniformizer compatibility laws as typed inputs in `SurfaceSpreadData`, `VerticalDVRSharedUnifData`, and `VerticalDVRSchemeData`). Theorem 4.4 proves `decompSubgroup = ⊤` from `fibre_transitive`, proves `Function.Injective G0_to_S` from the supplied twisted Chevalley exact sequence `H¹(K, U_β) → H¹(K, G°_β) → H¹(K, S_β)` with trivial `U_twist β`, and proves the `c_v^* z` local evaluation condition from local exactness and supplied pushforward compatibility `hpush_z`. Theorem 1.1 proves `(i) ↔ (ii) ↔ (iii)` and proves `Sha_C(T) ↪* Sha_X(T)` by restricting the ambient `MulEquiv` on `NormQuotient C.K L` along `placeEmbed` for the cover returned by `C.pullbackCover` on abstract `MainVarietyContext` (where `CurvePullbackData` requires base-field regularity of the input cover `L₀`, not output `L`; concrete variety and algebraic-group realization remains external).

**Consistency witnesses:** `DiscreteSelmer/Witnesses/SurfaceExamples.lean` and `DiscreteSelmer/Witnesses/Consistency.lean` provide kernel-verified witnesses for 27 of the 32 structures declared in `DiscreteSelmer/Defs/SurfaceSpreading.lean` and `DiscreteSelmer/Defs/Core.lean` (including concrete Mathlib schemes `exampleCurveQ = 𝔸¹_ℚ`, `exampleSurfaceQ = 𝔸¹_B ⟶ B` embedded openly in `ℙ¹_B`, rank-1 semiabelian torus `1 → 𝔾_{m,𝒰} → 𝔾_{m,𝒰} → 0_𝒰 → 1`, `exampleRelativeEtaleDVR` at `(T, X)` with DVR local ring `ℚ[T]_{(T)}`, `SurfaceSpreadData`, `VerticalDVRSharedUnifData`, `VerticalDVRSchemeData`, `LocalCurvePlaceData`, `VerticalSpreadingData ℚ ℚ`, `AbelianPlaceFactor`, `TateHilbertDensityData`, `SemiabelianGeneralHyperplaneData`, `FiniteComponentShaInput`, and `AbelianPointSpecData` with nontrivial group carriers). The five unwitnessed Section 2 structures (`CurvePullbackData`, `NumberFieldCurveData`, `BranchLocalDVRData`, `QSevenDimTorusData`, `EverywhereGoodReductionData`) and the low-transcendence-degree (`trdeg_k = 0, dimX = 1`) branch of `MainVarietyContext` are not witnessed there.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, definitions, and proof structure, and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps each paper result to its Lean declaration.

`RegistryChallenge.lean` is the one file with open proofs. It is self-contained (importing only Mathlib, with all compared definitions matching `DiscreteSelmer/Defs/Core.lean`) and states the 23 compared theorems for an independent check with `lake comparator` against `RegistrySolution.lean` (`comparator.json`).

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 23 distinct declarations across 23 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To inspect the types and axioms of the 23 compared theorems directly, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
