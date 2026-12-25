/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Defs.Core
import DiscreteSelmer.Proofs.Section2Core
import DiscreteSelmer.Proofs.Section2Curve
import DiscreteSelmer.Proofs.Section3Abelian
import DiscreteSelmer.Proofs.Section3Tate
import DiscreteSelmer.Proofs.Section4Torus
import DiscreteSelmer.Proofs.Section4Main

@[expose] public section

namespace DiscreteSelmer.Paper

universe u

/-!
# Formal Statements (Version 1)

*Tate–Shafarevich Finiteness Breaks on Number-Field Curves, Yet the Discrete Selmer
Conjecture Holds* (version 1, Zenodo `25489762`).

Every theorem below is proved from Lean's three standard foundations (`propext`,
`Classical.choice`, `Quot.sound`) with zero custom axioms; published external
results cited in the paper appear strictly as explicit typed hypotheses inside the data
structures of `DiscreteSelmer.Defs.Core`. Theorem numbers match version 1 of the public PDF.
-/

/-! ## Section 2: Infinitely many classes on curves -/

/-- **Lemma 2.1 (`norm:number`).**
Let `E'/E` be a finite abelian extension of number fields with Galois group `B ≃* Gal(E'/E)`
of exponent dividing `m > 0`, given local reciprocity (`[CFT]`, Ch. I, Theorem 1.1(b)) and
Tate's knot-group dual embedding into `Hom(⋀² B, ℚ/ℤ)` (`[FLN]`, Theorem 6.1 and Lemma 6.4)
as packaged in `NumberFieldNormInputs E E' m`.
Then for every `a ∈ Eˣ`, the power `a^{m²}` belongs to the global norm subgroup
`N_{E'/E}(E'ˣ)`. -/
theorem lemma_2_1_norm_number
    {E E' : Type u} [Field E] [Field E'] [NumberField E] [NumberField E']
    [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E']
    {m : ℕ} (D : NumberFieldNormInputs E E' m) (a : Eˣ) :
    a ^ (m ^ 2) ∈ normSubgroup E E' :=
  DiscreteSelmer.Proofs.proof_lemma_2_1_norm_number D a

/-- **Hensel's Lemma for principal units in a complete DVR of residue characteristic zero**
(unconditional step used inside Lemma 2.2):
Let `R` be a complete discrete valuation ring (`IsDiscreteValuationRing R`,
`IsAdicComplete (IsLocalRing.maximalIdeal R) R`) whose residue field has characteristic zero,
let `d > 0` be a positive integer, and let `q ∈ Rˣ` satisfy `residue q = 1`.
Then there exists `c ∈ Rˣ` such that `c ^ d = q`. -/
theorem hensel_principal_unit_root
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharZero (IsLocalRing.ResidueField R)]
    {d : ℕ} (hd : 0 < d) (q : Rˣ) (hq : IsLocalRing.residue R (q : R) = 1) :
    ∃ c : Rˣ, c ^ d = q :=
  DiscreteSelmer.Proofs.proof_hensel_principal_unit_root hd q hq

/-- **Lemma 2.2 (`norm:local`).**
Let `D : LocalCurvePlaceData m` be a complete DVR `R_v` of residue characteristic zero with
fraction field `K_v`, number-field residue field `E`, and abelian Galois extension `L_w/K_v`
of exponent dividing `m > 0`, ramification index `e_v > 0`, and cited CFT / Tate knot inputs
on the residue extension `E'/E`.
Then for every unit `a ∈ R_vˣ` (in particular every `a ∈ kˣ`):
1. `a^{m² e_v}` lies in `N_{L_w/K_v}(L_wˣ)`;
2. `a^{m³}` lies in `N_{L_w/K_v}(L_wˣ)`. -/
theorem lemma_2_2_norm_local
    {m : ℕ} (D : LocalCurvePlaceData.{u} m) (a : D.Rvˣ) :
    (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 2 * D.e_v) ∈
        normSubgroup D.Kv D.Lw ∧
    (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 3) ∈
        normSubgroup D.Kv D.Lw :=
  DiscreteSelmer.Proofs.proof_lemma_2_2_norm_local D a

/-- **Lemma 2.3 (`norm:vertical`).**
Let `L / K` be a finite extension of degree `n = [L : K]` of a characteristic-zero curve
function field `K`, given the spreading-out valuation data `D : VerticalSpreadingData K L`
(finite excluded prime set `D.badPrimes`, smooth special fibres with uniformizer `p` and
unique upstairs prime of residue degree `n`).
Then for every rational prime `p ∉ D.badPrimes`, there exists an additive discrete valuation
`ν_p : Additive Kˣ →+ ℤ` such that:
1. `ν_p` restricts on `ℚˣ` to `padicValRat p`;
2. `n ∣ ν_p(x)` for every `x ∈ N_{L/K}(Lˣ)`. -/
theorem lemma_2_3_norm_vertical
    {K L : Type u} [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L]
    (D : VerticalSpreadingData K L) (p : ℕ) (hp : p.Prime) (hnot : p ∉ D.badPrimes) :
    ∃ ν : Additive Kˣ →+ ℤ,
      Function.Surjective ν ∧
      (∀ (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0),
        min (ν (Additive.ofMul x)) (ν (Additive.ofMul y)) ≤
          ν (Additive.ofMul (Units.mk0 ((x : K) + (y : K)) hxy))) ∧
      (∀ q : ℚˣ, ν (Additive.ofMul (Units.map (Rat.castHom K).toMonoidHom q)) =
        padicValRat p (q : ℚ)) ∧
      (∀ x ∈ normSubgroup K L, (Module.finrank K L : ℤ) ∣ ν (Additive.ofMul x)) :=
  DiscreteSelmer.Proofs.proof_lemma_2_3_norm_vertical D p hp hnot

/-- **Proposition 2.4, algebraic core (a): Kummer semidirect quotient surjectivity**
(unconditional):
For any finite group `Γ`, integer `m : ℕ`, and homomorphism `χ : Γ →* (ZMod m)ˣ`, the
homomorphism `kummerQuotientMap m χ : ((Fin 4 × Γ → ZMod m) ⋊ Γ) →* (Fin 4 → ZMod m)`
is surjective even when restricted to the geometric normal subgroup `Fin 4 × Γ → ZMod m`. -/
theorem prop_2_4_kummer_quotient_surjective
    {Γ : Type u} [Group Γ] [Fintype Γ] (m : ℕ) (χ : Γ →* (ZMod m)ˣ) :
    Function.Surjective (fun f : Multiplicative (Fin 4 × Γ → ZMod m) =>
      kummerQuotientMap m χ (SemidirectProduct.inl f)) :=
  DiscreteSelmer.Proofs.proof_prop_2_4_kummer_quotient_surjective m χ

/-- **Proposition 2.4, algebraic core (b): Independence of linear factors modulo `m`-th powers**
(unconditional):
Over any field `Ω`, for any integer `m > 1` and finitely many pairwise distinct constants
`c : Fin r → Ω`, the linear polynomials `X - C (c i)` in `RatFunc Ω` are `ℤ/mℤ`-linearly
independent modulo `m`-th powers in `(RatFunc Ω)ˣ`: if `∏ i, (X - C (c i))^{e i} = g^m`
for `e : Fin r → ℕ` and `g ∈ (RatFunc Ω)ˣ`, then `m ∣ e i` for every `i`. -/
theorem prop_2_4_linear_factors_indep
    {Ω : Type u} [Field Ω] {r m : ℕ} (hm : 1 < m)
    (c : Fin r → Ω) (hc : Function.Injective c)
    (e : Fin r → ℕ) (g : (RatFunc Ω)ˣ)
    (hrel : (∏ i : Fin r, (ratFuncXSubCUnit (c i)) ^ (e i)) = g ^ m) :
    ∀ i : Fin r, m ∣ e i :=
  DiscreteSelmer.Proofs.proof_prop_2_4_linear_factors_indep hm c hc e g hrel

/-- **Proposition 2.4 (`norm:curve`).**
Let `C : NumberFieldCurveData m` (`m > 1`) be a smooth projective geometrically integral
curve over a number field `k` with function field `K`, equipped with cyclotomic extension
`F = k(ζ_m)`, regular Kummer radical theory over `k(t)`, and Riemann–Hurwitz branch-disjoint
pullback on regular `(ℤ/m)⁴`-Galois extensions `L₀ / k(t)`.
Constructing 4 pairwise disjoint free `Gal(F/k)`-orbits, applying
`prop_2_4_linear_factors_indep` and `prop_2_4_kummer_quotient_surjective`, and proving that
`L₀ = fixedField (ker φ)` is regular over `k` yields a `(ℤ/m)⁴`-Galois extension `L/K` whose
Tate–Shafarevich group `shaSubgroup places` admits an injective additive homomorphism from
`⨁ _ : ℕ, ZMod m`. -/
theorem prop_2_4_norm_curve
    {m : ℕ} (C : NumberFieldCurveData.{u} m) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra C.K L) (_ : FiniteDimensional C.K L)
      (_ : IsGalois C.K L) (places : C.Places → LocalPlaceData C.K L),
      Nonempty ((L ≃ₐ[C.K] L) ≃* Multiplicative (Fin 4 → ZMod m)) ∧
      ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup places),
        Function.Injective φ :=
  DiscreteSelmer.Proofs.proof_prop_2_4_norm_curve C

/-- **Section 2 Concrete Example 1(a): Branch-point square-class verification**
(unconditional):
For the three linear factors `t`, `t - 9`, `t - 25` over any field `Ω` of characteristic zero:
1. `0, 9, 25 ∈ Ω` are pairwise distinct, so `t, t - 9, t - 25` are `ℤ/2ℤ`-linearly independent
   modulo squares in `(RatFunc Ω)ˣ` (used in `example_2_q_t_seven_dim_torus` to prove `[L : ℚ(t)] = 8`);
2. At `t = 0`: `(-25 : ℚ) / (-9 : ℚ) = (5 / 3) ^ 2`;
3. At `t = 9`: `(9 : ℚ) = 3 ^ 2`;
4. At `t = 25`: `(25 : ℚ) = 5 ^ 2` and `(25 - 9 : ℚ) = 4 ^ 2`. -/
theorem example_2_q_t_branch_square_classes
    {Ω : Type u} [Field Ω] [CharZero Ω]
    (e : Fin 3 → ℕ) (g : (RatFunc Ω)ˣ)
    (hrel : (ratFuncXSubCUnit (0 : Ω)) ^ (e 0) *
            (ratFuncXSubCUnit (9 : Ω)) ^ (e 1) *
            (ratFuncXSubCUnit (25 : Ω)) ^ (e 2) = g ^ 2) :
    (∀ i : Fin 3, 2 ∣ e i) ∧
    ((-25 : ℚ) / (-9 : ℚ) = (5 / 3 : ℚ) ^ 2) ∧
    ((9 : ℚ) = 3 ^ 2) ∧
    ((25 : ℚ) = 5 ^ 2) ∧
    ((25 - 9 : ℚ) = 4 ^ 2) :=
  DiscreteSelmer.Proofs.proof_example_2_q_t_branch_square_classes e g hrel

/-- **Section 2 Concrete Example 1(b): A seven-dimensional torus over `ℚ(t)`.**
Given `D : QSevenDimTorusData` (`L = ℚ(t)(r₀, r₁, r₂)` with `r₀² = t, r₁² = t - 9, r₂² = t - 25`),
Lean proves `[L : ℚ(t)] = 8` and local degree `d ∣ 4` for the supplied branch factors and
constructs an injective additive homomorphism
`(⨁ _ : ℕ, ZMod 2) →+ Additive (shaSubgroup D.placeData)` (built in the proof from classes
`[p⁴]` of good rational primes `p`). -/
theorem example_2_q_t_seven_dim_torus (D : QSevenDimTorusData) :
    ∃ φ : (DirectSum ℕ (fun _ => ZMod 2)) →+ Additive (shaSubgroup D.placeData),
      Function.Injective φ :=
  DiscreteSelmer.Proofs.proof_example_2_q_t_seven_dim_torus D

/-- **Section 2 Concrete Example 2: Everywhere good reduction.**
Given `D : EverywhereGoodReductionData m` (`m > 1`, abstract radical and divisor data
modeling the genus-2 example with supplied `kummerDeg`, `unram_of_dvd_ord`, and `verticalData`),
Lean proves mod-`m` radical independence and `m ∣ ordAt v (div f_i)` and constructs an
injective additive homomorphism `(⨁ _ : ℕ, ZMod m) →+ Additive (shaSubgroup D.placeData)`
(built in the proof from classes `[p^{m²}]` of good rational primes `p`). -/
theorem example_2_everywhere_good_reduction
    {m : ℕ} (D : EverywhereGoodReductionData.{u} m) :
    ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup D.placeData),
      Function.Injective φ :=
  DiscreteSelmer.Proofs.proof_example_2_everywhere_good_reduction D

/-! ## Section 3: Specialization of abelian torsors -/

/-- **Lemma 3.2 (`ab:geom`).**
Given `D : AbelianGeomBrauerData` (generic injectivity, `[Goel]` Thm 1.2 + `[Qin]` Prop 2.1
geometric Brauer finiteness, `[GoelPos]` §4 normalized Leray lift, `[AbMilne]` §§9–10, 20
biduality and `1 - [-1]^*`, Kummer + finite `H¹(Ū', 𝒜[2])`), the Galois-invariant geometric
cohomology group `H¹(Ū, 𝒜)^{G_k}` is finite. -/
theorem lemma_3_2_ab_geom (D : AbelianGeomBrauerData.{u}) :
    Finite D.H1_Ubar_A_Gk :=
  DiscreteSelmer.Proofs.proof_lemma_3_2_ab_geom D

/-- **Theorem 3.1 (`ab:point`).**
Given `D : AbelianPointSpecData` (Lemma 3.2 inputs, Chow `K/k`-trace & Lang–Néron `[AbTrace]`
Thms 2.1, 6.8, 6.12, Poincaré reducibility `[AbMilne]` Prop 12.1, Hochschild–Serre,
Mordell–Weil `AddGroup.FG Ac_kc`, and finite-level Kummer data), the specialization kernel
`ker(H¹(U, 𝒜) → H¹(k(c), 𝒜_c))` at any closed point `c ∈ U` is finite. -/
theorem theorem_3_1_ab_point (D : AbelianPointSpecData.{u}) :
    Finite D.sp_c.ker :=
  DiscreteSelmer.Proofs.proof_theorem_3_1_ab_point D

/-- **Lemma 3.3 (`ab:extend`).**
Given `D : AbelianExtendData` (generic injectivity, torsion `H¹(K, A)`, Kummer sequences,
properness `A(K_v) = 𝒜(R_v)`, purity of branch locus `[AbStacks]` Tag 0BMB, and Weil
extension on smooth divisor loci):
1. Every class `x ∈ H¹(K, A)` integral at all `v ∈ U^{(1)}` extends uniquely to a class
   `u ∈ H¹(U, 𝒜)` with `D.toGeneric u = x`;
2. If in addition `D.loc v x = 0` for some `v ∈ U^{(1)}`, then `D.restrictSmooth v u = 0`. -/
theorem lemma_3_3_ab_extend (D : AbelianExtendData.{u})
    (x : D.H1_K_A) (hx : D.IsIntegral x) :
    (∃! u : D.H1_U_A, D.toGeneric u = x) ∧
    (∀ (u : D.H1_U_A), D.toGeneric u = x → ∀ v : D.Divisors, D.loc v x = 0 →
      D.restrictSmooth v u = 0) :=
  DiscreteSelmer.Proofs.proof_lemma_3_3_ab_extend D x hx

/-- **Theorem 1.2 (`mainab`).**
Let `extData : AbelianExtendData` and `ptData : AbelianPointSpecData` be linked on a good
open `U ⊆ X` (`hUA : extData.H1_U_A ≃+ ptData.H1_U_A`) with a prime divisor `v₀ ∈ U^{(1)}`
and a closed point `c` on the smooth locus of `v₀` (`pointOnDiv0`).
Then:
1. The Tate–Shafarevich group `Sha_U(A) = { x ∈ H¹(K, A) | ∀ v ∈ U^{(1)}, loc v x = 0 }`
   is finite (hence `Sha_X(A) ⊆ Sha_U(A)` is finite, including when `trdeg_ℚ K = 1`);
2. The specialization kernel `ker(H¹(U, 𝒜) → H¹(k(c), 𝒜_c))` is finite. -/
theorem theorem_1_2_mainab
    (extData : AbelianExtendData.{u}) (ptData : AbelianPointSpecData.{u})
    (hUA : extData.H1_U_A ≃+ ptData.H1_U_A) (v0 : extData.Divisors)
    (pointOnDiv0 : ∀ u : extData.H1_U_A,
      extData.restrictSmooth v0 u = 0 → ptData.sp_c (hUA u) = 0) :
    Finite { x : extData.H1_K_A // ∀ v : extData.Divisors, extData.loc v x = 0 } ∧
    Finite ptData.sp_c.ker :=
  DiscreteSelmer.Proofs.proof_theorem_1_2_mainab extData ptData hUA v0 pointOnDiv0

/-- **Corollary 3.4 (`ab:tate`), Part 1: Kernel identification on `Σ`-Tate cohomology.**
For any nonempty set of primes `PSet` and `D : TateSpecializationData PSet` (compatible
Kummer maps with left injectivity and middle exactness, finitely generated `A(K)` and
`𝒜_c(k(c))`, and `Theorem 3.1` inputs), the kernel of `D.spLim` on the supplied inverse
systems is isomorphic as an additive group to `SigmaCompletion PSet D.sp_pts.ker`
(identification with continuous `π₁`-cohomology is external). -/
theorem corollary_3_4_ab_tate_kernel
    {PSet : Set ℕ} (hPSet : PSet.Nonempty)
    (hPrimes : ∀ p ∈ PSet, p.Prime)
    (D : TateSpecializationData.{u} PSet) :
    Nonempty (D.spLim.ker ≃+ SigmaCompletion PSet D.sp_pts.ker) :=
  DiscreteSelmer.Proofs.proof_corollary_3_4_ab_tate_kernel hPSet hPrimes D

/-- **Corollary 3.4 (`ab:tate`), Part 2: Simultaneous injectivity from abstract
Hilbert-specialization data.**
Given `D : TateHilbertDensityData` (finitely generated `A(K)`, injective torsion
specialization, and supplied point-selection and mod-`ℓ` Kummer factorization
`hilbert_irred_point`), every `V : D.ZariskiOpen` contains a point `c` (`D.memOpen c V`) at
which `(D.tateAt c PSet).spLim` is injective simultaneously for every nonempty set of primes
`PSet` (geometric interpretation as Zariski density remains external). -/
theorem corollary_3_4_ab_tate_injective
    (D : TateHilbertDensityData.{u}) :
    ∀ V : D.ZariskiOpen, ∃ c : D.ClosedPoint, D.memOpen c V ∧
      ∀ (PSet : Set ℕ), PSet.Nonempty → (∀ p ∈ PSet, p.Prime) →
        Function.Injective (D.tateAt c PSet).spLim :=
  DiscreteSelmer.Proofs.proof_corollary_3_4_ab_tate_injective D

/-- **Discrete Selmer Conjecture (`[ST]`, Conjecture 3.8, deduced after Corollary 3.4).**
Given `D : DiscreteSelmerData` (`Theorem 1.2` inputs on `U` + `[ST]`, Proposition 3.7):
1. `T_ℓ Sha_U(A) = 0` (`Subsingleton (TateModuleOfTorsion {ℓ} D.Sha_U_A)`) for every prime `ℓ`;
2. The discrete Selmer conjecture holds (`D.kummerImage = ⊤`). -/
theorem discrete_selmer_conjecture (D : DiscreteSelmerData.{u}) :
    (∀ ℓ : ℕ, ℓ.Prime → Subsingleton (TateModuleOfTorsion {ℓ} D.Sha_U_A)) ∧
    D.kummerImage = ⊤ :=
  DiscreteSelmer.Proofs.proof_discrete_selmer_conjecture D

/-! ## Section 4: Specialization at a divisor and the role of the constant field -/

/-- **Lemma 4.1 (`hi:constants`).**
Given `D : TorusDivisorModuleData` (splitting cover `V/U` with finite Galois group `F`,
exact sequences for `M ⊗ lˣ`, `M ⊗ E`, `M ⊗ Lˣ`, `M ⊗ P`, `VPrimes →₀ M`, `M ⊗ Pic(V)`,
finitely generated `M ⊗ (E/lˣ)`, `M ⊗ Pic(V)`, and intermediate Picard groups `Pic(V/H)`,
from which orbit-sum finite generation of `B`, local injectivity `H¹(R_v, T) ↪ H¹(K_v, T)`,
and the Shapiro kernel criterion are proved in Lean):
1. The natural map `H¹(F, M ⊗ lˣ) → H¹(F, M ⊗ Lˣ)` has finite kernel;
2. Its image is contained in `I_U(T)` (`D.constantsToGeneric.range ≤ D.integralSubgroup`);
3. Its image has finite index in `I_U(T)`. -/
theorem lemma_4_1_hi_constants (D : TorusDivisorModuleData.{u}) :
    Finite D.constantsToGeneric.ker ∧
    D.constantsToGeneric.range ≤ D.integralSubgroup ∧
    Finite (D.integralSubgroup ⧸
      (D.constantsToGeneric.range.addSubgroupOf D.integralSubgroup)) :=
  DiscreteSelmer.Proofs.proof_lemma_4_1_hi_constants D

/-- **Proposition 4.2, incidence-variety core (unconditional):**
For any `d ≥ 2` and `N ≥ 2`, the equal-image locus dimension `d + N - 1` is strictly less
than the distinct-image incidence dimension `2d + N - 2`; and for any type `C` with at least
two distinct elements and a group `G` acting on `C`, the diagonal and off-diagonal of `C × C`
are disjoint, nonempty, and `G`-stable. -/
theorem prop_4_2_incidence_dimension_and_pairing
    {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {G C : Type u} [Group G] [MulAction G C] (c₁ c₂ : C) (hne : c₁ ≠ c₂) :
    d + N - 1 < 2 * d + N - 2 ∧
    Disjoint { p : C × C | p.1 = p.2 } { p : C × C | p.1 ≠ p.2 } ∧
    ({ p : C × C | p.1 = p.2 }.Nonempty) ∧
    ({ p : C × C | p.1 ≠ p.2 }.Nonempty) ∧
    (∀ (g : G) (p : C × C), p.1 = p.2 → g • p.1 = g • p.2) ∧
    (∀ (g : G) (p : C × C), p.1 ≠ p.2 → g • p.1 ≠ g • p.2) :=
  DiscreteSelmer.Proofs.proof_prop_4_2_incidence_dimension_and_pairing hd hN c₁ c₂ hne

/-- **Proposition 4.2 (`hi:special`).**
Given `D : SemiabelianGeneralHyperplaneData` (`dim U ≥ 2` in `ℙ^N`, `N ≥ 2`), with shared
ambient `D.H1_K_S` and `D.integralS` transferring into each hyperplane package via
`ambientIntegral`: `D.generalHyperplanes` is nonempty and for every `H ∈ D.generalHyperplanes`,
restriction `loc_S divD` to `K_H` has finite fibres on `D.integralS`. -/
theorem prop_4_2_hi_special (D : SemiabelianGeneralHyperplaneData.{u}) :
    D.generalHyperplanes.Nonempty ∧
    ∀ (H : D.Hyperplane) (hH : H ∈ D.generalHyperplanes)
      (y : (D.atHyperplane H hH).H1_Kv_S (D.atHyperplane H hH).divD),
      { s : D.H1_K_S |
        s ∈ D.integralS ∧
          (D.atHyperplane H hH).loc_S (D.atHyperplane H hH).divD (D.ambientEquiv H hH s) = y }.Finite :=
  DiscreteSelmer.Proofs.proof_prop_4_2_hi_special D

/-- **Proposition 4.3 (`hi:choices`).**
Given `D : FiniteChoicesData` (`dim U > 0`, `trdeg_ℚ K = trdeg_ℚ k + dim U ≥ 2`, finite étale
`C → U`, and semiabelian `S`), there are only finitely many `a ∈ H¹(K, S)` such that for
every `v ∈ U^{(1)}`, `a_v = c_v^* z` for some `c_v ∈ C_K(K_v)`. -/
theorem prop_4_3_hi_choices (D : FiniteChoicesData.{u}) :
    { a : D.H1_K_S | ∀ v : D.Divisors, ∃ c : D.C_Kv v, D.loc v a = D.eval_z v c }.Finite :=
  DiscreteSelmer.Proofs.proof_prop_4_3_hi_choices D

/-- **Theorem 4.4 (`hi:solvable`).**
Given `D : SolvableGroupData` (`dim X > 0`, `trdeg_ℚ K ≥ 2`, algebraic `K`-group `G` with
solvable identity component), every fibre of the localization map
`H¹(K, G) → ∏_{v ∈ X^{(1)}} H¹(K_v, G)` is finite. -/
theorem theorem_4_4_hi_solvable (D : SolvableGroupData.{u})
    (y : ∀ v : D.Divisors, D.H1_Kv_G v) :
    { x : D.H1_K_G | ∀ v : D.Divisors, D.loc_G v x = y v }.Finite :=
  DiscreteSelmer.Proofs.proof_theorem_4_4_hi_solvable D y

/-- **Theorem 1.1 (`main`).**
Let `X : MainVarietyContext` be an abstract variety/group context modeling a smooth
geometrically integral variety of positive dimension over a finitely generated
characteristic-zero field `k` with function field `K = k(X)` (concrete realization of
varieties, groups, and `placeEmbed` remains external).
Then:
1. `(i) ↔ (ii)` and `(ii) ↔ (iii)`, where
   * `(i)` `X.CondI` (`2 ≤ X.trdeg_k + X.dimX`),
   * `(ii)` `X.CondII` (finite localization fibres for every `G : X.SolvableGroup`),
   * `(iii)` `X.CondIII` (finite `Sha_X(T)` for every `T : X.AbelianNormTorus`);
2. Whenever `(i)` fails, for every integer `m > 1` there exists `T : X.AbelianNormTorus`
   and an injective additive group homomorphism
   `DirectSum ℕ (fun _ => ZMod m) →+ Additive (Sha_X(T))`. -/
theorem theorem_1_1_main (X : MainVarietyContext.{u}) :
    (X.CondI ↔ X.CondII) ∧ (X.CondII ↔ X.CondIII) ∧
    (¬ X.CondI → ∀ m : ℕ, 1 < m →
      ∃ (T : X.AbelianNormTorus)
        (f : DirectSum ℕ (fun _ => ZMod m) →+
          Additive { x : X.solvH1 (X.torusAsSolvable T) //
            ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
              X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }),
        Function.Injective f) :=
  DiscreteSelmer.Proofs.proof_theorem_1_1_main X

end DiscreteSelmer.Paper
