/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Proofs.Section2Core
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 2 Curve Proofs (`Proposition 2.4`, 7-Dimensional Torus over `ℚ(t)`, Everywhere Good Reduction)

Proves:
* Surjectivity of the Kummer semidirect-product quotient `(Fin 4 × Γ → ZMod m) ⋊ Γ → (Fin 4 → ZMod m)`;
* Linear independence of `X - C (c i)` modulo `m`-th powers in `RatFunc Ω`;
* Existence of 4 elements with pairwise disjoint free `Gal(F/k)`-orbits, construction of
  the regular `(ℤ/m)⁴`-subextension `L₀ = fixedField (ker φ)` inside the Kummer radical
  extension, and **Proposition 2.4 (`norm:curve`)**;
* Unconditional degree-8 proof `[L : ℚ(t)] = 8` for `L = ℚ(t)(√t, √(t-9), √(t-25))`, local
  branch-factor degree bound `d ∣ 4` via `example_2_q_t_branch_square_classes` +
  `hensel_principal_unit_root`, and the **7-dimensional torus over `ℚ(t)`**;
* Mod-`m` radical independence from divisors representing `ℤ/m`-independent `m`-torsion
  divisor classes, everywhere unramifiedness `e_v = 1` via supplied `unram_of_dvd_ord`, and
  the **everywhere-good-reduction** example.
-/

/-! ## Unconditional Algebraic Cores of Proposition 2.4 -/

/-- Proof of **Proposition 2.4, algebraic core (a)**: the Kummer quotient map
`kummerQuotientMap m χ` is surjective already on the geometric normal subgroup
`Fin 4 × Γ → ZMod m`. -/
theorem proof_prop_2_4_kummer_quotient_surjective
    {Γ : Type u} [Group Γ] [Fintype Γ] (m : ℕ) (χ : Γ →* (ZMod m)ˣ) :
    Function.Surjective (fun f : Multiplicative (Fin 4 × Γ → ZMod m) =>
      kummerQuotientMap m χ (SemidirectProduct.inl f)) := by
  classical
  intro y
  refine ⟨Multiplicative.ofAdd fun p => if p.2 = 1 then Multiplicative.toAdd y p.1 else 0, ?_⟩
  apply Multiplicative.toAdd.injective
  funext i
  change (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) *
      (if σ = 1 then Multiplicative.toAdd y i else 0)) = Multiplicative.toAdd y i
  rw [Finset.sum_eq_single (1 : Γ)]
  · simp
  · intro σ _ hσ
    simp [hσ]
  · intro h1
    exact (h1 (Finset.mem_univ 1)).elim

/-- Auxiliary: `rootMultiplicity` of a power `p ^ m` equals `m * rootMultiplicity p` for `p ≠ 0`. -/
theorem rootMultiplicity_pow_eq {Ω : Type u} [Field Ω] (a : Ω) (p : Polynomial Ω)
    (hp : p ≠ 0) : ∀ m : ℕ, (p ^ m).rootMultiplicity a = m * p.rootMultiplicity a := by
  intro m
  induction m with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp),
      ih, Nat.succ_mul]

/-- Auxiliary: `rootMultiplicity` of a finite product of nonzero polynomials is the sum of
their root multiplicities. -/
theorem rootMultiplicity_finset_prod {Ω : Type u} [Field Ω] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial Ω) (a : Ω) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert j t hj ih =>
    have hf_j : f j ≠ 0 := hf j (Finset.mem_insert_self j t)
    have hf_t : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hprod_ne : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.2 hf_t
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hf_j hprod_ne), ih hf_t]

/-- Proof of **Proposition 2.4, algebraic core (b)**: for pairwise distinct `c : Fin r → Ω`,
if `∏ i, (X - C (c i))^{e i} = g^m` in `(RatFunc Ω)ˣ` with `m > 1`, then `m ∣ e i` for all `i`. -/
theorem proof_prop_2_4_linear_factors_indep
    {Ω : Type u} [Field Ω] {r m : ℕ} (_hm : 1 < m)
    (c : Fin r → Ω) (hc : Function.Injective c)
    (e : Fin r → ℕ) (g : (RatFunc Ω)ˣ)
    (hrel : (∏ i : Fin r, (ratFuncXSubCUnit (c i)) ^ (e i)) = g ^ m) :
    ∀ i : Fin r, m ∣ e i := by
  intro i₀
  -- Express g as P / Q in FractionRing (Polynomial Ω) = RatFunc Ω
  rcases IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial Ω)) (g : RatFunc Ω) with
    ⟨⟨P, Q⟩, hPQ⟩
  dsimp only at hPQ
  have hQ_ne : (Q : Polynomial Ω) ≠ 0 := nonZeroDivisors.ne_zero Q.2
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hg0 : (g : RatFunc Ω) = 0 := by
      rw [← hPQ, hP0, IsLocalization.mk'_zero]
    exact g.ne_zero hg0
  -- Clear denominators in RatFunc Ω: (∏ (X - C (c i))^(e i)) * Q^m = P^m in Polynomial Ω
  have hval := congrArg Units.val hrel
  have hrat_lhs : ((∏ i : Fin r, (ratFuncXSubCUnit (c i)) ^ (e i) : (RatFunc Ω)ˣ) : RatFunc Ω) =
      algebraMap (Polynomial Ω) (RatFunc Ω)
        (∏ i : Fin r, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) := by
    change (Units.coeHom (RatFunc Ω)) (∏ i : Fin r, (ratFuncXSubCUnit (c i)) ^ (e i)) = _
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow]
    rfl
  have hmul_Q : algebraMap (Polynomial Ω) (RatFunc Ω) (Q : Polynomial Ω) * (g : RatFunc Ω) =
      algebraMap (Polynomial Ω) (RatFunc Ω) P := by
    rw [← hPQ, mul_comm, IsLocalization.mk'_spec]
  have hpow_Q : algebraMap (Polynomial Ω) (RatFunc Ω) ((Q : Polynomial Ω) ^ m) * ((g : RatFunc Ω) ^ m) =
      algebraMap (Polynomial Ω) (RatFunc Ω) (P ^ m) := by
    rw [map_pow, ← mul_pow, hmul_Q, map_pow]
  have hpoly_eq : (∏ i : Fin r, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) * (Q : Polynomial Ω) ^ m =
      P ^ m := by
    apply RatFunc.algebraMap_injective Ω
    rw [map_mul, ← hrat_lhs, hval, Units.val_pow_eq_pow_val, mul_comm]
    exact hpow_Q
  -- Compare rootMultiplicity at c i₀ on both sides
  have hlin_ne : ∀ i : Fin r, (Polynomial.X - Polynomial.C (c i)) ^ (e i) ≠ 0 := fun i =>
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero (c i))
  have hprod_ne : (∏ i : Fin r, (Polynomial.X - Polynomial.C (c i)) ^ (e i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => hlin_ne i
  have hmult := congrArg (Polynomial.rootMultiplicity (c i₀)) hpoly_eq
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hprod_ne (pow_ne_zero m hQ_ne)),
    rootMultiplicity_pow_eq (c i₀) (Q : Polynomial Ω) hQ_ne m,
    rootMultiplicity_pow_eq (c i₀) P hP_ne m,
    rootMultiplicity_finset_prod Finset.univ _ (c i₀) (fun i _ => hlin_ne i)] at hmult
  have hsum_eq : (∑ i : Fin r, ((Polynomial.X - Polynomial.C (c i)) ^ (e i)).rootMultiplicity (c i₀)) =
      e i₀ := by
    rw [Finset.sum_eq_single i₀]
    · exact Polynomial.rootMultiplicity_X_sub_C_pow (c i₀) (e i₀)
    · intro i _ hi
      rw [rootMultiplicity_pow_eq (c i₀) _ (Polynomial.X_sub_C_ne_zero (c i)) (e i)]
      have hne : Polynomial.eval (c i₀) (Polynomial.X - Polynomial.C (c i)) ≠ 0 := by
        simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_ne_zero]
        exact fun h => hi (hc h.symm)
      rw [Polynomial.rootMultiplicity_eq_zero_iff.2 (fun hr => (hne hr).elim), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
  rw [hsum_eq] at hmult
  have hdvd : m ∣ m * P.rootMultiplicity (c i₀) := dvd_mul_right m _
  rw [← hmult] at hdvd
  exact (Nat.dvd_add_left (dvd_mul_right m _)).1 hdvd

/-! ## Product Norm & Ring-Equivalence Transport Helpers -/

/-- Paper Section 2 remark: a norm from a single local factor `Lw i₀` is a norm of the whole
product `L ⊗_K Kv ≅ ∏ i, Lw i`, by taking `1` in all other factors. -/
theorem mem_productNorm_of_mem_factorNorm {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (P : LocalPlaceData K L) (i₀ : P.Iw) {x : P.Kvˣ}
    (hx : x ∈ normSubgroup P.Kv (P.Lw i₀)) :
    x ∈ productNormSubgroup P := by
  classical
  rcases hx with ⟨y, hy⟩
  refine ⟨fun i => if h : i = i₀ then h ▸ y else 1, ?_⟩
  change (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (if h : i = i₀ then h ▸ y else 1)) = x
  rw [Finset.prod_eq_single i₀]
  · simp [hy]
  · intro i _ hi
    simp [hi]
  · intro hmem
    exact (hmem (Finset.mem_univ i₀)).elim

/-- Field norm commutes with a compatible pair of ring equivalences `(Kv₁ ≃+* Kv₂, Lw₁ ≃+* Lw₂)`. -/
theorem norm_ringEquiv_comm {Kv₁ Lw₁ Kv₂ Lw₂ : Type u}
    [Field Kv₁] [Field Lw₁] [Algebra Kv₁ Lw₁] [FiniteDimensional Kv₁ Lw₁]
    [Field Kv₂] [Field Lw₂] [Algebra Kv₂ Lw₂] [FiniteDimensional Kv₂ Lw₂]
    (eK : Kv₁ ≃+* Kv₂) (eL : Lw₁ ≃+* Lw₂)
    (hcompat : ∀ x : Kv₁, eL (algebraMap Kv₁ Lw₁ x) = algebraMap Kv₂ Lw₂ (eK x))
    (y : Lw₁) :
    eK (Algebra.norm Kv₁ y) = Algebra.norm Kv₂ (eL y) := by
  -- Construct the transported Kv₂-basis b₂(i) = eL(b₁(i)) directly via LinearEquiv/Basis.mk
  let b₁ : Module.Basis (Module.Free.ChooseBasisIndex Kv₁ Lw₁) Kv₁ Lw₁ :=
    Module.Free.chooseBasis Kv₁ Lw₁
  let _ : Fintype (Module.Free.ChooseBasisIndex Kv₁ Lw₁) :=
    Module.Free.ChooseBasisIndex.fintype Kv₁ Lw₁
  have hsmul_eL : ∀ (r : Kv₁) (x : Lw₁), eL (r • x) = (eK r) • eL x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcompat]
  have hlin : LinearIndependent Kv₂ (fun i => eL (b₁ i)) := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have hpre : ∑ j ∈ s, (eK.symm (g j)) • b₁ j = 0 := by
      apply eL.injective
      rw [map_zero, map_sum]
      have hterm : ∀ j ∈ s, eL ((eK.symm (g j)) • b₁ j) = g j • eL (b₁ j) := fun j _ => by
        rw [hsmul_eL, eK.apply_symm_apply]
      rw [Finset.sum_congr rfl hterm]
      exact hg
    have h0 := linearIndependent_iff'.1 b₁.linearIndependent s (fun j => eK.symm (g j)) hpre i hi
    exact eK.symm.injective (h0.trans (map_zero eK.symm).symm)
  have hspan : ⊤ ≤ Submodule.span Kv₂ (Set.range (fun i => eL (b₁ i))) := by
    intro w _
    have hmem : eL.symm w ∈ Submodule.span Kv₁ (Set.range b₁) := by
      rw [b₁.span_eq]; trivial
    have hrepr := b₁.sum_repr (eL.symm w)
    have hw : w = ∑ i, eK ((b₁.repr (eL.symm w)) i) • eL (b₁ i) := by
      calc w = eL (eL.symm w) := (eL.apply_symm_apply w).symm
        _ = eL (∑ i, (b₁.repr (eL.symm w)) i • b₁ i) := congrArg eL hrepr.symm
        _ = ∑ i, eL ((b₁.repr (eL.symm w)) i • b₁ i) := map_sum eL _ _
        _ = ∑ i, eK ((b₁.repr (eL.symm w)) i) • eL (b₁ i) :=
              Finset.sum_congr rfl fun i _ => hsmul_eL _ _
    rw [hw]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b₂ : Module.Basis (Module.Free.ChooseBasisIndex Kv₁ Lw₁) Kv₂ Lw₂ :=
    Module.Basis.mk hlin hspan
  have hb₂_apply : ∀ i, b₂ i = eL (b₁ i) := fun i => Module.Basis.mk_apply hlin hspan i
  have hrepr_eL : ∀ (z : Lw₁) (i : Module.Free.ChooseBasisIndex Kv₁ Lw₁),
      (b₂.repr (eL z)) i = eK ((b₁.repr z) i) := by
    intro z i
    have h1 : eL z = ∑ j, eK ((b₁.repr z) j) • b₂ j := by
      calc eL z = eL (∑ j, (b₁.repr z) j • b₁ j) := congrArg eL (b₁.sum_repr z).symm
        _ = ∑ j, eL ((b₁.repr z) j • b₁ j) := map_sum eL _ _
        _ = ∑ j, eK ((b₁.repr z) j) • b₂ j :=
              Finset.sum_congr rfl fun j _ => by rw [hsmul_eL, hb₂_apply]
    have h2 : ∑ j, (b₂.repr (eL z)) j • b₂ j = ∑ j, eK ((b₁.repr z) j) • b₂ j :=
      (b₂.sum_repr (eL z)).trans h1
    have hdiff : ∑ j ∈ Finset.univ, ((b₂.repr (eL z)) j - eK ((b₁.repr z) j)) • b₂ j = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, h2, sub_self]
    have hzero := linearIndependent_iff'.1 b₂.linearIndependent Finset.univ _ hdiff i (Finset.mem_univ i)
    exact sub_eq_zero.1 hzero
  rw [Algebra.norm_eq_matrix_det b₁, Algebra.norm_eq_matrix_det b₂]
  change eK.toRingHom (Algebra.leftMulMatrix b₁ y).det = (Algebra.leftMulMatrix b₂ (eL y)).det
  rw [RingHom.map_det eK.toRingHom]
  congr 1
  ext i j
  change eK (Algebra.leftMulMatrix b₁ y i j) = Algebra.leftMulMatrix b₂ (eL y) i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb₂_apply, ← map_mul eL]
  exact (hrepr_eL (y * b₁ j) i).symm

/-- Transport of `normSubgroup` membership along compatible ring equivalences. -/
theorem mem_normSubgroup_of_ringEquiv {Kv₁ Lw₁ Kv₂ Lw₂ : Type u}
    [Field Kv₁] [Field Lw₁] [Algebra Kv₁ Lw₁] [FiniteDimensional Kv₁ Lw₁]
    [Field Kv₂] [Field Lw₂] [Algebra Kv₂ Lw₂] [FiniteDimensional Kv₂ Lw₂]
    (eK : Kv₁ ≃+* Kv₂) (eL : Lw₁ ≃+* Lw₂)
    (hcompat : ∀ x : Kv₁, eL (algebraMap Kv₁ Lw₁ x) = algebraMap Kv₂ Lw₂ (eK x))
    {x : Kv₁ˣ} (hx : x ∈ normSubgroup Kv₁ Lw₁) :
    Units.map eK.toRingHom.toMonoidHom x ∈ normSubgroup Kv₂ Lw₂ := by
  rcases hx with ⟨y, hy⟩
  refine ⟨Units.map eL.toRingHom.toMonoidHom y, ?_⟩
  apply Units.ext
  change Algebra.norm Kv₂ (eL (y : Lw₁)) = eK (x : Kv₁)
  rw [← norm_ringEquiv_comm eK eL hcompat (y : Lw₁)]
  exact congrArg eK (congrArg Units.val hy)

/-! ## Unified Prime-Enumeration Direct-Sum Injection Engine into `Sha_C(T_{L/K})` -/

/-- Strictly increasing sequence of rational primes outside any finite excluded set `bad`. -/
noncomputable def goodPrimeSeq (bad : Finset ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (bad.sup id + 1))
  | n + 1 => Nat.find (Nat.exists_infinite_primes (goodPrimeSeq bad n + 1))

theorem goodPrimeSeq_spec (bad : Finset ℕ) :
    ∀ n : ℕ, (goodPrimeSeq bad n).Prime ∧ goodPrimeSeq bad n ∉ bad ∧
      goodPrimeSeq bad n < goodPrimeSeq bad (n + 1) := by
  have hgt : ∀ n : ℕ, bad.sup id < goodPrimeSeq bad n := by
    intro n
    induction n with
    | zero =>
      have h := (Nat.find_spec (Nat.exists_infinite_primes (bad.sup id + 1))).1
      change bad.sup id + 1 ≤ goodPrimeSeq bad 0 at h
      omega
    | succ k ih =>
      have h := (Nat.find_spec (Nat.exists_infinite_primes (goodPrimeSeq bad k + 1))).1
      change goodPrimeSeq bad k + 1 ≤ goodPrimeSeq bad (k + 1) at h
      omega
  intro n
  refine ⟨?_, ?_, ?_⟩
  · cases n with
    | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (bad.sup id + 1))).2
    | succ k => exact (Nat.find_spec (Nat.exists_infinite_primes (goodPrimeSeq bad k + 1))).2
  · intro hmem
    have hle : goodPrimeSeq bad n ≤ bad.sup id := Finset.le_sup (f := id) hmem
    have hlt := hgt n
    omega
  · have h := (Nat.find_spec (Nat.exists_infinite_primes (goodPrimeSeq bad n + 1))).1
    change goodPrimeSeq bad n + 1 ≤ goodPrimeSeq bad (n + 1) at h
    omega

theorem goodPrimeSeq_strictMono (bad : Finset ℕ) : StrictMono (goodPrimeSeq bad) :=
  strictMono_nat_of_lt_succ fun n => (goodPrimeSeq_spec bad n).2.2

/-- General Section 2 direct-sum injection engine:
if `[L : K] = m * k` (`m > 1`, `k > 0`), `p^k` is a local norm at every `v ∈ Places` for all
primes `p`, and `vert : VerticalSpreadingData K L`, then the classes `[p^k]` for the infinite
sequence of primes outside `vert.badPrimes` generate an embedded `⨁_{j : ℕ} ZMod m ↪+ Sha`. -/
theorem sha_directSum_of_local_and_vertical
    {K L : Type u} [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L]
    {V : Type u} (places : V → LocalPlaceData K L)
    {m k : ℕ} (hm : 1 < m) (hk : 0 < k) (hdeg : Module.finrank K L = m * k)
    (hloc : ∀ (p : ℕ) (hp : p.Prime) (v : V),
      (Units.map (algebraMap K (places v).Kv).toMonoidHom
        (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) ^ k ∈
        productNormSubgroup (places v))
    (vert : VerticalSpreadingData K L) :
    ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup places),
      Function.Injective φ := by
  have _ : NeZero m := ⟨by omega⟩
  let pSeq : ℕ → ℕ := goodPrimeSeq vert.badPrimes
  have hp_prime : ∀ j : ℕ, (pSeq j).Prime := fun j => (goodPrimeSeq_spec vert.badPrimes j).1
  have hp_not_bad : ∀ j : ℕ, pSeq j ∉ vert.badPrimes := fun j =>
    (goodPrimeSeq_spec vert.badPrimes j).2.1
  have hp_inj : Function.Injective pSeq := (goodPrimeSeq_strictMono vert.badPrimes).injective
  let pUnit : ℕ → Kˣ := fun j => Units.mk0 (pSeq j : K) (Nat.cast_ne_zero.2 (hp_prime j).ne_zero)
  -- Each [(p_j)^k] lies in shaSubgroup places and has order dividing m
  have hp_in_sha : ∀ j : ℕ, (QuotientGroup.mk ((pUnit j) ^ k) : NormQuotient K L) ∈
      shaSubgroup places := by
    intro j
    change torusLocalizationHom places (QuotientGroup.mk ((pUnit j) ^ k)) = 1
    ext v
    rw [torusLocalizationHom, MonoidHom.pi_apply]
    change QuotientGroup.mk (Units.map (algebraMap K (places v).Kv).toMonoidHom ((pUnit j) ^ k)) = 1
    rw [map_pow, QuotientGroup.eq_one_iff]
    exact hloc (pSeq j) (hp_prime j) v
  let shaGen : ℕ → Additive (shaSubgroup places) := fun j =>
    Additive.ofMul ⟨QuotientGroup.mk ((pUnit j) ^ k), hp_in_sha j⟩
  have hgen_ord : ∀ j : ℕ, m • shaGen j = 0 := by
    intro j
    change (⟨QuotientGroup.mk ((pUnit j) ^ k), hp_in_sha j⟩ : shaSubgroup places) ^ m = 1
    apply Subtype.ext
    change (QuotientGroup.mk ((pUnit j) ^ k) : NormQuotient K L) ^ m = 1
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, ← pow_mul, mul_comm k m, ← hdeg]
    refine ⟨Units.map (algebraMap K L).toMonoidHom (pUnit j), ?_⟩
    apply Units.ext
    change Algebra.norm K (algebraMap K L (pUnit j : K)) = (pUnit j : K) ^ Module.finrank K L
    exact Algebra.norm_algebraMap _
  -- Build the ZMod m →+ Additive (shaSubgroup places) map on each summand
  let compHom : ∀ j : ℕ, ZMod m →+ Additive (shaSubgroup places) := fun j =>
    { toFun := fun c => c.val • shaGen j
      map_zero' := by simp
      map_add' := fun a b => by
        rw [← add_nsmul]
        have hval : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
        rw [hval]
        have hdiv := Nat.div_add_mod (a.val + b.val) m
        conv_rhs =>
          rw [← hdiv, add_nsmul, mul_comm m _, mul_nsmul', hgen_ord j, smul_zero, zero_add] }
  let φ : DirectSum ℕ (fun _ => ZMod m) →+ Additive (shaSubgroup places) :=
    { toFun := fun f => ∑ j ∈ f.support, compHom j (f j)
      map_zero' := by simp
      map_add' := fun f g => by
        classical
        have hsub : (f + g).support ⊆ f.support ∪ g.support := DFinsupp.support_add
        have h1 : (∑ j ∈ (f + g).support, compHom j ((f + g) j)) =
            ∑ j ∈ f.support ∪ g.support, compHom j ((f + g) j) :=
          Finset.sum_subset hsub fun j _ hj => by
            have h0 : (f + g) j = 0 := DFinsupp.notMem_support_iff.1 hj
            rw [h0, map_zero]
        have h2 : (∑ j ∈ f.support, compHom j (f j)) =
            ∑ j ∈ f.support ∪ g.support, compHom j (f j) :=
          Finset.sum_subset Finset.subset_union_left fun j _ hj => by
            rw [DFinsupp.notMem_support_iff.1 hj, map_zero]
        have h3 : (∑ j ∈ g.support, compHom j (g j)) =
            ∑ j ∈ f.support ∪ g.support, compHom j (g j) :=
          Finset.sum_subset Finset.subset_union_right fun j _ hj => by
            rw [DFinsupp.notMem_support_iff.1 hj, map_zero]
        rw [h1, h2, h3, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => map_add (compHom j) (f j) (g j) }
  refine ⟨φ, ?_⟩
  -- Injectivity via vertical valuation ν_{p_j} from Lemma 2.3
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- Compute the underlying element of Kˣ represented by φ f
  have hrep : (∏ j ∈ f.support, (pUnit j) ^ (k * (f j).val)) ∈ normSubgroup K L := by
    have hmk : (QuotientGroup.mk (∏ j ∈ f.support, (pUnit j) ^ (k * (f j).val)) :
        NormQuotient K L) = (Additive.toMul (φ f)).1 := by
      have hsum : φ f = ∑ j ∈ f.support, (f j).val • shaGen j := rfl
      rw [hsum]
      -- Induction on finite set S to equate product in Kˣ with sum in Additive (shaSubgroup places)
      have hprod_sum : ∀ (S : Finset ℕ),
          (QuotientGroup.mk (∏ j ∈ S, (pUnit j) ^ (k * (f j).val)) : NormQuotient K L) =
            (Additive.toMul (∑ j ∈ S, (f j).val • shaGen j)).1 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j t hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, QuotientGroup.mk_mul, ih]
          change _ * _ = ((Additive.toMul ((f j).val • shaGen j)).1) * _
          congr 1
          change QuotientGroup.mk ((pUnit j) ^ (k * (f j).val)) =
            (QuotientGroup.mk ((pUnit j) ^ k) : NormQuotient K L) ^ (f j).val
          rw [← QuotientGroup.mk_pow, ← pow_mul]
      exact hprod_sum f.support
    rw [← QuotientGroup.eq_one_iff, hmk, hf]
    rfl
  -- Apply Lemma 2.3 at each j₀ ∈ ℕ to deduce m ∣ (f j₀).val, hence f j₀ = 0
  ext j₀
  rcases proof_lemma_2_3_norm_vertical vert (pSeq j₀) (hp_prime j₀) (hp_not_bad j₀) with
    ⟨ν, _, _, hν_rat, hν_norm⟩
  have hν_p : ∀ j : ℕ, ν (Additive.ofMul (pUnit j)) = if j = j₀ then 1 else 0 := by
    intro j
    have hq_unit : Units.map (Rat.castHom K).toMonoidHom
        (Units.mk0 (pSeq j : ℚ) (Nat.cast_ne_zero.2 (hp_prime j).ne_zero)) = pUnit j := by
      apply Units.ext
      simp [pUnit]
    rw [← hq_unit, hν_rat]
    change padicValRat (pSeq j₀) (pSeq j : ℚ) = if j = j₀ then 1 else 0
    have _ : Fact (pSeq j₀).Prime := ⟨hp_prime j₀⟩
    rw [padicValRat.of_nat]
    split_ifs with hj
    · subst hj
      rw [padicValNat.self (hp_prime j).one_lt]
      rfl
    · have hne : pSeq j ≠ pSeq j₀ := fun h => hj (hp_inj h)
      have hndvd : ¬ pSeq j₀ ∣ pSeq j := fun hdvd =>
        hne ((Nat.prime_dvd_prime_iff_eq (hp_prime j₀) (hp_prime j)).1 hdvd).symm
      rw [padicValNat.eq_zero_of_not_dvd hndvd]
      rfl
  have hν_prod : ν (Additive.ofMul (∏ j ∈ f.support, (pUnit j) ^ (k * (f j).val))) =
      (k * (f j₀).val : ℤ) := by
    have hadd : ∀ S : Finset ℕ,
        ν (Additive.ofMul (∏ j ∈ S, (pUnit j) ^ (k * (f j).val))) =
          ∑ j ∈ S, (k * (f j).val : ℤ) * ν (Additive.ofMul (pUnit j)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj]
        change ν (Additive.ofMul ((pUnit j) ^ (k * (f j).val)) +
          Additive.ofMul (∏ i ∈ t, (pUnit i) ^ (k * (f i).val))) = _
        rw [map_add, ih]
        congr 1
        change ν ((k * (f j).val) • Additive.ofMul (pUnit j)) = _
        rw [map_nsmul, nsmul_eq_mul]
        push_cast
        rfl
    rw [hadd]
    by_cases hmem : j₀ ∈ f.support
    · rw [Finset.sum_eq_single j₀]
      · rw [hν_p j₀, ite_eq_left rfl, mul_one]
      · intro j _ hj
        rw [hν_p j, ite_eq_right hj, mul_zero]
      · intro hn; exact (hn hmem).elim
    · have hf0 : f j₀ = 0 := by
        by_contra hne
        exact hmem (DFinsupp.mem_support_iff.2 hne)
      rw [hf0, ZMod.val_zero, Nat.cast_zero, mul_zero]
      exact Finset.sum_eq_zero fun j hj => by
        have hne : j ≠ j₀ := fun h => hmem (h ▸ hj)
        rw [hν_p j, ite_eq_right hne, mul_zero]
  have hdvd_int : (Module.finrank K L : ℤ) ∣ (k * (f j₀).val : ℤ) := by
    rw [← hν_prod]
    exact hν_norm _ hrep
  rw [hdeg] at hdvd_int
  have hdvd_nat : m * k ∣ k * (f j₀).val := by exact_mod_cast hdvd_int
  rw [mul_comm m k] at hdvd_nat
  have hm_dvd : m ∣ (f j₀).val := (Nat.mul_dvd_mul_iff_left hk).1 hdvd_nat
  have hlt : (f j₀).val < m := ZMod.val_lt (f j₀)
  have hval0 : (f j₀).val = 0 := Nat.eq_zero_of_dvd_of_lt hm_dvd hlt
  exact (ZMod.val_eq_zero (f j₀)).1 hval0

/-! ## Four Pairwise Disjoint Free `Gal(F/k)`-Orbits & Proof of Proposition 2.4 -/

/-- Auxiliary: in a `CharZero` field `F`, any `Finset F` misses some natural number `(n : F)`. -/
theorem exists_natCast_notMem_finset {F : Type u} [Field F] [CharZero F] (S : Finset F) :
    ∃ n : ℕ, (n : F) ∉ S := by
  classical
  let T : Finset F := (Finset.range (S.card + 1)).image (Nat.cast : ℕ → F)
  have hcard : T.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hlt : S.card < T.card := by omega
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨x, hxT, hxS⟩
  rcases Finset.mem_image.1 hxT with ⟨n, _, rfl⟩
  exact ⟨n, hxS⟩

/-- For any finite Galois extension `F / k` in characteristic zero, there exist four elements
`a : Fin 4 → F` whose `Gal(F/k)`-orbits are free and pairwise disjoint. -/
theorem exists_four_disjoint_free_orbits {k F : Type u} [Field k] [CharZero k] [Field F]
    [Algebra k F] [FiniteDimensional k F] [IsGalois k F] :
    ∃ a : Fin 4 → F, Function.Injective (fun p : Fin 4 × (F ≃ₐ[k] F) => p.2 (a p.1)) := by
  classical
  have _ : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  rcases Field.exists_primitive_element k F with ⟨θ, hθ⟩
  have hfree : ∀ σ : F ≃ₐ[k] F, σ θ = θ → σ = 1 := by
    intro σ hσ
    let E : IntermediateField k F :=
      { carrier := { x : F | σ x = x }
        mul_mem' := fun hx hy => by change σ (_ * _) = _; rw [map_mul, hx, hy]
        one_mem' := map_one σ
        add_mem' := fun hx hy => by change σ (_ + _) = _; rw [map_add, hx, hy]
        zero_mem' := map_zero σ
        inv_mem' := fun {x} hx => by change σ x⁻¹ = x⁻¹; rw [map_inv₀, hx]
        algebraMap_mem' := fun c => AlgEquiv.commutes σ c }
    have hle : IntermediateField.adjoin k ({θ} : Set F) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact hσ)
    rw [hθ] at hle
    ext x
    exact hle (IntermediateField.mem_top (x := x))
  let diffSet : Finset F :=
    Finset.univ.biUnion fun σ : F ≃ₐ[k] F =>
      Finset.univ.image fun τ : F ≃ₐ[k] F => τ θ - σ θ
  let c0 : ℕ := 0
  rcases exists_natCast_notMem_finset diffSet with ⟨c1, hc1⟩
  let bad2 : Finset F :=
    diffSet ∪ diffSet.image (fun x => x + (c1 : F))
  rcases exists_natCast_notMem_finset bad2 with ⟨c2, hc2⟩
  let bad3 : Finset F :=
    bad2 ∪ diffSet.image (fun x => x + (c2 : F))
  rcases exists_natCast_notMem_finset bad3 with ⟨c3, hc3⟩
  let c : Fin 4 → ℕ := ![c0, c1, c2, c3]
  refine ⟨fun i => θ + (c i : F), ?_⟩
  intro ⟨i, σ⟩ ⟨j, τ⟩ heq
  have heq' : σ θ + (c i : F) = τ θ + (c j : F) := by
    simpa [map_add, map_natCast] using heq
  have hdiff_mem : ∀ (u v : F ≃ₐ[k] F), u θ - v θ ∈ diffSet := fun u v =>
    Finset.mem_biUnion.2 ⟨v, Finset.mem_univ v, Finset.mem_image.2 ⟨u, Finset.mem_univ u, rfl⟩⟩
  have hij : i = j := by
    by_contra hne
    have hcontra : ∀ (a b : Fin 4), a < b →
        ∀ (u v : F ≃ₐ[k] F), u θ + (c a : F) = v θ + (c b : F) → False := by
      intro a b hab u v h
      have hcb : (c b : F) = (u θ - v θ) + (c a : F) := by
        calc (c b : F) = (v θ + (c b : F)) - v θ := by ring
          _ = (u θ + (c a : F)) - v θ := by rw [← h]
          _ = (u θ - v θ) + (c a : F) := by ring
      fin_cases b <;> fin_cases a <;> simp at hab
      · -- a = 0, b = 1
        have h1 : (c1 : F) = u θ - v θ := by simpa [c, c0] using hcb
        exact hc1 (h1 ▸ hdiff_mem u v)
      · -- a = 0, b = 2
        have h2 : (c2 : F) = u θ - v θ := by simpa [c, c0] using hcb
        exact hc2 (Finset.mem_union_left _ (h2 ▸ hdiff_mem u v))
      · -- a = 1, b = 2
        have h2 : (c2 : F) = (u θ - v θ) + (c1 : F) := by simpa [c] using hcb
        exact hc2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u θ - v θ, hdiff_mem u v, h2.symm⟩))
      · -- a = 0, b = 3
        have h3 : (c3 : F) = u θ - v θ := by simpa [c, c0] using hcb
        exact hc3 (Finset.mem_union_left _ (Finset.mem_union_left _ (h3 ▸ hdiff_mem u v)))
      · -- a = 1, b = 3
        have h3 : (c3 : F) = (u θ - v θ) + (c1 : F) := by simpa [c] using hcb
        exact hc3 (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨u θ - v θ, hdiff_mem u v, h3.symm⟩)))
      · -- a = 2, b = 3
        have h3 : (c3 : F) = (u θ - v θ) + (c2 : F) := by simpa [c] using hcb
        exact hc3 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨u θ - v θ, hdiff_mem u v, h3.symm⟩))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hcontra i j hlt σ τ heq'
    · exact hcontra j i hgt τ σ heq'.symm
  subst hij
  have hστ : σ θ = τ θ := add_right_cancel heq'
  have h1 : (τ⁻¹ * σ) θ = θ := by
    change τ.symm (σ θ) = θ
    rw [hστ]
    exact τ.symm_apply_apply θ
  have hinv1 : τ⁻¹ * σ = 1 := hfree (τ⁻¹ * σ) h1
  have hσeq : σ = τ := by
    calc σ = τ * (τ⁻¹ * σ) := by rw [mul_inv_cancel_left]
      _ = τ * 1 := by rw [hinv1]
      _ = τ := mul_one τ
  subst hσeq
  rfl

/-- Helper: apply `proof_lemma_2_2_norm_local` via an `AbelianPlaceFactor` bundle. -/
theorem local_norm_pow_from_bundle {K L : Type u} [Field K] [Field L] [CharZero K]
    [Algebra K L] [FiniteDimensional K L] {m : ℕ} {P : LocalPlaceData K L}
    (B : AbelianPlaceFactor K L m P) (p : ℕ) (hp : p.Prime) :
    (Units.map (algebraMap K P.Kv).toMonoidHom
        (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) ^ (m ^ 2 * B.factorPlace.e_v) ∈
      productNormSubgroup P ∧
    (Units.map (algebraMap K P.Kv).toMonoidHom
        (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) ^ (m ^ 3) ∈
      productNormSubgroup P := by
  have hloc := proof_lemma_2_2_norm_local B.factorPlace (B.primeUnitInRv p hp)
  have htrans : ∀ k : ℕ,
      (Units.map (algebraMap B.factorPlace.Rv B.factorPlace.Kv).toMonoidHom
          (B.primeUnitInRv p hp)) ^ k ∈ normSubgroup B.factorPlace.Kv B.factorPlace.Lw →
      (Units.map (algebraMap K P.Kv).toMonoidHom
          (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) ^ k ∈ productNormSubgroup P := by
    intro k hk
    have ht := mem_normSubgroup_of_ringEquiv B.factorIsoKv B.factorIsoLw B.factorIso_compat hk
    have heq : Units.map B.factorIsoKv.toRingHom.toMonoidHom
        ((Units.map (algebraMap B.factorPlace.Rv B.factorPlace.Kv).toMonoidHom
          (B.primeUnitInRv p hp)) ^ k) =
        (Units.map (algebraMap K P.Kv).toMonoidHom
          (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) ^ k := by
      apply Units.ext
      change B.factorIsoKv
          ((algebraMap B.factorPlace.Rv B.factorPlace.Kv (B.primeUnitInRv p hp : _)) ^ k) =
        (algebraMap K P.Kv (p : K)) ^ k
      rw [map_pow, B.primeUnitInRv_compat p hp]
    rw [heq] at ht
    exact mem_productNorm_of_mem_factorNorm P B.factorIndex ht
  exact ⟨htrans _ hloc.1, htrans _ hloc.2⟩

/-- Pullback direct-sum helper for any regular `(ℤ/m)⁴`-Galois extension `L₀ / k(t)`:
keeps `L₀` abstract so typeclass synthesis on `C.pullbackCover L₀ hGal₀ hReg₀` never unfolds
the fixed-field construction. -/
theorem prop_2_4_of_pullback {m : ℕ} (C : NumberFieldCurveData.{u} m)
    (L₀ : Type u) [Field L₀] [Algebra (RatFunc C.k) L₀]
    [FiniteDimensional (RatFunc C.k) L₀] [IsGalois (RatFunc C.k) L₀]
    (hGal₀ : Nonempty ((L₀ ≃ₐ[RatFunc C.k] L₀) ≃* Multiplicative (Fin 4 → ZMod m)))
    (hReg₀ : IsRegularOverBase C.k L₀) :
    let pb := C.pullbackCover L₀ hGal₀ hReg₀
    Nonempty ((pb.L ≃ₐ[C.K] pb.L) ≃* Multiplicative (Fin 4 → ZMod m)) ∧
    ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup pb.placeData),
      Function.Injective φ := by
  have _ : NeZero m := ⟨by have := C.hm; omega⟩
  have hm_pos : 0 < m := by have := C.hm; omega
  let pb := C.pullbackCover L₀ hGal₀ hReg₀
  rcases hGal₀ with ⟨galL₀⟩
  rcases pb.galEquiv with ⟨eGal⟩
  rcases pb.placeFactors with ⟨placeFactors⟩
  rcases pb.verticalData with ⟨vertData⟩
  let galL : (pb.L ≃ₐ[C.K] pb.L) ≃* Multiplicative (Fin 4 → ZMod m) := eGal.trans galL₀
  have hdeg : Module.finrank C.K pb.L = m * m ^ 3 := by
    have hcard : Nat.card (pb.L ≃ₐ[C.K] pb.L) = Module.finrank C.K pb.L :=
      IsGalois.card_aut_eq_finrank C.K pb.L
    rw [← hcard, Nat.card_congr galL.toEquiv]
    change Nat.card (Fin 4 → ZMod m) = m * m ^ 3
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    ring
  refine ⟨⟨galL⟩, ?_⟩
  refine sha_directSum_of_local_and_vertical pb.placeData C.hm (pow_pos hm_pos 3) hdeg ?_ vertData
  intro p hp v
  exact (local_norm_pow_from_bundle (placeFactors v) p hp).2

/-- Constructive pullback core for **Proposition 2.4 (`norm:curve`)**: builds `L₀ / k(t)`
with `Gal(L₀ / k(t)) ≃* (ℤ/m)⁴`, proves `IsRegularOverBase C.k L₀` from `kummerOverLine`
and `kummerQuotientMap`, applies `C.pullbackCover L₀ hGal₀ hReg₀`, and produces an
injective additive homomorphism `⨁ _ : ℕ, ZMod m →+ Additive (shaSubgroup pb.placeData)` on
the exact pullback cover returned by `C.pullbackCover L₀ hGal₀ hReg₀`. -/
theorem proof_prop_2_4_norm_curve_pullback
    {m : ℕ} (C : NumberFieldCurveData.{u} m) :
    ∃ (L₀ : Type u) (_ : Field L₀) (_ : Algebra (RatFunc C.k) L₀)
      (_ : FiniteDimensional (RatFunc C.k) L₀) (_ : IsGalois (RatFunc C.k) L₀)
      (hGal₀ : Nonempty ((L₀ ≃ₐ[RatFunc C.k] L₀) ≃* Multiplicative (Fin 4 → ZMod m)))
      (hReg₀ : IsRegularOverBase C.k L₀),
      let pb := C.pullbackCover L₀ hGal₀ hReg₀
      Nonempty ((pb.L ≃ₐ[C.K] pb.L) ≃* Multiplicative (Fin 4 → ZMod m)) ∧
      ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup pb.placeData),
        Function.Injective φ := by
  classical
  -- Step 1: Choose 4 elements a : Fin 4 → F with pairwise disjoint free Gal(F/k)-orbits
  rcases exists_four_disjoint_free_orbits (k := C.k) (F := C.F) with ⟨a, ha_inj⟩
  -- Step 2: Prove mod-m independence of t - σ(a_i) in (RatFunc F)ˣ via prop_2_4_linear_factors_indep
  have ha_indep : ∀ (e : Fin 4 × (C.F ≃ₐ[C.k] C.F) → ℕ) (g : (RatFunc C.F)ˣ),
      (∏ p : Fin 4 × (C.F ≃ₐ[C.k] C.F), (ratFuncXSubCUnit (p.2 (a p.1))) ^ (e p)) = g ^ m →
      ∀ p, m ∣ e p := by
    intro e g hrel p₀
    let idx := Fintype.equivFin (Fin 4 × (C.F ≃ₐ[C.k] C.F))
    let cFin : Fin (Fintype.card (Fin 4 × (C.F ≃ₐ[C.k] C.F))) → C.F :=
      fun j => (idx.symm j).2 (a (idx.symm j).1)
    have hcFin_inj : Function.Injective cFin := ha_inj.comp idx.symm.injective
    have hrelFin : (∏ j, (ratFuncXSubCUnit (cFin j)) ^ (e (idx.symm j))) = g ^ m := by
      have hprod := Fintype.prod_equiv idx
        (fun p => (ratFuncXSubCUnit (p.2 (a p.1))) ^ (e p))
        (fun j => (ratFuncXSubCUnit (cFin j)) ^ (e (idx.symm j)))
        (fun p => by simp [cFin])
      exact hprod.symm.trans hrel
    have hdvd := proof_prop_2_4_linear_factors_indep C.hm cFin hcFin_inj
      (fun j => e (idx.symm j)) g hrelFin (idx p₀)
    simpa using hdvd
  -- Step 3: Obtain Kummer radical extension M / k(t) and construct L₀ = fixedField (ker φ)
  rcases C.kummerOverLine a ha_inj ha_indep with
    ⟨M, _, _, _, _, _, _rad, _, _, hConstCompat, hRegF, ⟨eM, hActionConst⟩⟩
  let φ_gal : (M ≃ₐ[RatFunc C.k] M) →* Multiplicative (Fin 4 → ZMod m) :=
    (kummerQuotientMap m C.χ).comp eM.toMonoidHom
  have hφ_surj : Function.Surjective φ_gal := by
    intro y
    rcases proof_prop_2_4_kummer_quotient_surjective m C.χ y with ⟨f, hf⟩
    refine ⟨eM.symm (SemidirectProduct.inl f), ?_⟩
    change kummerQuotientMap m C.χ (eM (eM.symm (SemidirectProduct.inl f))) = y
    rw [MulEquiv.apply_symm_apply]
    exact hf
  let L₀ : IntermediateField (RatFunc C.k) M := IntermediateField.fixedField φ_gal.ker
  have galL₀ : (L₀ ≃ₐ[RatFunc C.k] L₀) ≃* Multiplicative (Fin 4 → ZMod m) :=
    (IsGalois.normalAutEquivQuotient φ_gal.ker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective φ_gal hφ_surj)
  -- Step 4: Prove L₀ is regular over k (k is relatively algebraically closed in L₀)
  have hReg₀ : IsRegularOverBase C.k L₀ := by
    intro x P hP hx
    have hxM : (P.map (algebraMap C.k C.F)).eval₂
        ((algebraMap (RatFunc C.F) M).comp
          ((algebraMap (Polynomial C.F) (RatFunc C.F)).comp Polynomial.C)) x.1 = 0 := by
      rw [Polynomial.eval₂_map]
      have hhom : ((algebraMap (RatFunc C.F) M).comp
            ((algebraMap (Polynomial C.F) (RatFunc C.F)).comp Polynomial.C)).comp
            (algebraMap C.k C.F) =
          (L₀.val.toRingHom).comp ((algebraMap (RatFunc C.k) L₀).comp
            ((algebraMap (Polynomial C.k) (RatFunc C.k)).comp Polynomial.C)) := by
        ext c
        exact hConstCompat c
      rw [hhom]
      change P.eval₂ (L₀.val.toRingHom.comp ((algebraMap (RatFunc C.k) L₀).comp
        ((algebraMap (Polynomial C.k) (RatFunc C.k)).comp Polynomial.C))) (L₀.val.toRingHom x) = 0
      rw [← Polynomial.hom_eval₂, hx, map_zero]
    have hP_map : P.map (algebraMap C.k C.F) ≠ 0 := fun h0 =>
      hP ((Polynomial.map_eq_zero_iff (algebraMap C.k C.F).injective).1 h0)
    rcases hRegF x.1 (P.map (algebraMap C.k C.F)) hP_map hxM with ⟨c, hc⟩
    have hc_fixed : ∀ τ : C.F ≃ₐ[C.k] C.F, τ c = c := by
      intro τ
      let g : M ≃ₐ[RatFunc C.k] M := eM.symm (SemidirectProduct.inr τ)
      have hg_ker : g ∈ φ_gal.ker := by
        change kummerQuotientMap m C.χ (eM (eM.symm (SemidirectProduct.inr τ))) = 1
        rw [MulEquiv.apply_symm_apply]
        apply Multiplicative.toAdd.injective
        funext i
        change (∑ σ : C.F ≃ₐ[C.k] C.F,
          (((C.χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (0 : ZMod m)) = 0
        exact Finset.sum_eq_zero fun _ _ => mul_zero _
      have hgx : g x.1 = x.1 := x.2 ⟨g, hg_ker⟩
      have hact := hActionConst g c
      have hright : (eM g).right = τ := by
        change (eM (eM.symm (SemidirectProduct.inr τ))).right = τ
        rw [MulEquiv.apply_symm_apply]
        rfl
      rw [hright, hc, hgx, ← hc] at hact
      have h1 := (algebraMap (RatFunc C.F) M).injective hact
      have h2 := RatFunc.algebraMap_injective C.F h1
      exact Polynomial.C_injective h2.symm
    have hc_mem_bot : c ∈ (⊥ : IntermediateField C.k C.F) := by
      have hfix_top : IntermediateField.fixedField (⊤ : Subgroup (C.F ≃ₐ[C.k] C.F)) = ⊥ := by
        rw [← IntermediateField.fixingSubgroup_bot (F := C.k) (E := C.F)]
        exact IsGalois.fixedField_fixingSubgroup ⊥
      rw [← hfix_top]
      exact fun ⟨τ, _⟩ => hc_fixed τ
    rcases IntermediateField.mem_bot.1 hc_mem_bot with ⟨c₀, hc₀⟩
    refine ⟨c₀, ?_⟩
    apply Subtype.ext
    change algebraMap (RatFunc C.k) M
      (algebraMap (Polynomial C.k) (RatFunc C.k) (Polynomial.C c₀)) = x.1
    rw [← hConstCompat c₀, hc₀, hc]
  exact ⟨L₀, inferInstance, inferInstance, inferInstance, inferInstance, ⟨galL₀⟩, hReg₀,
    prop_2_4_of_pullback C L₀ ⟨galL₀⟩ hReg₀⟩

/-- Proof of **Proposition 2.4 (`norm:curve`)**. -/
theorem proof_prop_2_4_norm_curve
    {m : ℕ} (C : NumberFieldCurveData.{u} m) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra C.K L) (_ : FiniteDimensional C.K L)
      (_ : IsGalois C.K L) (places : C.Places → LocalPlaceData C.K L),
      Nonempty ((L ≃ₐ[C.K] L) ≃* Multiplicative (Fin 4 → ZMod m)) ∧
      ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup places),
        Function.Injective φ := by
  rcases proof_prop_2_4_norm_curve_pullback C with ⟨L₀, _, _, _, _, hGal₀, hReg₀, hres⟩
  let pb := C.pullbackCover L₀ hGal₀ hReg₀
  exact ⟨pb.L, inferInstance, inferInstance, inferInstance, inferInstance, pb.placeData, hres⟩

/-! ## Concrete 7-Dimensional Torus over `ℚ(t)` (`L = ℚ(t)(√t, √(t-9), √(t-25))`) -/

/-- Proof of **Section 2 Concrete Example 1(a): Branch-point square-class verification**. -/
theorem proof_example_2_q_t_branch_square_classes
    {Ω : Type u} [Field Ω] [CharZero Ω]
    (e : Fin 3 → ℕ) (g : (RatFunc Ω)ˣ)
    (hrel : (ratFuncXSubCUnit (0 : Ω)) ^ (e 0) *
            (ratFuncXSubCUnit (9 : Ω)) ^ (e 1) *
            (ratFuncXSubCUnit (25 : Ω)) ^ (e 2) = g ^ 2) :
    (∀ i : Fin 3, 2 ∣ e i) ∧
    ((-25 : ℚ) / (-9 : ℚ) = (5 / 3 : ℚ) ^ 2) ∧
    ((9 : ℚ) = 3 ^ 2) ∧
    ((25 : ℚ) = 5 ^ 2) ∧
    ((25 - 9 : ℚ) = 4 ^ 2) := by
  let c : Fin 3 → Ω := ![0, 9, 25]
  have hc : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢
  have hprod : (∏ i : Fin 3, (ratFuncXSubCUnit (c i)) ^ (e i)) = g ^ 2 := by
    rw [Fin.prod_univ_three]
    exact hrel
  exact ⟨proof_prop_2_4_linear_factors_indep (by decide : 1 < 2) c hc e g hprod,
    by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Unconditional quadratic-extension helper: adjoining `r` with `r² ∈ K` to a field `K`
gives an intermediate field `K⟮r⟯` spanned by `{1, r}`, with `[K⟮r⟯ : K] = 2` if `r ∉ K`
and `[K⟮r⟯ : K] = 1` if `r ∈ K` (hence always dividing `2`). -/
theorem adjoin_sqroot_span_and_finrank {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (a : K) (r : L) (hr : r ^ 2 = algebraMap K L a) :
    (∀ x : IntermediateField.adjoin K ({r} : Set L),
      ∃ u v : K, (x : L) = algebraMap K L u + algebraMap K L v * r) ∧
    Module.finrank K (IntermediateField.adjoin K ({r} : Set L)) ∣ 2 ∧
    ((∀ u : K, algebraMap K L u ≠ r) →
      Module.finrank K (IntermediateField.adjoin K ({r} : Set L)) = 2) := by
  let E : IntermediateField K L := IntermediateField.adjoin K ({r} : Set L)
  have hspan_set : ∀ x : L, x ∈ E → ∃ u v : K, x = algebraMap K L u + algebraMap K L v * r := by
    let S : IntermediateField K L :=
      { carrier := { x : L | ∃ u v : K, x = algebraMap K L u + algebraMap K L v * r }
        mul_mem' := fun {x y} ⟨u₁, v₁, hx⟩ ⟨u₂, v₂, hy⟩ =>
          ⟨u₁ * u₂ + v₁ * v₂ * a, u₁ * v₂ + v₁ * u₂, by
            rw [hx, hy, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul]
            have hsq : r * r = algebraMap K L a := by rw [← sq, hr]
            calc (algebraMap K L u₁ + algebraMap K L v₁ * r) *
                  (algebraMap K L u₂ + algebraMap K L v₂ * r)
                = algebraMap K L u₁ * algebraMap K L u₂ +
                  algebraMap K L v₁ * algebraMap K L v₂ * (r * r) +
                  (algebraMap K L u₁ * algebraMap K L v₂ +
                    algebraMap K L v₁ * algebraMap K L u₂) * r := by ring
              _ = _ := by rw [hsq]⟩
        one_mem' := ⟨1, 0, by simp⟩
        add_mem' := fun {x y} ⟨u₁, v₁, hx⟩ ⟨u₂, v₂, hy⟩ =>
          ⟨u₁ + u₂, v₁ + v₂, by rw [hx, hy, map_add, map_add]; ring⟩
        zero_mem' := ⟨0, 0, by simp⟩
        inv_mem' := fun {x} ⟨u, v, hx⟩ => by
          by_cases hx0 : x = 0
          · exact ⟨0, 0, by rw [hx0, inv_zero]; simp⟩
          · by_cases hden : u ^ 2 - v ^ 2 * a = 0
            · -- u^2 = v^2 * a => (u + v r)(u - v r) = 0; since x = u + v r ≠ 0, u - v r = 0
              -- so v r = u, hence x = 2 u ∈ K.
              have hprod0 : x * (algebraMap K L u - algebraMap K L v * r) = 0 := by
                rw [hx]
                have h1 : (algebraMap K L u + algebraMap K L v * r) *
                    (algebraMap K L u - algebraMap K L v * r) =
                    algebraMap K L (u ^ 2 - v ^ 2 * a) := by
                  rw [map_sub, map_mul, map_pow, map_pow, ← hr]
                  ring
                rw [h1, hden, map_zero]
              have hsub0 : algebraMap K L u - algebraMap K L v * r = 0 :=
                (mul_eq_zero.1 hprod0).resolve_left hx0
              have hvr : algebraMap K L v * r = algebraMap K L u := (sub_eq_zero.1 hsub0).symm
              have hx_eq : x = algebraMap K L (u + u) := by
                rw [hx, hvr, map_add]
              exact ⟨(u + u)⁻¹, 0, by rw [hx_eq, map_inv₀]; simp⟩
            · refine ⟨u * (u ^ 2 - v ^ 2 * a)⁻¹, (-v) * (u ^ 2 - v ^ 2 * a)⁻¹, ?_⟩
              have hdenL : algebraMap K L (u ^ 2 - v ^ 2 * a) ≠ 0 :=
                (map_ne_zero (algebraMap K L)).2 hden
              apply mul_left_cancel₀ hx0
              rw [mul_inv_cancel₀ hx0, hx]
              rw [map_mul, map_mul, map_neg, map_inv₀]
              have hprod : (algebraMap K L u + algebraMap K L v * r) *
                  (algebraMap K L u - algebraMap K L v * r) =
                  algebraMap K L (u ^ 2 - v ^ 2 * a) := by
                rw [map_sub, map_mul, map_pow, map_pow, ← hr]
                ring
              calc (1 : L) = algebraMap K L (u ^ 2 - v ^ 2 * a) *
                    (algebraMap K L (u ^ 2 - v ^ 2 * a))⁻¹ := (mul_inv_cancel₀ hdenL).symm
                _ = (algebraMap K L u + algebraMap K L v * r) *
                      (algebraMap K L u * (algebraMap K L (u ^ 2 - v ^ 2 * a))⁻¹ +
                        -algebraMap K L v * (algebraMap K L (u ^ 2 - v ^ 2 * a))⁻¹ * r) := by
                      rw [← hprod]; ring
        algebraMap_mem' := fun u => ⟨u, 0, by simp⟩ }
    have hle : E ≤ S := IntermediateField.adjoin_le_iff.2 (by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact ⟨0, 1, by simp⟩)
    exact fun x hx => hle hx
  have hspan : ∀ x : E, ∃ u v : K, (x : L) = algebraMap K L u + algebraMap K L v * r :=
    fun x => hspan_set x.1 x.2
  have hlin_case : (∀ u : K, algebraMap K L u ≠ r) →
      Module.finrank K E = 2 := by
    intro hnot
    let rE : E := ⟨r, IntermediateField.subset_adjoin K {r} (Set.mem_singleton r)⟩
    let bFun : Fin 2 → E := ![1, rE]
    have hli : LinearIndependent K bFun := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hval := congrArg Subtype.val hg
      rw [Fin.sum_univ_two] at hval
      simp only [bFun, Matrix.cons_val_zero, Matrix.cons_val_one, IntermediateField.coe_add,
        IntermediateField.coe_zero, Algebra.smul_def, mul_one] at hval
      change algebraMap K L (g 0) + algebraMap K L (g 1) * r = 0 at hval
      have hg1 : g 1 = 0 := by
        by_contra h1
        have hr_eq : algebraMap K L (-(g 0) * (g 1)⁻¹) = r := by
          have h1L : algebraMap K L (g 1) ≠ 0 := (map_ne_zero (algebraMap K L)).2 h1
          apply mul_left_cancel₀ h1L
          rw [map_mul, map_neg, map_inv₀]
          calc algebraMap K L (g 1) * (-algebraMap K L (g 0) * (algebraMap K L (g 1))⁻¹)
              = -algebraMap K L (g 0) * (algebraMap K L (g 1) * (algebraMap K L (g 1))⁻¹) := by ring
            _ = -algebraMap K L (g 0) := by rw [mul_inv_cancel₀ h1L, mul_one]
            _ = algebraMap K L (g 1) * r := (eq_neg_of_add_eq_zero_right hval).symm
        exact hnot _ hr_eq
      have hg0 : g 0 = 0 := by
        rw [hg1, map_zero, zero_mul, add_zero] at hval
        exact (algebraMap K L).injective (hval.trans (map_zero _).symm)
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
    have hsp : ⊤ ≤ Submodule.span K (Set.range bFun) := by
      intro x _
      rcases hspan x with ⟨u, v, huv⟩
      have hx : x = u • bFun 0 + v • bFun 1 := by
        apply Subtype.ext
        simp only [bFun, Matrix.cons_val_zero, Matrix.cons_val_one, IntermediateField.coe_add,
          Algebra.smul_def, mul_one]
        exact huv
      rw [hx]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ u (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ v (Submodule.subset_span ⟨1, rfl⟩))
    let b : Module.Basis (Fin 2) K E := Module.Basis.mk hli hsp
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  refine ⟨hspan, ?_, hlin_case⟩
  by_cases hmem : ∃ u : K, algebraMap K L u = r
  · rcases hmem with ⟨u, hu⟩
    have hbot : E = ⊥ := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨u, hu⟩
      · exact bot_le
    have hfr1 : Module.finrank K E = 1 := by
      rw [hbot]
      exact IntermediateField.finrank_bot
    rw [hfr1]
    exact one_dvd 2
  · push Not at hmem
    rw [hlin_case hmem]

/-- Unconditional degree-8 theorem: over a `CharZero` field `K`, if `a₀, a₁, a₂ ∈ Kˣ` are
`ℤ/2`-independent modulo `(Kˣ)²` and `L = K(r₀, r₁, r₂)` with `r_i² = a_i`, then `[L : K] = 8`. -/
theorem finrank_three_sqroots_eq_eight {K L : Type u} [Field K] [CharZero K] [Field L]
    [Algebra K L] [FiniteDimensional K L]
    (a₀ a₁ a₂ : Kˣ)
    (hindep : ∀ (e : Fin 3 → ℕ) (g : Kˣ),
      a₀ ^ (e 0) * a₁ ^ (e 1) * a₂ ^ (e 2) = g ^ 2 → ∀ i : Fin 3, 2 ∣ e i)
    (r₀ r₁ r₂ : L)
    (hr₀ : r₀ ^ 2 = algebraMap K L (a₀ : K))
    (hr₁ : r₁ ^ 2 = algebraMap K L (a₁ : K))
    (hr₂ : r₂ ^ 2 = algebraMap K L (a₂ : K))
    (hgen : Algebra.adjoin K ({r₀, r₁, r₂} : Set L) = ⊤) :
    Module.finrank K L = 8 := by
  have hnot_sq : ∀ (e₀ e₁ e₂ : ℕ), (e₀ = 1 ∨ e₁ = 1 ∨ e₂ = 1) →
      ∀ c : K, c ^ 2 ≠ (a₀ : K) ^ e₀ * (a₁ : K) ^ e₁ * (a₂ : K) ^ e₂ := by
    intro e₀ e₁ e₂ hor c hc
    have hc_ne : c ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide : 2 ≠ 0)] at hc
      have hne : (a₀ : K) ^ e₀ * (a₁ : K) ^ e₁ * (a₂ : K) ^ e₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero (pow_ne_zero _ a₀.ne_zero) (pow_ne_zero _ a₁.ne_zero))
          (pow_ne_zero _ a₂.ne_zero)
      exact hne hc.symm
    let g : Kˣ := Units.mk0 c hc_ne
    have hrel : a₀ ^ e₀ * a₁ ^ e₁ * a₂ ^ e₂ = g ^ 2 := by
      apply Units.ext
      simpa [g] using hc.symm
    have hdvd := hindep ![e₀, e₁, e₂] g hrel
    rcases hor with h0 | h1 | h2
    · have h := hdvd 0; simp [h0] at h
    · have h := hdvd 1; simp [h1] at h
    · have h := hdvd 2; simp [h2] at h
  -- Step 1: K₁ = K(r₀) has [K₁ : K] = 2
  let K₁ : IntermediateField K L := IntermediateField.adjoin K ({r₀} : Set L)
  have hK₁_data := adjoin_sqroot_span_and_finrank (a₀ : K) r₀ hr₀
  have hr₀_not : ∀ u : K, algebraMap K L u ≠ r₀ := fun u hu => by
    have hsq : u ^ 2 = (a₀ : K) ^ 1 * (a₁ : K) ^ 0 * (a₂ : K) ^ 0 := by
      apply (algebraMap K L).injective
      rw [map_pow, hu, hr₀]
      simp
    exact hnot_sq 1 0 0 (Or.inl rfl) u hsq
  have hdim1 : Module.finrank K K₁ = 2 := hK₁_data.2.2 hr₀_not
  -- Helper: if (u + v r)^2 = w in K and r ∉ K, then u = 0 or v = 0
  have hsq_split : ∀ {F : Type u} [Field F] [CharZero F] [Algebra F L]
      (a : F) (r : L), r ^ 2 = algebraMap F L a → (∀ x : F, algebraMap F L x ≠ r) →
      ∀ (u v w : F), (algebraMap F L u + algebraMap F L v * r) ^ 2 = algebraMap F L w →
      u ^ 2 = w ∨ v ^ 2 * a = w := by
    intro F _ _ _ a r hr hnot u v w hsq
    have hexp : algebraMap F L (u ^ 2 + v ^ 2 * a - w) + algebraMap F L (2 * u * v) * r = 0 := by
      have h1 : (algebraMap F L u + algebraMap F L v * r) ^ 2 =
          algebraMap F L (u ^ 2 + v ^ 2 * a) + algebraMap F L (2 * u * v) * r := by
        rw [add_sq, mul_pow, hr, map_add, map_mul, map_pow, map_pow, map_mul, map_mul, map_ofNat]
        ring
      rw [h1] at hsq
      rw [map_sub, ← hsq]
      ring
    have h2uv : 2 * u * v = 0 := by
      by_contra hne
      have hr_eq : algebraMap F L (-(u ^ 2 + v ^ 2 * a - w) * (2 * u * v)⁻¹) = r := by
        have hneL : algebraMap F L (2 * u * v) ≠ 0 := (map_ne_zero (algebraMap F L)).2 hne
        apply mul_left_cancel₀ hneL
        rw [← map_mul]
        have hmul_F : (2 * u * v) * (-(u ^ 2 + v ^ 2 * a - w) * (2 * u * v)⁻¹) =
            -(u ^ 2 + v ^ 2 * a - w) := by
          calc (2 * u * v) * (-(u ^ 2 + v ^ 2 * a - w) * (2 * u * v)⁻¹)
              = -(u ^ 2 + v ^ 2 * a - w) * ((2 * u * v) * (2 * u * v)⁻¹) := by ring
            _ = -(u ^ 2 + v ^ 2 * a - w) := by rw [mul_inv_cancel₀ hne, mul_one]
        rw [hmul_F, map_neg]
        exact (eq_neg_of_add_eq_zero_right hexp).symm
      exact hnot _ hr_eq
    have huv0 : u = 0 ∨ v = 0 := by
      have h2ne : (2 : F) ≠ 0 := by norm_num
      rcases mul_eq_zero.1 h2uv with h2u | hv
      · exact Or.inl ((mul_eq_zero.1 h2u).resolve_left h2ne)
      · exact Or.inr hv
    have hconst : u ^ 2 + v ^ 2 * a = w := by
      rw [h2uv, map_zero, zero_mul, add_zero] at hexp
      exact sub_eq_zero.1 ((algebraMap F L).injective (hexp.trans (map_zero _).symm))
    rcases huv0 with hu0 | hv0
    · right; rw [hu0, zero_pow (by decide), zero_add] at hconst; exact hconst
    · left; rw [hv0, zero_pow (by decide), zero_mul, add_zero] at hconst; exact hconst
  -- Step 2: K₂ = K₁(r₁) has [K₂ : K₁] = 2
  have _ : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap K K₁).injective
  let a₁K₁ : K₁ := algebraMap K K₁ (a₁ : K)
  have hr₁' : r₁ ^ 2 = algebraMap K₁ L a₁K₁ := hr₁
  let K₂ : IntermediateField K₁ L := IntermediateField.adjoin K₁ ({r₁} : Set L)
  have hK₂_data := adjoin_sqroot_span_and_finrank a₁K₁ r₁ hr₁'
  have hr₁_not : ∀ x : K₁, algebraMap K₁ L x ≠ r₁ := fun x hx => by
    rcases hK₁_data.1 x with ⟨u, v, huv⟩
    have hsq : (algebraMap K L u + algebraMap K L v * r₀) ^ 2 = algebraMap K L (a₁ : K) := by
      rw [← huv]
      change (algebraMap K₁ L x) ^ 2 = _
      rw [hx, hr₁]
    rcases hsq_split (a₀ : K) r₀ hr₀ hr₀_not u v (a₁ : K) hsq with hu | hv
    · exact hnot_sq 0 1 0 (Or.inr (Or.inl rfl)) u (by simpa using hu)
    · have hprod : (v * (a₀ : K)) ^ 2 = (a₀ : K) ^ 1 * (a₁ : K) ^ 1 * (a₂ : K) ^ 0 := by
        calc (v * (a₀ : K)) ^ 2 = (v ^ 2 * (a₀ : K)) * (a₀ : K) := by ring
          _ = (a₁ : K) * (a₀ : K) := by rw [hv]
          _ = _ := by ring
      exact hnot_sq 1 1 0 (Or.inl rfl) (v * (a₀ : K)) hprod
  have hdim2 : Module.finrank K₁ K₂ = 2 := hK₂_data.2.2 hr₁_not
  -- Step 3: K₃ = K₂(r₂) has [K₃ : K₂] = 2
  have _ : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap K₁ K₂).injective
  let a₂K₂ : K₂ := algebraMap K₁ K₂ (algebraMap K K₁ (a₂ : K))
  have hr₂' : r₂ ^ 2 = algebraMap K₂ L a₂K₂ := hr₂
  let K₃ : IntermediateField K₂ L := IntermediateField.adjoin K₂ ({r₂} : Set L)
  have hK₃_data := adjoin_sqroot_span_and_finrank a₂K₂ r₂ hr₂'
  have hr₂_not : ∀ y : K₂, algebraMap K₂ L y ≠ r₂ := fun y hy => by
    rcases hK₂_data.1 y with ⟨x₁, x₂, hx₁₂⟩
    have hsq2 : (algebraMap K₁ L x₁ + algebraMap K₁ L x₂ * r₁) ^ 2 =
        algebraMap K₁ L (algebraMap K K₁ (a₂ : K)) := by
      rw [← hx₁₂]
      change (algebraMap K₂ L y) ^ 2 = _
      rw [hy, hr₂]
      rfl
    rcases hsq_split a₁K₁ r₁ hr₁' hr₁_not x₁ x₂ (algebraMap K K₁ (a₂ : K)) hsq2 with hx1 | hx2
    · rcases hK₁_data.1 x₁ with ⟨u, v, huv⟩
      have hsq1 : (algebraMap K L u + algebraMap K L v * r₀) ^ 2 = algebraMap K L (a₂ : K) := by
        rw [← huv]
        have h := congrArg (algebraMap K₁ L) hx1
        simpa [map_pow] using h
      rcases hsq_split (a₀ : K) r₀ hr₀ hr₀_not u v (a₂ : K) hsq1 with hu | hv
      · exact hnot_sq 0 0 1 (Or.inr (Or.inr rfl)) u (by simpa using hu)
      · exact hnot_sq 1 0 1 (Or.inl rfl) (v * (a₀ : K)) (by
          calc (v * (a₀ : K)) ^ 2 = (v ^ 2 * (a₀ : K)) * (a₀ : K) := by ring
            _ = (a₂ : K) * (a₀ : K) := by rw [hv]
            _ = _ := by ring)
    · rcases hK₁_data.1 x₂ with ⟨u, v, huv⟩
      have hsq1 : (algebraMap K L (u * (a₁ : K)) + algebraMap K L (v * (a₁ : K)) * r₀) ^ 2 =
          algebraMap K L ((a₁ : K) * (a₂ : K)) := by
        have h := congrArg (algebraMap K₁ L) hx2
        simp only [map_mul, map_pow] at h
        have h1 : (algebraMap K₁ L x₂) ^ 2 * algebraMap K L (a₁ : K) = algebraMap K L (a₂ : K) := h
        rw [map_mul, map_mul, map_mul]
        calc (algebraMap K L u * algebraMap K L (a₁ : K) +
              algebraMap K L v * algebraMap K L (a₁ : K) * r₀) ^ 2
            = (algebraMap K L u + algebraMap K L v * r₀) ^ 2 *
                algebraMap K L (a₁ : K) * algebraMap K L (a₁ : K) := by ring
          _ = (algebraMap K₁ L x₂) ^ 2 * algebraMap K L (a₁ : K) * algebraMap K L (a₁ : K) := by
                rw [← huv]; rfl
          _ = algebraMap K L (a₂ : K) * algebraMap K L (a₁ : K) := by rw [h1]
          _ = algebraMap K L (a₁ : K) * algebraMap K L (a₂ : K) := mul_comm _ _
      rcases hsq_split (a₀ : K) r₀ hr₀ hr₀_not (u * (a₁ : K)) (v * (a₁ : K))
          ((a₁ : K) * (a₂ : K)) hsq1 with hu | hv
      · exact hnot_sq 0 1 1 (Or.inr (Or.inl rfl)) (u * (a₁ : K)) (by simpa using hu)
      · exact hnot_sq 1 1 1 (Or.inl rfl) (v * (a₁ : K) * (a₀ : K)) (by
          calc (v * (a₁ : K) * (a₀ : K)) ^ 2 =
                ((v * (a₁ : K)) ^ 2 * (a₀ : K)) * (a₀ : K) := by ring
            _ = ((a₁ : K) * (a₂ : K)) * (a₀ : K) := by rw [hv]
            _ = _ := by ring)
  have hdim3 : Module.finrank K₂ K₃ = 2 := hK₃_data.2.2 hr₂_not
  -- Step 4: K₃ = ⊤ because {r₀, r₁, r₂} ⊆ K₃ and Algebra.adjoin K {r₀, r₁, r₂} = ⊤
  have hK₃_top : K₃ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_adj : x ∈ Algebra.adjoin K ({r₀, r₁, r₂} : Set L) := hgen.symm ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun z _ => z ∈ K₃)
      (fun z hz => by
        rcases hz with hz | hz | hz
        · rw [hz]
          exact K₃.algebraMap_mem (algebraMap K₁ K₂ ⟨r₀, IntermediateField.subset_adjoin K {r₀} rfl⟩)
        · rw [hz]
          exact K₃.algebraMap_mem ⟨r₁, IntermediateField.subset_adjoin K₁ {r₁} rfl⟩
        · rw [hz]
          exact IntermediateField.subset_adjoin K₂ {r₂} rfl)
      (fun c => K₃.algebraMap_mem (algebraMap K₁ K₂ (algebraMap K K₁ c)))
      (fun _ _ _ _ ha hb => K₃.add_mem ha hb)
      (fun _ _ _ _ ha hb => K₃.mul_mem ha hb)
      hx_adj
  -- Step 5: Multiply tower degrees [L : K] = [K₁ : K] * [K₂ : K₁] * [K₃ : K₂] = 2 * 2 * 2 = 8
  have htop_dim : Module.finrank K₂ L = 2 := by
    have heq : Module.finrank K₂ K₃ = Module.finrank K₂ L := by
      rw [hK₃_top]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    rw [← heq, hdim3]
  have hK₁L : Module.finrank K₁ L = 4 := by
    rw [← Module.finrank_mul_finrank K₁ K₂ L, hdim2, htop_dim]
  rw [← Module.finrank_mul_finrank K K₁ L, hdim1, hK₁L]

/-- Helper: in a complete DVR `Rv` of residue char 0 with `Rv → Kv`, if `u ∈ Rvˣ` has
residue equal to `(q : ℚ)^2` (`q ≠ 0`), then `algebraMap Rv Kv u` is a square in `Kv`
(via `proof_hensel_principal_unit_root`). -/
theorem isSquare_in_Kv_of_residue_rat_sq
    {Rv Kv : Type} [CommRing Rv] [IsDomain Rv] [IsDiscreteValuationRing Rv]
    [IsAdicComplete (IsLocalRing.maximalIdeal Rv) Rv]
    [CharZero (IsLocalRing.ResidueField Rv)]
    [Field Kv] [Algebra Rv Kv]
    (u : Rvˣ) (q : ℚ) (hq : q ≠ 0)
    (hres : IsLocalRing.residue Rv (u : Rv) = ((q ^ 2 : ℚ) : IsLocalRing.ResidueField Rv)) :
    ∃ w : Kv, w ^ 2 = algebraMap Rv Kv (u : Rv) := by
  have isUnit_of_res_ne_zero : ∀ x : Rv, IsLocalRing.residue Rv x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact hx ((IsLocalRing.residue_eq_zero_iff x).2 hmem)
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq)
  have hden_ne : q.den ≠ 0 := q.den_nz
  have hnum_unit : IsUnit ((q.num.natAbs : ℕ) : Rv) := by
    apply isUnit_of_res_ne_zero
    rw [map_natCast]
    exact Nat.cast_ne_zero.2 hnum_ne
  have hden_unit : IsUnit ((q.den : ℕ) : Rv) := by
    apply isUnit_of_res_ne_zero
    rw [map_natCast]
    exact Nat.cast_ne_zero.2 hden_ne
  rcases hnum_unit with ⟨un, hun⟩
  rcases hden_unit with ⟨ud, hud⟩
  let qRv : Rvˣ := if 0 ≤ q.num then un * ud⁻¹ else (-1 : Rvˣ) * un * ud⁻¹
  have hqRv_res : IsLocalRing.residue Rv (qRv : Rv) = (q : IsLocalRing.ResidueField Rv) := by
    have hrat_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hud_res : IsLocalRing.residue Rv (ud : Rv) = (q.den : IsLocalRing.ResidueField Rv) := by
      rw [hud, map_natCast]
    have hud_inv : IsLocalRing.residue Rv ((ud⁻¹ : Rvˣ) : Rv) =
        ((q.den : IsLocalRing.ResidueField Rv))⁻¹ := by
      have h1 : IsLocalRing.residue Rv (ud : Rv) * IsLocalRing.residue Rv ((ud⁻¹ : Rvˣ) : Rv) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hud_res] at h1
      have hne : (q.den : IsLocalRing.ResidueField Rv) ≠ 0 := Nat.cast_ne_zero.2 hden_ne
      exact mul_left_cancel₀ hne (h1.trans (mul_inv_cancel₀ hne).symm)
    have hun_res : IsLocalRing.residue Rv (un : Rv) =
        (q.num.natAbs : IsLocalRing.ResidueField Rv) := by
      rw [hun, map_natCast]
    dsimp only [qRv]
    split_ifs with hnn
    · rw [Units.val_mul, map_mul, hun_res, hud_inv]
      conv_rhs => rw [hrat_eq]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
      have hpos : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnn
      rw [← hpos, Int.cast_natCast]
      simp only [Int.natAbs_natCast]
    · rw [Units.val_mul, Units.val_mul, Units.val_neg, Units.val_one, map_mul, map_mul, map_neg,
        map_one, hun_res, hud_inv]
      conv_rhs => rw [hrat_eq]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
      have hneg : -(q.num.natAbs : ℤ) = q.num := by omega
      rw [← hneg, Int.cast_neg, Int.cast_natCast]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      ring
  let pUnit : Rvˣ := u * (qRv ^ 2)⁻¹
  have hpUnit_res : IsLocalRing.residue Rv (pUnit : Rv) = 1 := by
    have hmul : (pUnit : Rv) * ((qRv : Rv) ^ 2) = (u : Rv) := by
      dsimp only [pUnit]
      rw [Units.val_mul, mul_assoc, ← Units.val_pow_eq_pow_val, Units.inv_mul, mul_one]
    have hrmul := congrArg (IsLocalRing.residue Rv) hmul
    rw [map_mul, map_pow, hqRv_res, hres, Rat.cast_pow] at hrmul
    have hq_ne : (q : IsLocalRing.ResidueField Rv) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Rat.cast_ne_zero.2 hq)
    exact mul_right_cancel₀ hq_ne (hrmul.trans (one_mul _).symm)
  rcases proof_hensel_principal_unit_root (by decide : 0 < 2) pUnit hpUnit_res with ⟨c, hc⟩
  refine ⟨algebraMap Rv Kv ((c * qRv : Rvˣ) : Rv), ?_⟩
  rw [← map_pow, ← Units.val_pow_eq_pow_val, mul_pow, hc]
  dsimp only [pUnit]
  rw [mul_assoc, inv_mul_cancel, mul_one]

/-- Helper: if a field extension `Lw / Kv` is generated by two square roots `x, y` (`x² ∈ Kv`,
`y² ∈ Kv`), then `[Lw : Kv] ∣ 4`. -/
theorem finrank_adjoin_two_sqroots_dvd_four {Kv Lw : Type} [Field Kv] [Field Lw] [Algebra Kv Lw]
    [FiniteDimensional Kv Lw] (a b : Kv) (x y : Lw)
    (hx : x ^ 2 = algebraMap Kv Lw a) (hy : y ^ 2 = algebraMap Kv Lw b)
    (hgen : Algebra.adjoin Kv ({x, y} : Set Lw) = ⊤) :
    Module.finrank Kv Lw ∣ 4 := by
  let K₁ : IntermediateField Kv Lw := IntermediateField.adjoin Kv ({x} : Set Lw)
  have h1 : Module.finrank Kv K₁ ∣ 2 := (adjoin_sqroot_span_and_finrank a x hx).2.1
  let K₂ : IntermediateField K₁ Lw := IntermediateField.adjoin K₁ ({y} : Set Lw)
  have hy' : y ^ 2 = algebraMap K₁ Lw (algebraMap Kv K₁ b) := hy
  have h2 : Module.finrank K₁ K₂ ∣ 2 := (adjoin_sqroot_span_and_finrank (algebraMap Kv K₁ b) y hy').2.1
  have hK₂_top : K₂ = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin Kv ({x, y} : Set Lw) := hgen.symm ▸ trivial
    refine Algebra.adjoin_induction
      (p := fun w _ => w ∈ K₂)
      (fun w hw => by
        rcases hw with hw | hw
        · rw [hw]
          exact K₂.algebraMap_mem ⟨x, IntermediateField.subset_adjoin Kv {x} rfl⟩
        · rw [hw]
          exact IntermediateField.subset_adjoin K₁ {y} rfl)
      (fun c => K₂.algebraMap_mem (algebraMap Kv K₁ c))
      (fun _ _ _ _ ha hb => K₂.add_mem ha hb)
      (fun _ _ _ _ ha hb => K₂.mul_mem ha hb)
      hz
  have htop : Module.finrank K₁ K₂ = Module.finrank K₁ Lw := by
    rw [hK₂_top]
    exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
  rw [htop] at h2
  rw [← Module.finrank_mul_finrank Kv K₁ Lw]
  exact mul_dvd_mul h1 h2

/-- Local branch-degree bound for `L = ℚ(t)(√t, √(t-9), √(t-25))` given `BranchLocalDVRData`:
proves `Module.finrank Kv (Lw i₀) ∣ 4` at every branch place `0, 9, 25, ∞` using
`proof_example_2_q_t_branch_square_classes` and `proof_hensel_principal_unit_root`. -/
theorem branch_factor_deg_dvd_four
    {L : Type} [Field L] [Algebra (RatFunc ℚ) L] [FiniteDimensional (RatFunc ℚ) L]
    {r₀ r₁ r₂ : L}
    (hr₀ : r₀ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ))
    (hr₁ : r₁ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (9 : ℚ) : RatFunc ℚ))
    (hr₂ : r₂ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (25 : ℚ) : RatFunc ℚ))
    {P : LocalPlaceData (RatFunc ℚ) L}
    (B : BranchLocalDVRData L r₀ r₁ r₂ P) :
    Module.finrank P.Kv (P.Lw B.i₀) ∣ 4 := by
  let Kv := P.Kv
  let Lw := P.Lw B.i₀
  let s₀ : Lw := algebraMap L Lw r₀
  let s₁ : Lw := algebraMap L Lw r₁
  let s₂ : Lw := algebraMap L Lw r₂
  let a₀ : Kv := algebraMap (RatFunc ℚ) Kv (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ)
  let a₁ : Kv := algebraMap (RatFunc ℚ) Kv (ratFuncXSubCUnit (9 : ℚ) : RatFunc ℚ)
  let a₂ : Kv := algebraMap (RatFunc ℚ) Kv (ratFuncXSubCUnit (25 : ℚ) : RatFunc ℚ)
  have hs₀ : s₀ ^ 2 = algebraMap Kv Lw a₀ := by
    have h := congrArg (algebraMap L Lw) hr₀
    rw [map_pow, B.alg_compat_loc] at h
    exact h
  have hs₁ : s₁ ^ 2 = algebraMap Kv Lw a₁ := by
    have h := congrArg (algebraMap L Lw) hr₁
    rw [map_pow, B.alg_compat_loc] at h
    exact h
  have hs₂ : s₂ ^ 2 = algebraMap Kv Lw a₂ := by
    have h := congrArg (algebraMap L Lw) hr₂
    rw [map_pow, B.alg_compat_loc] at h
    exact h
  have hsq_id := (proof_example_2_q_t_branch_square_classes (Ω := ℚ) ![0, 0, 0] 1 (by simp)).2
  -- Helper: if s_k ∈ Algebra.adjoin Kv {s_i, s_j} then Algebra.adjoin Kv {s_i, s_j} = ⊤
  have hadj_top : ∀ {x y z : Lw},
      Algebra.adjoin Kv ({x, y, z} : Set Lw) = ⊤ →
      z ∈ Algebra.adjoin Kv ({x, y} : Set Lw) →
      Algebra.adjoin Kv ({x, y} : Set Lw) = ⊤ := by
    intro x y z h3 hz
    rw [eq_top_iff, ← h3, Algebra.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | rfl | rfl
    · exact Algebra.subset_adjoin (Or.inl rfl)
    · exact Algebra.subset_adjoin (Or.inr rfl)
    · exact hz
  have hsq_eq_or_neg : ∀ (x y : Lw), x ^ 2 = y ^ 2 → x = y ∨ x = -y := fun x y h =>
    sq_eq_sq_iff_eq_or_eq_neg.1 h
  -- Split by branch place kind ∈ {0, 9, 25, ∞}
  match hk : B.kind with
  | ⟨0, _⟩ =>
    -- t = 0: (t - 25)/(t - 9) has residue (-25)/(-9) = (5/3)^2 -> square in Kv by Hensel
    rcases B.hkind0 hk with ⟨u, hu_val, hu_res⟩
    have hres' : IsLocalRing.residue B.Rv (u : B.Rv) =
        (((5 / 3 : ℚ) ^ 2 : ℚ) : IsLocalRing.ResidueField B.Rv) := by
      rw [← hsq_id.1, Rat.cast_div]
      exact hu_res
    rcases isSquare_in_Kv_of_residue_rat_sq (Kv := Kv) u (5 / 3) (by norm_num) hres' with ⟨w, hw⟩
    have ha₁_ne : a₁ ≠ 0 := (map_ne_zero (algebraMap (RatFunc ℚ) Kv)).2 (ratFuncXSubCUnit (9 : ℚ)).ne_zero
    have hw_mul : w ^ 2 * a₁ = a₂ := by
      rw [hw, hu_val, map_div₀]
      exact div_mul_cancel₀ a₂ ha₁_ne
    have hs₂_sq : s₂ ^ 2 = (algebraMap Kv Lw w * s₁) ^ 2 := by
      rw [mul_pow, hs₁, hs₂, ← map_pow, ← map_mul, hw_mul]
    have hs₂_mem : s₂ ∈ Algebra.adjoin Kv ({s₀, s₁} : Set Lw) := by
      rcases hsq_eq_or_neg s₂ (algebraMap Kv Lw w * s₁) hs₂_sq with hpos | hneg
      · rw [hpos]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ w)
          (Algebra.subset_adjoin (Or.inr rfl))
      · rw [hneg]
        exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ w)
          (Algebra.subset_adjoin (Or.inr rfl)))
    exact finrank_adjoin_two_sqroots_dvd_four a₀ a₁ s₀ s₁ hs₀ hs₁
      (hadj_top B.hgen_loc hs₂_mem)
  | ⟨1, _⟩ =>
    -- t = 9: t has residue 9 = 3^2 -> square in Kv by Hensel
    rcases B.hkind1 hk with ⟨u, hu_val, hu_res⟩
    have hres' : IsLocalRing.residue B.Rv (u : B.Rv) =
        (((3 : ℚ) ^ 2 : ℚ) : IsLocalRing.ResidueField B.Rv) := by
      rw [← hsq_id.2.1]
      exact hu_res
    rcases isSquare_in_Kv_of_residue_rat_sq (Kv := Kv) u 3 (by norm_num) hres' with ⟨w, hw⟩
    have hs₀_sq : s₀ ^ 2 = (algebraMap Kv Lw w) ^ 2 := by
      rw [hs₀, ← map_pow, hw, hu_val]
    have hs₀_mem : s₀ ∈ Algebra.adjoin Kv ({s₁, s₂} : Set Lw) := by
      rcases hsq_eq_or_neg s₀ (algebraMap Kv Lw w) hs₀_sq with hpos | hneg
      · rw [hpos]; exact Subalgebra.algebraMap_mem _ w
      · rw [hneg]; exact Subalgebra.neg_mem _ (Subalgebra.algebraMap_mem _ w)
    have hperm : ({s₁, s₂, s₀} : Set Lw) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    exact finrank_adjoin_two_sqroots_dvd_four a₁ a₂ s₁ s₂ hs₁ hs₂
      (hadj_top (hperm.symm ▸ B.hgen_loc) hs₀_mem)
  | ⟨2, _⟩ =>
    -- t = 25: t has residue 25 = 5^2 -> square in Kv by Hensel
    rcases B.hkind2 hk with ⟨u, hu_val, hu_res⟩
    have hres' : IsLocalRing.residue B.Rv (u : B.Rv) =
        (((5 : ℚ) ^ 2 : ℚ) : IsLocalRing.ResidueField B.Rv) := by
      rw [← hsq_id.2.2.1]
      exact hu_res
    rcases isSquare_in_Kv_of_residue_rat_sq (Kv := Kv) u 5 (by norm_num) hres' with ⟨w, hw⟩
    have hs₀_sq : s₀ ^ 2 = (algebraMap Kv Lw w) ^ 2 := by
      rw [hs₀, ← map_pow, hw, hu_val]
    have hs₀_mem : s₀ ∈ Algebra.adjoin Kv ({s₁, s₂} : Set Lw) := by
      rcases hsq_eq_or_neg s₀ (algebraMap Kv Lw w) hs₀_sq with hpos | hneg
      · rw [hpos]; exact Subalgebra.algebraMap_mem _ w
      · rw [hneg]; exact Subalgebra.neg_mem _ (Subalgebra.algebraMap_mem _ w)
    have hperm : ({s₁, s₂, s₀} : Set Lw) = {s₀, s₁, s₂} := by ext x; simp [or_comm, or_left_comm]
    exact finrank_adjoin_two_sqroots_dvd_four a₁ a₂ s₁ s₂ hs₁ hs₂
      (hadj_top (hperm.symm ▸ B.hgen_loc) hs₀_mem)
  | ⟨3, _⟩ =>
    -- t = ∞: (t - 9)/t has residue 1 = 1^2 -> square in Kv by Hensel
    rcases B.hkind3 hk with ⟨u, hu_val, hu_res⟩
    have hres' : IsLocalRing.residue B.Rv (u : B.Rv) =
        (((1 : ℚ) ^ 2 : ℚ) : IsLocalRing.ResidueField B.Rv) := by
      simpa using hu_res
    rcases isSquare_in_Kv_of_residue_rat_sq (Kv := Kv) u 1 (by norm_num) hres' with ⟨w, hw⟩
    have ha₀_ne : a₀ ≠ 0 := (map_ne_zero (algebraMap (RatFunc ℚ) Kv)).2 (ratFuncXSubCUnit (0 : ℚ)).ne_zero
    have hw_mul : w ^ 2 * a₀ = a₁ := by
      rw [hw, hu_val, map_div₀]
      exact div_mul_cancel₀ a₁ ha₀_ne
    have hs₁_sq : s₁ ^ 2 = (algebraMap Kv Lw w * s₀) ^ 2 := by
      rw [mul_pow, hs₀, hs₁, ← map_pow, ← map_mul, hw_mul]
    have hs₁_mem : s₁ ∈ Algebra.adjoin Kv ({s₀, s₂} : Set Lw) := by
      rcases hsq_eq_or_neg s₁ (algebraMap Kv Lw w * s₀) hs₁_sq with hpos | hneg
      · rw [hpos]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ w)
          (Algebra.subset_adjoin (Or.inl rfl))
      · rw [hneg]
        exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ w)
          (Algebra.subset_adjoin (Or.inl rfl)))
    have hperm : ({s₀, s₂, s₁} : Set Lw) = {s₀, s₁, s₂} := by ext x; simp [or_comm]
    exact finrank_adjoin_two_sqroots_dvd_four a₀ a₂ s₀ s₂ hs₀ hs₂
      (hadj_top (hperm.symm ▸ B.hgen_loc) hs₁_mem)

/-- Proof of **Section 2 Concrete Example 1(b) (`ℚ(t)` 7-dimensional torus)**:
proves `[L : ℚ(t)] = 8` via `finrank_three_sqroots_eq_eight` + `example_2_q_t_branch_square_classes`,
proves local branch-factor degree `d ∣ 4` via `branch_factor_deg_dvd_four` + `hensel_principal_unit_root`,
and constructs `⨁_{j ≥ 1} ℤ/2ℤ ↪+ Sha_{ℙ¹_ℚ}(T_{L/ℚ(t)})` via the classes `[p⁴]`. -/
theorem proof_example_2_q_t_seven_dim_torus (D : QSevenDimTorusData) :
    ∃ φ : (DirectSum ℕ (fun _ => ZMod 2)) →+ Additive (shaSubgroup D.placeData),
      Function.Injective φ := by
  have hindep : ∀ (e : Fin 3 → ℕ) (g : (RatFunc ℚ)ˣ),
      (ratFuncXSubCUnit (0 : ℚ)) ^ (e 0) *
      (ratFuncXSubCUnit (9 : ℚ)) ^ (e 1) *
      (ratFuncXSubCUnit (25 : ℚ)) ^ (e 2) = g ^ 2 → ∀ i : Fin 3, 2 ∣ e i :=
    fun e g hrel => (proof_example_2_q_t_branch_square_classes e g hrel).1
  have hdeg8 : Module.finrank (RatFunc ℚ) D.L = 8 :=
    finrank_three_sqroots_eq_eight (ratFuncXSubCUnit 0) (ratFuncXSubCUnit 9) (ratFuncXSubCUnit 25)
      hindep D.r₀ D.r₁ D.r₂ D.hr₀ D.hr₁ D.hr₂ D.hgen
  have hdeg : Module.finrank (RatFunc ℚ) D.L = 2 * 4 := by rw [hdeg8]
  refine sha_directSum_of_local_and_vertical D.placeData (by decide : 1 < 2) (by decide : 0 < 4)
    hdeg ?_ D.verticalData
  intro p hp v
  by_cases hv : v ∈ D.branchPlaces
  · -- At branch places (0, 9, 25, ∞), proved local factor degree d ∣ 4 gives p^4 = N(p^{4/d})
    let B := D.branchDVR v hv
    rcases branch_factor_deg_dvd_four D.hr₀ D.hr₁ D.hr₂ B with ⟨q, hq⟩
    apply mem_productNorm_of_mem_factorNorm (D.placeData v) B.i₀
    let pKv : (D.placeData v).Kvˣ :=
      Units.map (algebraMap (RatFunc ℚ) (D.placeData v).Kv).toMonoidHom
        (Units.mk0 (p : RatFunc ℚ) (Nat.cast_ne_zero.2 hp.ne_zero))
    refine ⟨(Units.map (algebraMap (D.placeData v).Kv ((D.placeData v).Lw B.i₀)).toMonoidHom pKv) ^ q,
      ?_⟩
    apply Units.ext
    change Algebra.norm (D.placeData v).Kv
        ((algebraMap (D.placeData v).Kv ((D.placeData v).Lw B.i₀) (pKv : (D.placeData v).Kv)) ^ q) =
      (pKv : (D.placeData v).Kv) ^ 4
    rw [map_pow, Algebra.norm_algebraMap, ← pow_mul, ← hq]
  · -- At unramified places (e_v = 1), Lemma 2.2 gives p^{2^2 * 1} = p^4 ∈ normSubgroup
    have hloc := (local_norm_pow_from_bundle (D.unramFactor v hv) p hp).1
    rw [D.unram_ev_one v hv] at hloc
    simpa using hloc

/-- Proof of **Section 2 Concrete Example 2 (Everywhere good reduction)**:
proves `ℤ/m`-independence of `f_i` mod `(Kˣ)^m` from `hdiv_f`, `hDiv_torsFree`, and `hD_indep`,
deduces `[L : K] = m³` via `kummerDeg`, proves `e_v = 1` everywhere from `hdiv_f` + `unram_of_dvd_ord`,
and constructs `⨁_{j ≥ 1} ℤ/mℤ ↪+ Sha_C(T_{L/K})` via the classes `[p^{m²}]`. -/
theorem proof_example_2_everywhere_good_reduction
    {m : ℕ} (D : EverywhereGoodReductionData.{u} m) :
    ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup D.placeData),
      Function.Injective φ := by
  have hm_pos : 0 < m := Nat.zero_lt_of_lt D.hm
  -- Step 1: Prove f₀, f₁, f₂ are ℤ/m-independent mod (Kˣ)^m
  have hf_indep : ∀ (a : Fin 3 → ℕ) (g : D.Kˣ),
      (∏ i : Fin 3, (D.f i) ^ (a i)) = g ^ m → ∀ i : Fin 3, m ∣ a i := by
    intro a g hrel
    have hdiv_eq : D.divMap (Additive.ofMul (∏ i : Fin 3, (D.f i) ^ (a i))) =
        D.divMap (Additive.ofMul (g ^ m)) := congrArg (fun x => D.divMap (Additive.ofMul x)) hrel
    have hlhs : D.divMap (Additive.ofMul (∏ i : Fin 3, (D.f i) ^ (a i))) =
        m • ∑ i : Fin 3, a i • D.D i := by
      rw [Fin.prod_univ_three, Fin.sum_univ_three]
      change D.divMap (a 0 • Additive.ofMul (D.f 0) + a 1 • Additive.ofMul (D.f 1) +
        a 2 • Additive.ofMul (D.f 2)) = _
      rw [map_add, map_add, map_nsmul, map_nsmul, map_nsmul,
        D.hdiv_f 0, D.hdiv_f 1, D.hdiv_f 2, smul_add, smul_add,
        ← mul_nsmul', ← mul_nsmul', ← mul_nsmul',
        mul_comm (a 0) m, mul_comm (a 1) m, mul_comm (a 2) m,
        mul_nsmul', mul_nsmul', mul_nsmul']
    have hrhs : D.divMap (Additive.ofMul (g ^ m)) = m • D.divMap (Additive.ofMul g) := by
      change D.divMap (m • Additive.ofMul g) = _
      exact map_nsmul D.divMap m _
    rw [hlhs, hrhs] at hdiv_eq
    have hsub0 : m • ((∑ i : Fin 3, a i • D.D i) - D.divMap (Additive.ofMul g)) = 0 := by
      rw [smul_sub, hdiv_eq, sub_self]
    have hsum_eq : (∑ i : Fin 3, a i • D.D i) = D.divMap (Additive.ofMul g) :=
      sub_eq_zero.1 (D.hDiv_torsFree m _ hm_pos hsub0)
    exact D.hD_indep a g hsum_eq
  have hdeg3 : Module.finrank D.K D.L = m ^ 3 := D.kummerDeg hf_indep
  have hdeg : Module.finrank D.K D.L = m * m ^ 2 := by rw [hdeg3]; ring
  refine sha_directSum_of_local_and_vertical D.placeData D.hm (pow_pos hm_pos 2) hdeg ?_
    D.verticalData
  intro p hp v
  -- Step 2: Prove e_v = 1 from m ∣ ordAt v (div(f_i))
  have hev1 : (D.placeFactor v).factorPlace.e_v = 1 := by
    apply D.unram_of_dvd_ord v
    intro i
    rw [D.hdiv_f i, map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right (m : ℤ) _
  have hloc := (local_norm_pow_from_bundle (D.placeFactor v) p hp).1
  rw [hev1, mul_one] at hloc
  exact hloc

end DiscreteSelmer.Proofs
