/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Defs.Core
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 2 Core Proofs (`Lemma 2.1`, Hensel's Lemma, `Lemma 2.2`, `Lemma 2.3`)

Proves the algebraic and valuation-theoretic deductions of Lemmas 2.1, 2.2, and 2.3 from
Lean's three standard axioms (given the cited CFT/knot inputs in `NumberFieldNormInputs`,
the local DVR data in `LocalCurvePlaceData`, and the spreading-out DVR pair `(Rp, Sp)` in
`VerticalSpreadingData`):
* Pontryagin character separation for finite abelian groups into `ℚ / ℤ`;
* Hensel's lemma for `d`-th roots of principal units in complete DVRs of residue char 0;
* Construction of discrete valuations `dvrVal` from a DVR with uniformizer, ultrametric
  inequality, prime-factorization agreement `ν_p|_{ℚˣ} = padicValRat p`, and the norm
  valuation identity `ν_p(N_{L/K} x) = [L : K] · w_p(x)`.
-/

/-! ## Pontryagin Character Separation for Finite Abelian Groups -/

/-- `ℚ / ℤ` is divisible: for every `y : QModZ` and `d > 0`, there exists `z` with `d • z = y`. -/
theorem qmodz_divisible (y : QModZ) {d : ℕ} (hd : 0 < d) :
    ∃ z : QModZ, d • z = y := by
  refine QuotientAddGroup.induction_on y fun q => ?_
  refine ⟨QuotientAddGroup.mk (q / (d : ℚ)), ?_⟩
  change QuotientAddGroup.mk (d • (q / (d : ℚ))) = QuotientAddGroup.mk q
  congr 1
  rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd.ne')]

/-- Extending a homomorphism `H →+ QModZ` by one element `g` of a finite abelian group `G`. -/
theorem extend_hom_by_one {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (φ : H →+ QModZ) (g : G) :
    ∃ ψ : (H ⊔ AddSubgroup.zmultiples g : AddSubgroup G) →+ QModZ,
      ∀ h : H, ψ ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h := by
  classical
  have hex_pos : ∃ n : ℕ, 0 < n ∧ n • g ∈ H :=
    ⟨addOrderOf g, addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite g), by
      rw [addOrderOf_nsmul_eq_zero]
      exact H.zero_mem⟩
  let d : ℕ := Nat.find hex_pos
  have hd_spec : 0 < d ∧ d • g ∈ H := Nat.find_spec hex_pos
  have hd_min : ∀ k : ℕ, 0 < k → k < d → k • g ∉ H := fun k hk hlt =>
    fun hmem => Nat.find_min hex_pos hlt ⟨hk, hmem⟩
  have hd_dvd_int : ∀ k : ℤ, k • g ∈ H → (d : ℤ) ∣ k := by
    intro k hk
    have hmod_lt : (k % (d : ℤ)).toNat < d := by
      have hpos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd_spec.1
      have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
      have hlt : k % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos k hpos
      omega
    have hmod_mem : (k % (d : ℤ)).toNat • g ∈ H := by
      have hpos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd_spec.1
      have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
      have hcast : ((k % (d : ℤ)).toNat : ℤ) = k % (d : ℤ) := Int.toNat_of_nonneg hnn
      have heq : k % (d : ℤ) = k - (d : ℤ) * (k / (d : ℤ)) := by
        have h := Int.mul_ediv_add_emod k (d : ℤ)
        omega
      rw [← natCast_zsmul, hcast, heq, sub_zsmul, mul_comm (d : ℤ), mul_zsmul, natCast_zsmul]
      exact H.add_mem hk (H.neg_mem (H.zsmul_mem hd_spec.2 _))
    have hmod_zero : (k % (d : ℤ)).toNat = 0 := by
      by_contra hne
      exact hd_min _ (Nat.pos_of_ne_zero hne) hmod_lt hmod_mem
    have hpos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.2 hd_spec.1
    have hnn : 0 ≤ k % (d : ℤ) := Int.emod_nonneg k (ne_of_gt hpos)
    have hrem0 : k % (d : ℤ) = 0 := by omega
    exact Int.dvd_of_emod_eq_zero hrem0
  rcases qmodz_divisible (φ ⟨d • g, hd_spec.2⟩) hd_spec.1 with ⟨z, hz⟩
  have hrep : ∀ x : (H ⊔ AddSubgroup.zmultiples g : AddSubgroup G),
      ∃ (h : H) (k : ℤ), h.1 + k • g = x.1 := fun x => by
    rcases AddSubgroup.mem_sup.1 x.2 with ⟨h, hh, y, hy, hxy⟩
    rcases AddSubgroup.mem_zmultiples_iff.1 hy with ⟨k, rfl⟩
    exact ⟨⟨h, hh⟩, k, hxy⟩
  have hwell : ∀ (h₁ h₂ : H) (k₁ k₂ : ℤ),
      h₁.1 + k₁ • g = h₂.1 + k₂ • g → φ h₁ + k₁ • z = φ h₂ + k₂ • z := by
    intro h₁ h₂ k₁ k₂ heq
    have hdiff : (k₁ - k₂) • g = h₂.1 - h₁.1 := by
      rw [sub_zsmul]
      apply eq_sub_of_add_eq
      calc k₁ • g + -(k₂ • g) + h₁.1 = (h₁.1 + k₁ • g) - k₂ • g := by abel
        _ = (h₂.1 + k₂ • g) - k₂ • g := by rw [heq]
        _ = h₂.1 := by abel
    have hmem : (k₁ - k₂) • g ∈ H := hdiff.symm ▸ H.sub_mem h₂.2 h₁.2
    rcases hd_dvd_int (k₁ - k₂) hmem with ⟨q, hq⟩
    have hφ : φ h₂ - φ h₁ = q • φ ⟨d • g, hd_spec.2⟩ := by
      rw [← map_sub, ← map_zsmul]
      congr 1
      apply Subtype.ext
      change h₂.1 - h₁.1 = q • (d • g)
      rw [← hdiff, hq, mul_comm, mul_zsmul, natCast_zsmul]
    have hz' : (k₁ - k₂) • z = q • φ ⟨d • g, hd_spec.2⟩ := by
      rw [hq, mul_comm, mul_zsmul, natCast_zsmul, hz]
    have hcomb : (φ h₁ + k₁ • z) - (φ h₂ + k₂ • z) = 0 := by
      calc (φ h₁ + k₁ • z) - (φ h₂ + k₂ • z)
          = (k₁ - k₂) • z - (φ h₂ - φ h₁) := by rw [sub_zsmul]; abel
        _ = q • φ ⟨d • g, hd_spec.2⟩ - q • φ ⟨d • g, hd_spec.2⟩ := by rw [hz', hφ]
        _ = 0 := sub_self _
    exact sub_eq_zero.1 hcomb
  let ψfun : (H ⊔ AddSubgroup.zmultiples g : AddSubgroup G) → QModZ :=
    fun x => φ (hrep x).choose + (hrep x).choose_spec.choose • z
  have hψ_eq : ∀ (x : (H ⊔ AddSubgroup.zmultiples g : AddSubgroup G)) (h : H) (k : ℤ),
      h.1 + k • g = x.1 → ψfun x = φ h + k • z := fun x h k hxk =>
    hwell _ h _ k ((hrep x).choose_spec.choose_spec.trans hxk.symm)
  refine ⟨
    { toFun := ψfun
      map_zero' := by
        rw [hψ_eq 0 0 0 (by simp), map_zero, zero_zsmul, add_zero]
      map_add' := fun x y => by
        rcases hrep x with ⟨hx, kx, hxeq⟩
        rcases hrep y with ⟨hy, ky, hyeq⟩
        rw [hψ_eq x hx kx hxeq, hψ_eq y hy ky hyeq]
        have hsum : (hx + hy).1 + (kx + ky) • g = (x + y).1 := by
          change (hx.1 + hy.1) + (kx + ky) • g = x.1 + y.1
          rw [add_zsmul, ← hxeq, ← hyeq]
          abel
        rw [hψ_eq (x + y) (hx + hy) (kx + ky) hsum, map_add, add_zsmul]
        abel },
    fun h => by
      change ψfun ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ = φ h
      rw [hψ_eq ⟨h.1, AddSubgroup.mem_sup_left h.2⟩ h 0 (by simp), zero_zsmul, add_zero]⟩

/-- Any homomorphism from a subgroup `H` of a finite abelian group `G` into `QModZ`
extends to all of `G`. -/
theorem extend_hom_qmodz_of_finite {G : Type*} [AddCommGroup G] [Finite G]
    (H : AddSubgroup G) (φ : H →+ QModZ) :
    ∃ ψ : G →+ QModZ, ∀ h : H, ψ h.1 = φ h := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have haux : ∀ n : ℕ, ∀ (K : AddSubgroup G) (ψ₀ : K →+ QModZ),
      Fintype.card G - Fintype.card K ≤ n → ∃ ψ : G →+ QModZ, ∀ k : K, ψ k.1 = ψ₀ k := by
    intro n
    induction n with
    | zero =>
      intro K ψ₀ hle
      have hcard : Fintype.card K = Fintype.card G := by
        have hle' : Fintype.card K ≤ Fintype.card G :=
          Fintype.card_le_of_injective Subtype.val Subtype.val_injective
        omega
      have htop : K = ⊤ := by
        ext g
        simp only [AddSubgroup.mem_top, iff_true]
        have hbij : Function.Bijective (Subtype.val : K → G) :=
          (Fintype.bijective_iff_injective_and_card Subtype.val).2 ⟨Subtype.val_injective, hcard⟩
        rcases hbij.2 g with ⟨⟨x, hx⟩, rfl⟩
        exact hx
      refine ⟨
        { toFun := fun g => ψ₀ ⟨g, htop.symm ▸ trivial⟩
          map_zero' := map_zero ψ₀
          map_add' := fun a b =>
            map_add ψ₀ (⟨a, htop.symm ▸ trivial⟩ : K) (⟨b, htop.symm ▸ trivial⟩ : K) },
        fun k => rfl⟩
    | succ m ih =>
      intro K ψ₀ hle
      by_cases htop : K = ⊤
      · refine ⟨
          { toFun := fun g => ψ₀ ⟨g, htop.symm ▸ trivial⟩
            map_zero' := map_zero ψ₀
            map_add' := fun a b =>
              map_add ψ₀ (⟨a, htop.symm ▸ trivial⟩ : K) (⟨b, htop.symm ▸ trivial⟩ : K) },
          fun k => rfl⟩
      · have hex : ∃ g : G, g ∉ K := by
          by_contra hall
          push Not at hall
          exact htop (by ext g; simp [hall g])
        rcases hex with ⟨g, hg⟩
        rcases extend_hom_by_one K ψ₀ g with ⟨ψ₁, hψ₁⟩
        let K' : AddSubgroup G := K ⊔ AddSubgroup.zmultiples g
        have hlt : Fintype.card K < Fintype.card K' := by
          let emb : K → K' := fun k => ⟨k.1, AddSubgroup.mem_sup_left k.2⟩
          have hinj : Function.Injective emb :=
            fun a b h => Subtype.ext (congrArg (fun z : K' => z.1) h)
          have hnot_surj : ¬ Function.Surjective emb := by
            intro hsurj
            rcases hsurj ⟨g, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples g)⟩ with ⟨k, hk⟩
            have hkg : k.1 = g := congrArg (fun z : K' => z.1) hk
            exact hg (hkg ▸ k.2)
          have hle_c : Fintype.card K ≤ Fintype.card K' := Fintype.card_le_of_injective emb hinj
          rcases eq_or_lt_of_le hle_c with heq | hstrict
          · exact (hnot_surj ((Fintype.bijective_iff_injective_and_card emb).2 ⟨hinj, heq⟩).2).elim
          · exact hstrict
        have hle' : Fintype.card G - Fintype.card K' ≤ m := by omega
        rcases ih K' ψ₁ hle' with ⟨ψ, hψ⟩
        exact ⟨ψ, fun k => (hψ ⟨k.1, AddSubgroup.mem_sup_left k.2⟩).trans (hψ₁ k)⟩
  exact haux (Fintype.card G) H φ (Nat.sub_le _ _)

/-- Character separation for finite abelian groups: if every homomorphism `G →+ QModZ`
kills `x`, then `x = 0`. -/
theorem eq_zero_of_forall_hom_qmodz_eq_zero {G : Type*} [AddCommGroup G] [Finite G]
    (x : G) (hx : ∀ χ : G →+ QModZ, χ x = 0) : x = 0 := by
  by_contra hne
  let n : ℕ := addOrderOf x
  have hn_pos : 0 < n := addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite x)
  have hn_gt1 : 1 < n := by
    by_contra hle
    have hn1 : n = 1 := by omega
    have h1 : 1 • x = 0 := hn1 ▸ addOrderOf_nsmul_eq_zero x
    rw [one_nsmul] at h1
    exact hne h1
  let H := AddSubgroup.zmultiples x
  have hrep : ∀ y : H, ∃ k : ℤ, k • x = y.1 := fun y => AddSubgroup.mem_zmultiples_iff.1 y.2
  have hwell : ∀ k₁ k₂ : ℤ, k₁ • x = k₂ • x →
      (QuotientAddGroup.mk ((k₁ : ℚ) / (n : ℚ)) : QModZ) =
        QuotientAddGroup.mk ((k₂ : ℚ) / (n : ℚ)) := by
    intro k₁ k₂ heq
    have hsub : (k₁ - k₂) • x = 0 := by rw [sub_zsmul, heq, add_neg_cancel]
    have hdvd : (n : ℤ) ∣ (k₁ - k₂) := addOrderOf_dvd_iff_zsmul_eq_zero.2 hsub
    rcases hdvd with ⟨q, hq⟩
    rw [QuotientAddGroup.eq]
    change -((k₁ : ℚ) / (n : ℚ)) + (k₂ : ℚ) / (n : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ)
    refine ⟨-q, ?_⟩
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn_pos.ne'
    have hq' : (k₁ : ℚ) - (k₂ : ℚ) = (n : ℚ) * (q : ℚ) := by exact_mod_cast hq
    change (-q : ℤ) • (1 : ℚ) = -((k₁ : ℚ) / (n : ℚ)) + (k₂ : ℚ) / (n : ℚ)
    rw [zsmul_eq_mul, mul_one]
    push_cast
    field_simp [hn0]
    linarith
  classical
  let φfun : H → QModZ := fun y => QuotientAddGroup.mk (((hrep y).choose : ℚ) / (n : ℚ))
  have hφ_eq : ∀ (y : H) (k : ℤ), k • x = y.1 →
      φfun y = QuotientAddGroup.mk ((k : ℚ) / (n : ℚ)) := fun y k hk =>
    hwell _ k ((hrep y).choose_spec.trans hk.symm)
  let φ : H →+ QModZ :=
    { toFun := φfun
      map_zero' := by
        rw [hφ_eq 0 0 (zero_zsmul x)]
        simp
      map_add' := fun a b => by
        rcases hrep a with ⟨ka, hka⟩
        rcases hrep b with ⟨kb, hkb⟩
        rw [hφ_eq a ka hka, hφ_eq b kb hkb]
        have hsum : (ka + kb) • x = (a + b).1 := by
          change (ka + kb) • x = a.1 + b.1
          rw [add_zsmul, hka, hkb]
        rw [hφ_eq (a + b) (ka + kb) hsum]
        rw [← QuotientAddGroup.mk_add]
        congr 1
        push_cast
        rw [add_div] }
  rcases extend_hom_qmodz_of_finite H φ with ⟨ψ, hψ⟩
  have h0 : ψ x = 0 := hx ψ
  have hval : ψ x = QuotientAddGroup.mk ((1 : ℚ) / (n : ℚ)) := by
    calc ψ x = φ ⟨x, AddSubgroup.mem_zmultiples x⟩ := hψ ⟨x, AddSubgroup.mem_zmultiples x⟩
      _ = QuotientAddGroup.mk (((1 : ℤ) : ℚ) / (n : ℚ)) :=
          hφ_eq ⟨x, AddSubgroup.mem_zmultiples x⟩ 1 (one_zsmul x)
      _ = QuotientAddGroup.mk ((1 : ℚ) / (n : ℚ)) := by simp
  rw [hval] at h0
  have hmem : (1 : ℚ) / (n : ℚ) ∈ AddSubgroup.zmultiples (1 : ℚ) :=
    (QuotientAddGroup.eq_zero_iff _).1 h0
  rcases hmem with ⟨q, hq⟩
  change q • (1 : ℚ) = (1 : ℚ) / (n : ℚ) at hq
  rw [zsmul_eq_mul, mul_one] at hq
  have hq_gt : (0 : ℚ) < (q : ℚ) := by
    rw [hq]
    exact div_pos one_pos (Nat.cast_pos.2 hn_pos)
  have hq_lt : (q : ℚ) < 1 := by
    rw [hq]
    exact (div_lt_one (Nat.cast_pos.2 hn_pos)).2 (by exact_mod_cast hn_gt1)
  have hqi_gt : (0 : ℤ) < q := by exact_mod_cast hq_gt
  have hqi_lt : q < (1 : ℤ) := by exact_mod_cast hq_lt
  omega

/-! ## Proof of Lemma 2.1 (`norm:number`) -/

/-- Proof of **Lemma 2.1 (`norm:number`)**: for an abelian extension `E'/E` of number fields
of exponent dividing `m > 0`, every `a^{m²}` is a global norm. -/
theorem proof_lemma_2_1_norm_number
    {E E' : Type u} [Field E] [Field E'] [NumberField E] [NumberField E']
    [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E']
    {m : ℕ} (D : NumberFieldNormInputs E E' m) (a : Eˣ) :
    a ^ (m ^ 2) ∈ normSubgroup E E' := by
  -- Step 1: a^m is everywhere locally a norm by local reciprocity ([CFT], Ch. I, Thm 1.1(b))
  have hloc : a ^ m ∈ (iInf D.localNorm : Subgroup Eˣ) := by
    rw [Subgroup.mem_iInf]
    intro v
    apply D.localReciprocity_ker_le v
    change D.localReciprocity v (a ^ m) = 1
    rw [map_pow]
    apply Subtype.ext
    change ((D.localReciprocity v a : D.B) ^ m) = 1
    exact D.hexp (D.localReciprocity v a : D.B)
  -- Step 2: [a^m] in the finite knot group has m • [a^m] = 0 via Tate's embedding into Hom(⋀² B, ℚ/ℤ)
  let LGrp : Subgroup Eˣ := iInf D.localNorm
  let NSub : Subgroup LGrp := (normSubgroup E E').subgroupOf LGrp
  let KGrp := LGrp ⧸ NSub
  let x : Additive KGrp := Additive.ofMul (QuotientGroup.mk ⟨a ^ m, hloc⟩)
  have hmx_zero : m • x = 0 := by
    refine eq_zero_of_forall_hom_qmodz_eq_zero (G := Additive KGrp) (m • x) fun χ => ?_
    have hkill_alt : m • (D.tateDualEmbed χ) = 0 := by
      ext v
      change m • (D.tateDualEmbed χ v) = 0
      have hv0 : m • v 0 = 0 := by
        change Additive.ofMul ((Additive.toMul (v 0)) ^ m) = 0
        rw [D.hexp (Additive.toMul (v 0))]
        rfl
      calc m • (D.tateDualEmbed χ v)
          = (m : ℤ) • (D.tateDualEmbed χ v) := (natCast_zsmul _ m).symm
        _ = D.tateDualEmbed χ (Function.update v 0 ((m : ℤ) • v 0)) := by
            rw [AlternatingMap.map_update_smul, Function.update_eq_self]
        _ = D.tateDualEmbed χ (Function.update v 0 0) := by
            rw [natCast_zsmul, hv0]
        _ = 0 := AlternatingMap.map_update_zero _ _ _
    have hkill_chi : m • χ = 0 := by
      apply D.tateDualEmbed_inj
      rw [map_nsmul, map_zero]
      exact hkill_alt
    have hχmx : (m • χ) x = 0 := by rw [hkill_chi]; rfl
    change χ (m • x) = 0
    rw [map_nsmul]
    exact hχmx
  -- Step 3: m • x = 0 in Additive KGrp means (a^m)^m = a^(m^2) ∈ normSubgroup E E'
  have hpow : (QuotientGroup.mk ⟨a ^ m, hloc⟩ : KGrp) ^ m = 1 := hmx_zero
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hpow
  change ((⟨a ^ m, hloc⟩ : LGrp) ^ m : Eˣ) ∈ normSubgroup E E' at hpow
  have heq : (((⟨a ^ m, hloc⟩ : LGrp) ^ m : LGrp) : Eˣ) = a ^ (m ^ 2) := by
    change (a ^ m) ^ m = a ^ (m ^ 2)
    rw [← pow_mul, sq]
  exact heq ▸ hpow

/-! ## Proof of Hensel's Lemma for Principal Units -/

/-- Binomial expansion `(u + δ)^d = u^d + d • u^(d-1) * δ + δ^2 * r` for `d ≥ 1`. -/
theorem pow_add_linear_quad {R : Type*} [CommRing R] (u δ : R) :
    ∀ d : ℕ, 0 < d → ∃ r : R,
      (u + δ) ^ d = u ^ d + (d : R) * u ^ (d - 1) * δ + δ ^ 2 * r := by
  intro d hd
  induction d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ k' =>
      rcases ih (Nat.succ_pos k') with ⟨r, hr⟩
      refine ⟨(k' + 1 : R) * u ^ k' + r * (u + δ), ?_⟩
      have hsub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
      rw [hsub] at hr
      rw [pow_succ, hr]
      push_cast
      ring

/-- Proof of **Hensel's Lemma for principal units in a complete DVR of residue char 0**:
for `q ∈ Rˣ` with `residue q = 1` and `d > 0`, there exists `c ∈ Rˣ` with `c^d = q`. -/
theorem proof_hensel_principal_unit_root
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [CharZero (IsLocalRing.ResidueField R)]
    {d : ℕ} (hd : 0 < d) (q : Rˣ) (hq : IsLocalRing.residue R (q : R) = 1) :
    ∃ c : Rˣ, c ^ d = q := by
  let I : Ideal R := IsLocalRing.maximalIdeal R
  -- Any element with residue ≠ 0 is a unit in the local ring R
  have isUnit_of_res_ne_zero : ∀ x : R, IsLocalRing.residue R x ≠ 0 → IsUnit x := by
    intro x hx
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    exact hx ((IsLocalRing.residue_eq_zero_iff x).2 hmem)
  have hd_unit : IsUnit (d : R) := by
    apply isUnit_of_res_ne_zero
    rw [map_natCast]
    exact Nat.cast_ne_zero.2 hd.ne'
  -- Newton iteration maintaining (u_n - 1 ∈ I) and (u_n^d - q ∈ I^(n+1))
  let State (n : ℕ) := { u : R // u - 1 ∈ I ∧ u ^ d - (q : R) ∈ I ^ (n + 1) }
  have hstep : ∀ (n : ℕ) (s : State n),
      ∃ s' : State (n + 1), s'.1 - s.1 ∈ I ^ (n + 1) := by
    intro n ⟨u, hu1, hue⟩
    have hu_res : IsLocalRing.residue R u = 1 := by
      have h0 : IsLocalRing.residue R (u - 1) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hu1
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0
    have hderiv_unit : IsUnit ((d : R) * u ^ (d - 1)) := by
      apply isUnit_of_res_ne_zero
      rw [map_mul, map_natCast, map_pow, hu_res, one_pow, mul_one]
      exact Nat.cast_ne_zero.2 hd.ne'
    rcases hderiv_unit with ⟨du, hdu⟩
    let δ : R := -(u ^ d - (q : R)) * (du⁻¹ : Rˣ)
    have hδ_mem : δ ∈ I ^ (n + 1) :=
      Ideal.mul_mem_right _ _ ((I ^ (n + 1)).neg_mem hue)
    have hδ_in_I : δ ∈ I := by
      have hle : I ^ (n + 1) ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero n)
      exact hle hδ_mem
    have hlin : (d : R) * u ^ (d - 1) * δ = -(u ^ d - (q : R)) := by
      dsimp only [δ]
      rw [← hdu]
      calc (du : R) * (-(u ^ d - (q : R)) * (du⁻¹ : Rˣ))
          = -(u ^ d - (q : R)) * ((du : R) * (du⁻¹ : Rˣ)) := by ring
        _ = -(u ^ d - (q : R)) * 1 := by rw [Units.mul_inv]
        _ = -(u ^ d - (q : R)) := mul_one _
    rcases pow_add_linear_quad u δ d hd with ⟨r, hr⟩
    have herr : (u + δ) ^ d - (q : R) ∈ I ^ (n + 2) := by
      have heq : (u + δ) ^ d - (q : R) = δ ^ 2 * r := by
        rw [hr, hlin]
        ring
      rw [heq]
      have hδ2 : δ ^ 2 ∈ I ^ (2 * (n + 1)) := by
        rw [sq, two_mul, pow_add]
        exact Ideal.mul_mem_mul hδ_mem hδ_mem
      have hle : I ^ (2 * (n + 1)) ≤ I ^ (n + 2) :=
        Ideal.pow_le_pow_right (by omega)
      exact Ideal.mul_mem_right r _ (hle hδ2)
    have hu'1 : (u + δ) - 1 ∈ I := by
      have : (u + δ) - 1 = (u - 1) + δ := by ring
      rw [this]
      exact Ideal.add_mem _ hu1 hδ_in_I
    refine ⟨⟨u + δ, hu'1, herr⟩, ?_⟩
    have : (u + δ) - u = δ := by ring
    rw [this]
    exact hδ_mem
  have hinit : State 0 := ⟨1, by rw [sub_self]; exact I.zero_mem, by
    rw [one_pow, pow_one]
    have hres : IsLocalRing.residue R (1 - (q : R)) = 0 := by
      rw [map_sub, map_one, hq, sub_self]
    exact (IsLocalRing.residue_eq_zero_iff _).1 hres⟩
  -- Build the sequence u : ℕ → R by recursion on n
  let seq : ∀ n : ℕ, State n := fun n => Nat.rec hinit (fun k sk => (hstep k sk).choose) n
  have hdiff_succ : ∀ k : ℕ, (seq (k + 1)).1 - (seq k).1 ∈ I ^ (k + 1) :=
    fun k => (hstep k (seq k)).choose_spec
  have hcoh : ∀ {m n : ℕ}, m ≤ n → (seq m).1 ≡ (seq n).1 [SMOD I ^ m • (⊤ : Submodule R R)] := by
    intro m n hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    induction hmn with
    | refl =>
      rw [sub_self]
      exact (I ^ m).zero_mem
    | @step k hmk ih =>
      have h1 : (seq m).1 - (seq (k + 1)).1 =
          ((seq m).1 - (seq k).1) - ((seq (k + 1)).1 - (seq k).1) := by ring
      rw [h1]
      have hle : I ^ (k + 1) ≤ I ^ m := Ideal.pow_le_pow_right (Nat.le_succ_of_le hmk)
      exact (I ^ m).sub_mem ih (hle (hdiff_succ k))
  rcases (inferInstance : IsPrecomplete I R).prec (f := fun n => (seq n).1) hcoh with ⟨c, hc⟩
  -- Show c^d = q using IsHausdorff (c^d - q ∈ I^n for all n)
  have hcd_eq : c ^ d = (q : R) := by
    apply sub_eq_zero.1
    have hall : ∀ n : ℕ, c ^ d - (q : R) ∈ I ^ n • (⊤ : Submodule R R) := by
      intro n
      rw [smul_eq_mul, Ideal.mul_top]
      have hcn : c - (seq n).1 ∈ I ^ n := by
        have h1 := (hc n).symm
        rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h1
        exact h1
      have hpow_diff : c ^ d - (seq n).1 ^ d ∈ I ^ n := by
        have hfac : c - (seq n).1 ∣ c ^ d - (seq n).1 ^ d := sub_dvd_pow_sub_pow c (seq n).1 d
        rcases hfac with ⟨t, ht⟩
        rw [ht]
        exact Ideal.mul_mem_right t _ hcn
      have htail : (seq n).1 ^ d - (q : R) ∈ I ^ n :=
        Ideal.pow_le_pow_right (Nat.le_succ n) (seq n).2.2
      have hsplit : c ^ d - (q : R) = (c ^ d - (seq n).1 ^ d) + ((seq n).1 ^ d - (q : R)) := by ring
      rw [hsplit]
      exact (I ^ n).add_mem hpow_diff htail
    exact IsHausdorff.haus' (I := I) (M := R) (c ^ d - (q : R)) fun n =>
      SModEq.sub_mem.2 (by rw [sub_zero]; exact hall n)
  have hc_unit : IsUnit c := by
    have h1 : c - (seq 1).1 ∈ I := by
      have h := (hc 1).symm
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, pow_one] at h
      exact h
    have hc1 : c - 1 ∈ I := by
      have : c - 1 = (c - (seq 1).1) + ((seq 1).1 - 1) := by ring
      rw [this]
      exact I.add_mem h1 (seq 1).2.1
    apply isUnit_of_res_ne_zero
    have h0 : IsLocalRing.residue R (c - 1) = 0 := (IsLocalRing.residue_eq_zero_iff _).2 hc1
    rw [map_sub, map_one, sub_eq_zero] at h0
    rw [h0]
    exact one_ne_zero
  rcases hc_unit with ⟨cu, rfl⟩
  exact ⟨cu, Units.ext (by simpa using hcd_eq)⟩

/-! ## Proof of Lemma 2.2 (`norm:local`) -/

/-- Proof of **Lemma 2.2 (`norm:local`)**: for a local abelian Galois extension `L_w/K_v` of
exponent dividing `m` and ramification index `e_v`, both `a^{m² e_v}` and `a^{m³}` are norms
over `K_v` for every unit `a ∈ R_vˣ`. -/
theorem proof_lemma_2_2_norm_local
    {m : ℕ} (D : LocalCurvePlaceData.{u} m) (a : D.Rvˣ) :
    (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 2 * D.e_v) ∈
        normSubgroup D.Kv D.Lw ∧
    (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 3) ∈
        normSubgroup D.Kv D.Lw := by
  -- Step 1: e_v ∣ m because inertia is cyclic of order e_v inside Gal(L_w/K_v) of exponent m
  have hev_dvd : D.e_v ∣ m := by
    rw [← D.inertiaGen_order]
    exact orderOf_dvd_of_pow_eq_one (D.hexp_loc D.inertiaGen)
  -- Step 2: Apply Lemma 2.1 to residue(a) in Eˣ to find ū ∈ E'ˣ with N_{E'/E}(ū) = ā^{m²}
  let resA : (IsLocalRing.ResidueField D.Rv)ˣ :=
    Units.map (IsLocalRing.residue D.Rv).toMonoidHom a
  have hres_norm : resA ^ (m ^ 2) ∈
      normSubgroup (IsLocalRing.ResidueField D.Rv) (IsLocalRing.ResidueField D.Ow) :=
    proof_lemma_2_1_norm_number D.residueInputs resA
  rcases hres_norm with ⟨uBar, huBar⟩
  -- Step 3: Lift ū ∈ E'ˣ to a unit u ∈ Owˣ
  rcases Ideal.Quotient.mk_surjective (uBar : IsLocalRing.ResidueField D.Ow) with ⟨u0, hu0⟩
  have hu0_unit : IsUnit u0 := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    intro hmem
    have h0 : IsLocalRing.residue D.Ow u0 = 0 := (IsLocalRing.residue_eq_zero_iff u0).2 hmem
    have h1 : (uBar : IsLocalRing.ResidueField D.Ow) = 0 := hu0.symm.trans h0
    exact uBar.ne_zero h1
  rcases hu0_unit with ⟨u, rfl⟩
  -- Step 4: q = a^{m² e_v} * (unitNorm u)⁻¹ ∈ Rvˣ is a principal unit (residue q = 1)
  let q : D.Rvˣ := a ^ (m ^ 2 * D.e_v) * (D.unitNorm u)⁻¹
  have hq_res : IsLocalRing.residue D.Rv (q : D.Rv) = 1 := by
    have hnorm_res : IsLocalRing.residue D.Rv (D.unitNorm u : D.Rv) =
        (IsLocalRing.residue D.Rv (a : D.Rv)) ^ (m ^ 2 * D.e_v) := by
      rw [D.unitNorm_residue u]
      have hu_eq : IsLocalRing.residue D.Ow (u : D.Ow) = (uBar : IsLocalRing.ResidueField D.Ow) := hu0
      rw [hu_eq]
      have hnorm_eq : Algebra.norm (IsLocalRing.ResidueField D.Rv)
          (uBar : IsLocalRing.ResidueField D.Ow) =
          (IsLocalRing.residue D.Rv (a : D.Rv)) ^ (m ^ 2) := by
        have h := congrArg Units.val huBar
        simpa [normUnitsHom, resA] using h
      rw [hnorm_eq, ← pow_mul]
    have hq_mul : (q : D.Rv) * (D.unitNorm u : D.Rv) = (a : D.Rv) ^ (m ^ 2 * D.e_v) := by
      dsimp only [q]
      rw [Units.val_mul, mul_assoc, Units.inv_mul, mul_one, Units.val_pow_eq_pow_val]
    have hres_mul := congrArg (IsLocalRing.residue D.Rv) hq_mul
    rw [map_mul, map_pow, hnorm_res] at hres_mul
    have hne : (IsLocalRing.residue D.Rv (a : D.Rv)) ^ (m ^ 2 * D.e_v) ≠ 0 := by
      apply pow_ne_zero
      exact (Units.map (IsLocalRing.residue D.Rv).toMonoidHom a).ne_zero
    exact mul_right_cancel₀ hne (hres_mul.trans (one_mul _).symm)
  -- Step 5: Apply Hensel's lemma with d = [Lw : Kv] > 0 to get c ∈ Rvˣ with c^d = q
  have hd_pos : 0 < Module.finrank D.Kv D.Lw := Module.finrank_pos
  rcases proof_hensel_principal_unit_root hd_pos q hq_res with ⟨c, hc⟩
  -- Step 6: Conclude a^{m² e_v} = N_{Lw/Kv}(c * u)
  have hfirst : (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 2 * D.e_v) ∈
      normSubgroup D.Kv D.Lw := by
    let cKv : D.Kvˣ := Units.map (algebraMap D.Rv D.Kv).toMonoidHom c
    let cLw : D.Lwˣ := Units.map (algebraMap D.Kv D.Lw).toMonoidHom cKv
    let uLw : D.Lwˣ := Units.map (algebraMap D.Ow D.Lw).toMonoidHom u
    refine ⟨cLw * uLw, ?_⟩
    rw [map_mul]
    have hc_norm : normUnitsHom D.Kv D.Lw cLw =
        Units.map (algebraMap D.Rv D.Kv).toMonoidHom q := by
      apply Units.ext
      change Algebra.norm D.Kv (algebraMap D.Kv D.Lw (cKv : D.Kv)) =
        algebraMap D.Rv D.Kv (q : D.Rv)
      rw [Algebra.norm_algebraMap]
      have hpow_c : (cKv : D.Kv) ^ Module.finrank D.Kv D.Lw = algebraMap D.Rv D.Kv (q : D.Rv) := by
        calc (cKv : D.Kv) ^ Module.finrank D.Kv D.Lw
            = algebraMap D.Rv D.Kv ((c : D.Rv) ^ Module.finrank D.Kv D.Lw) := by
                rw [map_pow]; rfl
          _ = algebraMap D.Rv D.Kv (q : D.Rv) := by rw [← Units.val_pow_eq_pow_val, hc]
      exact hpow_c
    rw [hc_norm, ← D.unitNorm_compat u, ← map_mul]
    have hqu : q * D.unitNorm u = a ^ (m ^ 2 * D.e_v) := by
      dsimp only [q]
      rw [mul_assoc, inv_mul_cancel, mul_one]
    rw [hqu, map_pow]
  -- Step 7: Raise to (m / e_v) to get a^{m³} ∈ normSubgroup
  refine ⟨hfirst, ?_⟩
  rcases hev_dvd with ⟨k, hk⟩
  have hpow3 : m ^ 3 = (m ^ 2 * D.e_v) * k := by
    calc m ^ 3 = m ^ 2 * m := by ring
      _ = m ^ 2 * (D.e_v * k) := congrArg (m ^ 2 * ·) hk
      _ = (m ^ 2 * D.e_v) * k := by ring
  rw [hpow3, pow_mul]
  exact Subgroup.pow_mem _ hfirst k

/-! ## Unconditional DVR Valuation Theory & Proof of Lemma 2.3 (`norm:vertical`) -/

/-- In a DVR `R` with uniformizer `ϖ`, the exponent `n` in `u * ϖ^n` is unique. -/
theorem dvr_unit_mul_pow_unique {R : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ)
    {u₁ u₂ : Rˣ} {n₁ n₂ : ℕ} (heq : (u₁ : R) * ϖ ^ n₁ = (u₂ : R) * ϖ ^ n₂) :
    n₁ = n₂ := by
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : ϖ ^ n₂ = ϖ ^ n₁ * ϖ ^ (n₂ - n₁) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    rw [hpow, ← mul_assoc, mul_comm (u₂ : R), mul_assoc] at heq
    have hcancel : (u₁ : R) = ϖ ^ (n₂ - n₁) * (u₂ : R) := by
      have h1 : (u₁ : R) * ϖ ^ n₁ = (ϖ ^ (n₂ - n₁) * (u₂ : R)) * ϖ ^ n₁ := by
        rw [heq]; ring
      exact mul_right_cancel₀ (pow_ne_zero n₁ hϖ_ne) h1
    have hdvd_u1 : ϖ ∣ (u₁ : R) := by
      have hpos : 0 < n₂ - n₁ := Nat.sub_pos_of_lt hlt
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, hk⟩
      rw [hcancel, hk, pow_succ']
      exact ⟨ϖ ^ k * (u₂ : R), by ring⟩
    exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd_u1 u₁.isUnit)
  · have hpow : ϖ ^ n₁ = ϖ ^ n₂ * ϖ ^ (n₁ - n₂) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
    rw [hpow, ← mul_assoc, mul_comm (u₁ : R), mul_assoc] at heq
    have hcancel : (u₂ : R) = ϖ ^ (n₁ - n₂) * (u₁ : R) := by
      have h1 : (u₂ : R) * ϖ ^ n₂ = (ϖ ^ (n₁ - n₂) * (u₁ : R)) * ϖ ^ n₂ := by
        rw [← heq]; ring
      exact mul_right_cancel₀ (pow_ne_zero n₂ hϖ_ne) h1
    have hdvd_u2 : ϖ ∣ (u₂ : R) := by
      have hpos : 0 < n₁ - n₂ := Nat.sub_pos_of_lt hgt
      rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos) with ⟨k, hk⟩
      rw [hcancel, hk, pow_succ']
      exact ⟨ϖ ^ k * (u₁ : R), by ring⟩
    exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd_u2 u₂.isUnit)

/-- Every element `x ∈ Kˣ` of the fraction field `K` of a DVR `R` with uniformizer `ϖ`
writes as `u * ϖ ^ k` with `u ∈ Rˣ` and `k : ℤ`. -/
theorem dvr_frac_rep {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) (x : Kˣ) :
    ∃ (k : ℤ) (u : Rˣ), (x : K) = algebraMap R K (u : R) * (algebraMap R K ϖ) ^ k := by
  rcases IsLocalization.mk'_surjective (nonZeroDivisors R) (x : K) with ⟨⟨a, b⟩, hab⟩
  dsimp only at hab
  have hb_ne : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hx0 : (x : K) = 0 := by rw [← hab, ha0, IsLocalization.mk'_zero]
    exact x.ne_zero hx0
  rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_ne hϖ with ⟨na, ua, hua⟩
  rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne hϖ with ⟨nb, ub, hub⟩
  have hϖK_ne : algebraMap R K ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  have hubK_ne : algebraMap R K (ub : R) ≠ 0 := fun h0 =>
    ub.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  refine ⟨(na : ℤ) - (nb : ℤ), ua * ub⁻¹, ?_⟩
  have hmul : algebraMap R K (b : R) * (x : K) = algebraMap R K a := by
    rw [← hab, mul_comm, IsLocalization.mk'_spec]
  rw [hua, hub, map_mul, map_mul, map_pow, map_pow] at hmul
  have hbK_ne : algebraMap R K (ub : R) * (algebraMap R K ϖ) ^ nb ≠ 0 :=
    mul_ne_zero hubK_ne (pow_ne_zero nb hϖK_ne)
  apply mul_left_cancel₀ hbK_ne
  rw [hmul, Units.val_mul, map_mul, zpow_sub₀ hϖK_ne, zpow_natCast, zpow_natCast]
  have hinv : algebraMap R K (ub : R) * algebraMap R K ((ub⁻¹ : Rˣ) : R) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  calc algebraMap R K (ua : R) * (algebraMap R K ϖ) ^ na
      = (algebraMap R K (ub : R) * algebraMap R K ((ub⁻¹ : Rˣ) : R)) *
          (algebraMap R K (ua : R) * (algebraMap R K ϖ) ^ na) := by rw [hinv, one_mul]
    _ = algebraMap R K (ub : R) * (algebraMap R K ϖ) ^ nb *
          (algebraMap R K (ua : R) * algebraMap R K ((ub⁻¹ : Rˣ) : R) *
            ((algebraMap R K ϖ) ^ na / (algebraMap R K ϖ) ^ nb)) := by
          field_simp [hϖK_ne]

/-- Uniqueness of the integer exponent `k` in `x = u * ϖ^k` in `Frac(R)`. -/
theorem dvr_frac_rep_unique {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    {k₁ k₂ : ℤ} {u₁ u₂ : Rˣ}
    (heq : algebraMap R K (u₁ : R) * (algebraMap R K ϖ) ^ k₁ =
      algebraMap R K (u₂ : R) * (algebraMap R K ϖ) ^ k₂) :
    k₁ = k₂ := by
  have hϖK_ne : algebraMap R K ϖ ≠ 0 := fun h0 =>
    hϖ.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
  let m : ℤ := max (-k₁) (-k₂)
  have h1 : 0 ≤ k₁ + m := by omega
  have h2 : 0 ≤ k₂ + m := by omega
  have hmul : algebraMap R K (u₁ : R) * (algebraMap R K ϖ) ^ (k₁ + m) =
      algebraMap R K (u₂ : R) * (algebraMap R K ϖ) ^ (k₂ + m) := by
    rw [zpow_add₀ hϖK_ne, zpow_add₀ hϖK_ne, ← mul_assoc, ← mul_assoc, heq]
  have hnat : algebraMap R K ((u₁ : R) * ϖ ^ (k₁ + m).toNat) =
      algebraMap R K ((u₂ : R) * ϖ ^ (k₂ + m).toNat) := by
    rw [map_mul, map_mul, map_pow, map_pow]
    have hc1 : (algebraMap R K ϖ) ^ (k₁ + m).toNat = (algebraMap R K ϖ) ^ (k₁ + m) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h1]
    have hc2 : (algebraMap R K ϖ) ^ (k₂ + m).toNat = (algebraMap R K ϖ) ^ (k₂ + m) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg h2]
    rw [hc1, hc2]
    exact hmul
  have hn_eq := dvr_unit_mul_pow_unique hϖ (IsFractionRing.injective R K hnat)
  omega

/-- The canonical discrete valuation `dvrVal : Additive Kˣ →+ ℤ` attached to a DVR `R ⊂ K`
with uniformizer `ϖ`. -/
noncomputable def dvrVal {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ) :
    Additive Kˣ →+ ℤ where
  toFun x := (dvr_frac_rep hϖ (Additive.toMul x)).choose
  map_zero' := by
    change (dvr_frac_rep hϖ (1 : Kˣ)).choose = 0
    rcases (dvr_frac_rep hϖ (1 : Kˣ)).choose_spec with ⟨u, hu⟩
    have h1 : (1 : K) = algebraMap R K ((1 : Rˣ) : R) * (algebraMap R K ϖ) ^ (0 : ℤ) := by simp
    exact dvr_frac_rep_unique hϖ (hu.symm.trans h1)
  map_add' x y := by
    have hϖK_ne : algebraMap R K ϖ ≠ 0 := fun h0 =>
      hϖ.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    let kx := (dvr_frac_rep hϖ (Additive.toMul x)).choose
    let ky := (dvr_frac_rep hϖ (Additive.toMul y)).choose
    let kxy := (dvr_frac_rep hϖ (Additive.toMul x * Additive.toMul y)).choose
    rcases (dvr_frac_rep hϖ (Additive.toMul x)).choose_spec with ⟨ux, hux⟩
    rcases (dvr_frac_rep hϖ (Additive.toMul y)).choose_spec with ⟨uy, huy⟩
    rcases (dvr_frac_rep hϖ (Additive.toMul x * Additive.toMul y)).choose_spec with ⟨uxy, huxy⟩
    change ((Additive.toMul x : Kˣ) : K) = algebraMap R K (ux : R) * (algebraMap R K ϖ) ^ kx at hux
    change ((Additive.toMul y : Kˣ) : K) = algebraMap R K (uy : R) * (algebraMap R K ϖ) ^ ky at huy
    change ((Additive.toMul x * Additive.toMul y : Kˣ) : K) =
      algebraMap R K (uxy : R) * (algebraMap R K ϖ) ^ kxy at huxy
    have hmul : algebraMap R K (uxy : R) * (algebraMap R K ϖ) ^ kxy =
      algebraMap R K ((ux * uy : Rˣ) : R) * (algebraMap R K ϖ) ^ (kx + ky) := by
      rw [← huxy, Units.val_mul, hux, huy, Units.val_mul, map_mul, zpow_add₀ hϖK_ne]
      ring
    exact dvr_frac_rep_unique hϖ hmul

theorem dvrVal_eq_of_rep {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (x : Kˣ) (k : ℤ) (u : Rˣ)
    (hx : (x : K) = algebraMap R K (u : R) * (algebraMap R K ϖ) ^ k) :
    dvrVal hϖ (Additive.ofMul x) = k := by
  rcases (dvr_frac_rep hϖ x).choose_spec with ⟨u', hu'⟩
  exact dvr_frac_rep_unique hϖ (hu'.symm.trans hx)

theorem dvrVal_add_min {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {ϖ : R} (hϖ : Irreducible ϖ)
    (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0) :
    min (dvrVal hϖ (Additive.ofMul x)) (dvrVal hϖ (Additive.ofMul y)) ≤
      dvrVal hϖ (Additive.ofMul (Units.mk0 ((x : K) + (y : K)) hxy)) := by
  have haux : ∀ (a b : Kˣ) (hab : (a : K) + (b : K) ≠ 0),
      dvrVal hϖ (Additive.ofMul a) ≤ dvrVal hϖ (Additive.ofMul b) →
      dvrVal hϖ (Additive.ofMul a) ≤
        dvrVal hϖ (Additive.ofMul (Units.mk0 ((a : K) + (b : K)) hab)) := by
    intro a b hab hle
    have hϖK_ne : algebraMap R K ϖ ≠ 0 := fun h0 =>
      hϖ.ne_zero (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
    let ka := dvrVal hϖ (Additive.ofMul a)
    let kb := dvrVal hϖ (Additive.ofMul b)
    rcases (dvr_frac_rep hϖ a).choose_spec with ⟨ua, hua⟩
    rcases (dvr_frac_rep hϖ b).choose_spec with ⟨ub, hub⟩
    have hdiff_nn : 0 ≤ kb - ka := by omega
    let r : R := (ua : R) + (ub : R) * ϖ ^ (kb - ka).toNat
    have hr_eq : (a : K) + (b : K) = algebraMap R K r * (algebraMap R K ϖ) ^ ka := by
      dsimp only [r]
      change (a : K) = algebraMap R K (ua : R) * (algebraMap R K ϖ) ^ ka at hua
      change (b : K) = algebraMap R K (ub : R) * (algebraMap R K ϖ) ^ kb at hub
      rw [hua, hub, map_add, map_mul, map_pow, add_mul, mul_assoc]
      congr 1
      rw [← zpow_natCast, Int.toNat_of_nonneg hdiff_nn, ← zpow_add₀ hϖK_ne, sub_add_cancel]
    have hr_ne : r ≠ 0 := by
      intro hr0
      rw [hr0, map_zero, zero_mul] at hr_eq
      exact hab hr_eq
    rcases IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr_ne hϖ with ⟨m, w, hw⟩
    have hrep : ((Units.mk0 ((a : K) + (b : K)) hab : Kˣ) : K) =
        algebraMap R K (w : R) * (algebraMap R K ϖ) ^ (ka + (m : ℤ)) := by
      change (a : K) + (b : K) = _
      rw [hr_eq, hw, map_mul, map_pow, zpow_add₀ hϖK_ne, zpow_natCast]
      ring
    rw [dvrVal_eq_of_rep hϖ _ (ka + (m : ℤ)) w hrep]
    omega
  rcases le_total (dvrVal hϖ (Additive.ofMul x)) (dvrVal hϖ (Additive.ofMul y)) with hle | hle
  · rw [min_eq_left hle]
    exact haux x y hxy hle
  · rw [min_eq_right hle]
    have hyx : (y : K) + (x : K) ≠ 0 := by rw [add_comm]; exact hxy
    have h1 := haux y x hyx hle
    have hmk : Units.mk0 ((y : K) + (x : K)) hyx = Units.mk0 ((x : K) + (y : K)) hxy :=
      Units.ext (add_comm (y : K) (x : K))
    rw [hmk] at h1
    exact h1

/-- Auxiliary: if `ν : Additive Kˣ →+ ℤ` sends `p ↦ 1` and primes `q ≠ p ↦ 0`, then for
every nonzero natural number `n`, `ν(n) = padicValNat p n`. -/
theorem valDown_nat_eq_padicValNat {K : Type u} [Field K] [CharZero K]
    (ν : Additive Kˣ →+ ℤ) (p : ℕ) (hp : p.Prime)
    (hself : ν (Additive.ofMul (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) = 1)
    (hother : ∀ (q : ℕ) (hq : q.Prime), q ≠ p →
      ν (Additive.ofMul (Units.mk0 (q : K) (Nat.cast_ne_zero.2 hq.ne_zero))) = 0) :
    ∀ (n : ℕ) (hn : n ≠ 0),
      ν (Additive.ofMul (Units.mk0 (n : K) (Nat.cast_ne_zero.2 hn))) =
        (padicValNat p n : ℤ) := by
  intro n
  refine @Nat.recOnPosPrimePosCoprime (fun n => ∀ hn : n ≠ 0,
      ν (Additive.ofMul (Units.mk0 (n : K) (Nat.cast_ne_zero.2 hn))) = (padicValNat p n : ℤ))
    ?_ ?_ ?_ ?_ n
  · intro q k hq _ hne
    have hq_ne : q ≠ 0 := hq.ne_zero
    have hpow_unit : Units.mk0 ((q ^ k : ℕ) : K) (Nat.cast_ne_zero.2 hne) =
        (Units.mk0 (q : K) (Nat.cast_ne_zero.2 hq_ne)) ^ k := by
      apply Units.ext
      simp
    rw [hpow_unit]
    change ν (k • Additive.ofMul (Units.mk0 (q : K) (Nat.cast_ne_zero.2 hq_ne))) = _
    rw [map_nsmul, nsmul_eq_mul]
    have _ : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.pow (a := q) k]
    by_cases hqp : q = p
    · subst hqp
      rw [hself, padicValNat.self hp.one_lt]
      simp
    · rw [hother q hq hqp, mul_zero]
      have hndvd : ¬ p ∣ q := fun hdvd =>
        hqp (((Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd).symm)
      rw [padicValNat.eq_zero_of_not_dvd hndvd]
      simp
  · intro h0; exact (h0 rfl).elim
  · intro _
    have h1 : Units.mk0 ((1 : ℕ) : K) (Nat.cast_ne_zero.2 one_ne_zero) = 1 := by
      apply Units.ext; simp
    rw [h1]
    change ν 0 = (padicValNat p 1 : ℤ)
    simp
  · intro a b ha hb _ iha ihb hab
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    have hmul_unit : Units.mk0 ((a * b : ℕ) : K) (Nat.cast_ne_zero.2 hab) =
        Units.mk0 (a : K) (Nat.cast_ne_zero.2 ha0) * Units.mk0 (b : K) (Nat.cast_ne_zero.2 hb0) := by
      apply Units.ext; simp
    rw [hmul_unit]
    change ν (Additive.ofMul (Units.mk0 (a : K) (Nat.cast_ne_zero.2 ha0)) +
      Additive.ofMul (Units.mk0 (b : K) (Nat.cast_ne_zero.2 hb0))) = _
    rw [map_add, iha ha0, ihb hb0]
    have _ : Fact p.Prime := ⟨hp⟩
    rw [padicValNat.mul ha0 hb0, Nat.cast_add]

/-- Proof of **Lemma 2.3 (`norm:vertical`)**: constructed directly from the spreading-out
DVR pair `(Rp, Sp)` with common uniformizer `p` (`e = 1`) and `Sp` integral over `Rp`.
Proves surjectivity, ultrametric inequality, `ν_p|_{ℚˣ} = padicValRat p`, and
`ν_p(N_{L/K} x) = [L : K] · w_p(x)` (hence `[L : K] ∣ ν_p(N_{L/K} x)`). -/
theorem proof_lemma_2_3_norm_vertical
    {K L : Type u} [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L]
    (D : VerticalSpreadingData K L) (p : ℕ) (hp : p.Prime) (hnot : p ∉ D.badPrimes) :
    ∃ ν : Additive Kˣ →+ ℤ,
      Function.Surjective ν ∧
      (∀ (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0),
        min (ν (Additive.ofMul x)) (ν (Additive.ofMul y)) ≤
          ν (Additive.ofMul (Units.mk0 ((x : K) + (y : K)) hxy))) ∧
      (∀ q : ℚˣ, ν (Additive.ofMul (Units.map (Rat.castHom K).toMonoidHom q)) =
        padicValRat p (q : ℚ)) ∧
      (∀ x ∈ normSubgroup K L, (Module.finrank K L : ℤ) ∣ ν (Additive.ofMul x)) := by
  let Rp := D.Rp p hp hnot
  let Sp := D.Sp p hp hnot
  have hϖ_down : Irreducible (p : Rp) := D.hp_unif_down p hp hnot
  have hϖ_up : Irreducible (p : Sp) := D.hp_unif_up p hp hnot
  let ν : Additive Kˣ →+ ℤ := dvrVal hϖ_down
  have hself : ν (Additive.ofMul (Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero))) = 1 := by
    refine dvrVal_eq_of_rep hϖ_down _ 1 1 ?_
    simp
  have hother : ∀ (q : ℕ) (hq : q.Prime), q ≠ p →
      ν (Additive.ofMul (Units.mk0 (q : K) (Nat.cast_ne_zero.2 hq.ne_zero))) = 0 := by
    intro q hq hne
    rcases D.hq_unit p hp hnot q hq hne with ⟨uq, huq⟩
    refine dvrVal_eq_of_rep hϖ_down _ 0 uq ?_
    change (q : K) = algebraMap Rp K (uq : Rp) * (algebraMap Rp K (p : Rp)) ^ (0 : ℤ)
    rw [huq, zpow_zero, mul_one, map_natCast]
  have hnat := valDown_nat_eq_padicValNat ν p hp hself hother
  have hneg1 : ν (Additive.ofMul (-1 : Kˣ)) = 0 := by
    have h2 : (2 : ℤ) * ν (Additive.ofMul (-1 : Kˣ)) = 0 := by
      have hsq : (-1 : Kˣ) * (-1 : Kˣ) = 1 := by simp
      have hadd : ν (Additive.ofMul (-1 : Kˣ)) + ν (Additive.ofMul (-1 : Kˣ)) = 0 := by
        rw [← map_add]
        change ν (Additive.ofMul ((-1 : Kˣ) * (-1 : Kˣ))) = 0
        rw [hsq]
        exact map_zero ν
      omega
    omega
  refine ⟨ν, ?_, dvrVal_add_min hϖ_down, ?_, ?_⟩
  · intro k
    let up : Kˣ := Units.mk0 (p : K) (Nat.cast_ne_zero.2 hp.ne_zero)
    refine ⟨k • Additive.ofMul up, ?_⟩
    rw [map_zsmul, hself, zsmul_eq_mul, mul_one, Int.cast_id]
  · intro q
    have hq_ne : (q : ℚ) ≠ 0 := q.ne_zero
    have hnum_ne : (q : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hq_ne)
    have hden_ne : (q : ℚ).den ≠ 0 := (q : ℚ).den_nz
    let uNum : Kˣ := Units.mk0 (((q : ℚ).num.natAbs : ℕ) : K) (Nat.cast_ne_zero.2 hnum_ne)
    let uDen : Kˣ := Units.mk0 (((q : ℚ).den : ℕ) : K) (Nat.cast_ne_zero.2 hden_ne)
    have hrat_eq : (q : ℚ) = ((q : ℚ).num : ℚ) / ((q : ℚ).den : ℚ) := (Rat.num_div_den (q : ℚ)).symm
    have hcast_eq : (Units.map (Rat.castHom K).toMonoidHom q : Kˣ) =
        (if 0 ≤ (q : ℚ).num then (1 : Kˣ) else (-1 : Kˣ)) * uNum * uDen⁻¹ := by
      apply Units.ext
      change ((q : ℚ) : K) = _
      by_cases hnn : 0 ≤ (q : ℚ).num
      · simp only [ite_eq_left hnn, Units.val_mul, one_mul, Units.val_inv_eq_inv_val]
        rw [hrat_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
        have hpos : ((q : ℚ).num.natAbs : ℤ) = (q : ℚ).num := Int.natAbs_of_nonneg hnn
        change (((q : ℚ).num : ℤ) : K) * (((q : ℚ).den : ℕ) : K)⁻¹ =
          (uNum : K) * (uDen : K)⁻¹
        dsimp only [uNum, uDen]
        simp only [Units.val_mk0]
        congr 1
        exact (Int.cast_natCast (q : ℚ).num.natAbs).symm.trans (congrArg Int.cast hpos) |>.symm
      · simp only [ite_eq_right hnn, Units.val_mul, Units.val_neg, neg_mul, one_mul,
          Units.val_inv_eq_inv_val]
        rw [hrat_eq, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
        have hneg : -((q : ℚ).num.natAbs : ℤ) = (q : ℚ).num := by omega
        change (((q : ℚ).num : ℤ) : K) * (((q : ℚ).den : ℕ) : K)⁻¹ =
          -((uNum : K) * (uDen : K)⁻¹)
        dsimp only [uNum, uDen]
        simp only [Units.val_mk0, ← neg_mul]
        congr 1
        calc (((q : ℚ).num : ℤ) : K)
            = ((-((q : ℚ).num.natAbs : ℤ) : ℤ) : K) := congrArg Int.cast hneg.symm
          _ = -(((q : ℚ).num.natAbs : ℕ) : K) := by rw [Int.cast_neg, Int.cast_natCast]
    rw [hcast_eq]
    have hsign0 : ν (Additive.ofMul (if 0 ≤ (q : ℚ).num then (1 : Kˣ) else (-1 : Kˣ))) = 0 := by
      split_ifs
      · exact map_zero ν
      · exact hneg1
    have hsplit : ν (Additive.ofMul
        ((if 0 ≤ (q : ℚ).num then (1 : Kˣ) else (-1 : Kˣ)) * uNum * uDen⁻¹)) =
        ν (Additive.ofMul (if 0 ≤ (q : ℚ).num then (1 : Kˣ) else (-1 : Kˣ))) +
          ν (Additive.ofMul uNum) - ν (Additive.ofMul uDen) := by
      change ν (Additive.ofMul (if 0 ≤ (q : ℚ).num then (1 : Kˣ) else (-1 : Kˣ)) +
          Additive.ofMul uNum + (-Additive.ofMul uDen)) = _
      rw [map_add, map_add, map_neg]
      ring
    rw [hsplit, hsign0, zero_add, hnat _ hnum_ne, hnat _ hden_ne]
    simp [padicValRat, padicValInt]
  · -- Prove ν(N_{L/K}(y)) = [L : K] * w_p(y) from DVR norm of integral units
    rintro _ ⟨y, rfl⟩
    rcases dvr_frac_rep hϖ_up y with ⟨k, u, hu⟩
    have hu_int : IsIntegral Rp (algebraMap Sp L (u : Sp)) :=
      ((D.hSp_integral p hp hnot).isIntegral (u : Sp)).map (IsScalarTower.toAlgHom Rp Sp L)
    have huinv_int : IsIntegral Rp (algebraMap Sp L ((u⁻¹ : Spˣ) : Sp)) :=
      ((D.hSp_integral p hp hnot).isIntegral ((u⁻¹ : Spˣ) : Sp)).map (IsScalarTower.toAlgHom Rp Sp L)
    have hnorm_u_int : IsIntegral Rp (Algebra.norm K (algebraMap Sp L (u : Sp))) :=
      Algebra.isIntegral_norm K hu_int
    have hnorm_uinv_int : IsIntegral Rp (Algebra.norm K (algebraMap Sp L ((u⁻¹ : Spˣ) : Sp))) :=
      Algebra.isIntegral_norm K huinv_int
    rcases (IsIntegrallyClosed.isIntegral_iff (R := Rp) (K := K)).1 hnorm_u_int with ⟨w, hw⟩
    rcases (IsIntegrallyClosed.isIntegral_iff (R := Rp) (K := K)).1 hnorm_uinv_int with ⟨w', hw'⟩
    have hww' : w * w' = 1 := by
      apply IsFractionRing.injective Rp K
      rw [map_mul, map_one, hw, hw', ← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    let wu : Rpˣ := ⟨w, w', hww', mul_comm w w' ▸ hww'⟩
    have hpK_ne : (p : K) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have hpL_ne : (p : L) ≠ 0 := by
      rw [← map_natCast (algebraMap K L)]
      exact (map_ne_zero (algebraMap K L)).2 hpK_ne
    have hnorm_p : Algebra.norm K ((p : L) ^ k) = (p : K) ^ ((Module.finrank K L : ℤ) * k) := by
      have hp_eq : (p : L) = algebraMap K L (p : K) := (map_natCast (algebraMap K L) p).symm
      rw [hp_eq]
      let pU : Kˣ := Units.mk0 (p : K) hpK_ne
      have hpow : (algebraMap K L (p : K)) ^ k =
          (((Units.map (algebraMap K L).toMonoidHom pU) ^ k : Lˣ) : L) := by
        rw [Units.val_zpow_eq_zpow_val]; rfl
      rw [hpow]
      change ((normUnitsHom K L ((Units.map (algebraMap K L).toMonoidHom pU) ^ k) : Kˣ) : K) = _
      rw [map_zpow, Units.val_zpow_eq_zpow_val]
      have h1 : ((normUnitsHom K L (Units.map (algebraMap K L).toMonoidHom pU) : Kˣ) : K) =
          (p : K) ^ Module.finrank K L := by
        change Algebra.norm K (algebraMap K L (p : K)) = _
        exact Algebra.norm_algebraMap (p : K)
      rw [h1, ← zpow_natCast, ← zpow_mul]
    have hrep_norm : ((normUnitsHom K L y : Kˣ) : K) =
        algebraMap Rp K (wu : Rp) * (algebraMap Rp K (p : Rp)) ^ ((Module.finrank K L : ℤ) * k) := by
      change Algebra.norm K (y : L) = _
      rw [hu, map_mul, map_natCast, map_natCast]
      have hwu : algebraMap Rp K (wu : Rp) = Algebra.norm K (algebraMap Sp L (u : Sp)) := hw
      rw [hwu, hnorm_p]
    refine ⟨k, ?_⟩
    exact dvrVal_eq_of_rep hϖ_down (normUnitsHom K L y) ((Module.finrank K L : ℤ) * k) wu hrep_norm

end DiscreteSelmer.Proofs
