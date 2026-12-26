/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Proofs.Section3Abelian

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 4 Torus & Hyperplane Proofs (`Lemma 4.1`, `Proposition 4.2`)

Proves:
* Finite-group 1-cohomology fundamentals: `|F| • x = 0` on `GroupH1 F A`,
  `AddGroup.FG A → Finite (GroupH1 F A)`, connecting homomorphism `δ : C^F →+ H¹(F, A)`
  and the required kernel-to-image inclusions at `H¹(F, A)` and `H¹(F, B)`;
* Cohomological criterion for the supplied equivariantly split valuation sequence
  (`H¹(R_v, T) ↪ H¹(K_v, T)` and `ker(val_*) = im(intToLoc)`) plus the Shapiro kernel
  criterion for the supplied finite-support divisor module `VPrimes →₀ M`;
* Orbit-sum decomposition of `(VPrimes →₀ M)^F` and finite generation of
  `B = (M ⊗ Div V)^F / div((M ⊗ Lˣ)^F)` from intermediate Picard groups `Pic(V/H)`;
* **Lemma 4.1 (`hi:constants`)**;
* **Proposition 4.2** incidence-variety dimension inequality & component pairing;
* Local integral lifting of torus differences, finiteness of `connect_AD.range`, constants
  reduction at `D`, and **Proposition 4.2 (`hi:special`)** over general
  hyperplane sections.
-/

/-! ## Finite-Group 1-Cohomology Fundamentals -/

/-- For a finite group `F`, `|F| • x = 0` for every class `x ∈ H¹(F, A)`. -/
theorem card_nsmul_eq_zero_groupH1 {F A : Type u} [Group F] [Fintype F]
    [AddCommGroup A] [DistribMulAction F A] (x : GroupH1 F A) :
    Fintype.card F • x = 0 := by
  refine QuotientAddGroup.induction_on x fun c => ?_
  change (QuotientAddGroup.mk (Fintype.card F • c) : GroupH1 F A) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨-(∑ h : F, c.1 h), fun g => ?_⟩
  change Fintype.card F • c.1 g = g • (-(∑ h : F, c.1 h)) - (-(∑ h : F, c.1 h))
  rw [smul_neg, sub_neg_eq_add, add_comm]
  have hreidx : (∑ h : F, c.1 h) = ∑ h : F, c.1 (g * h) :=
    (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl).symm
  have hcoc : (∑ h : F, c.1 (g * h)) = (∑ _h : F, c.1 g) + ∑ h : F, g • c.1 h := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun h _ => c.2 g h
  calc Fintype.card F • c.1 g
      = ∑ _h : F, c.1 g := by rw [Finset.sum_const, Finset.card_univ]
    _ = ((∑ _h : F, c.1 g) + ∑ h : F, g • c.1 h) + -(∑ h : F, g • c.1 h) := by abel
    _ = (∑ h : F, c.1 h) + -(g • ∑ h : F, c.1 h) := by
          rw [← hcoc, ← hreidx, Finset.smul_sum]

/-- Any finitely generated abelian group killed by `n > 0` is finite. -/
theorem finite_of_fg_of_nsmul_eq_zero {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    {n : ℕ} (hn : 0 < n) (hkill : ∀ x : G, n • x = 0) : Finite G := by
  have hquot : Finite (G ⧸ nsmulSubgroup G n) := finite_quotient_nsmul_of_fg hn
  let _ := hquot
  have hinj : Function.Injective (QuotientAddGroup.mk' (nsmulSubgroup G n)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rcases (QuotientAddGroup.eq_zero_iff _).1 hx with ⟨y, hy⟩
    rw [← hy, hkill y]
  exact Finite.of_injective _ hinj

/-- Any subgroup of a finitely generated abelian group `G` is finitely generated. -/
theorem addGroup_fg_subgroup {G : Type*} [AddCommGroup G] [AddGroup.FG G] (S : AddSubgroup G) :
    AddGroup.FG S := by
  let _ : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.2 inferInstance
  let _ : IsNoetherian ℤ G := isNoetherian_of_isNoetherianRing_of_finite ℤ G
  let Ssub : Submodule ℤ G := S.toIntSubmodule
  have hfg : Ssub.FG := IsNoetherian.noetherian Ssub
  have hfin : Module.Finite ℤ Ssub := Module.Finite.iff_fg.2 hfg
  have _ : AddGroup.FG Ssub := Module.Finite.iff_addGroup_fg.1 hfin
  let f : Ssub →+ S :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact AddGroup.fg_of_surjective (f := f) fun y => ⟨⟨y.1, y.2⟩, rfl⟩

/-- If `F` is finite and `A` is finitely generated, then `H¹(F, A)` is finite. -/
theorem groupH1_finite_of_fg {F A : Type u} [Group F] [Fintype F]
    [AddCommGroup A] [DistribMulAction F A] [AddGroup.FG A] :
    Finite (GroupH1 F A) := by
  let _ : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 inferInstance
  have _ : AddGroup.FG (F → A) := Module.Finite.iff_addGroup_fg.1 inferInstance
  have _ : AddGroup.FG (Cocycle1 F A) := addGroup_fg_subgroup (Cocycle1 F A)
  have _ : AddGroup.FG (GroupH1 F A) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective (Coboundary1 F A))
  exact finite_of_fg_of_nsmul_eq_zero Fintype.card_pos card_nsmul_eq_zero_groupH1

/-- Exactness of `0 → A → B → C → 0` on `H¹`: `ker(H¹(F, A) → H¹(F, B))` is a homomorphic
image of `C^F` (via the connecting homomorphism `δ : C^F →+ H¹(F, A)`), `δ` vanishes on
the image of `B^F → C^F`, and `ker(H¹(F, B) → H¹(F, C)) ≤ im(H¹(F, A) → H¹(F, B))`. -/
theorem groupH1_connecting_hom {F A B C : Type u} [Group F]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [DistribMulAction F A] [DistribMulAction F B] [DistribMulAction F C]
    (i : A →+ B) (hi_eqv : ∀ g a, i (g • a) = g • i a) (hi_inj : Function.Injective i)
    (p : B →+ C) (hp_eqv : ∀ g b, p (g • b) = g • p b) (hp_surj : Function.Surjective p)
    (hexact : ∀ b, p b = 0 ↔ ∃ a, i a = b) :
    ∃ δ : Invariants0 F C →+ GroupH1 F A,
      (∀ b : Invariants0 F B, δ (invariants0Map p hp_eqv b) = 0) ∧
      (∀ x : GroupH1 F A, groupH1Map i hi_eqv x = 0 → ∃ c : Invariants0 F C, δ c = x) ∧
      (∀ y : GroupH1 F B, groupH1Map p hp_eqv y = 0 → ∃ x : GroupH1 F A, groupH1Map i hi_eqv x = y) := by
  classical
  let liftB : C → B := fun c => (hp_surj c).choose
  have hliftB : ∀ c, p (liftB c) = c := fun c => (hp_surj c).choose_spec
  have hdiff_in_A : ∀ (c : Invariants0 F C) (g : F), ∃ a : A, i a = g • liftB c.1 - liftB c.1 := by
    intro c g
    apply (hexact _).1
    rw [map_sub, hp_eqv, hliftB, c.2 g, sub_self]
  let δcoc : Invariants0 F C → Cocycle1 F A := fun c =>
    ⟨fun g => (hdiff_in_A c g).choose, fun g h => by
      apply hi_inj
      rw [map_add, hi_eqv, (hdiff_in_A c (g * h)).choose_spec, (hdiff_in_A c g).choose_spec,
        (hdiff_in_A c h).choose_spec, smul_sub, mul_smul]
      abel⟩
  have hδ_indep : ∀ (c : Invariants0 F C) (b : B), p b = c.1 →
      ∀ (a : F → A) (ha : ∀ g, i (a g) = g • b - b),
      (QuotientAddGroup.mk (δcoc c) : GroupH1 F A) =
        QuotientAddGroup.mk ⟨a, fun g h => by
          apply hi_inj
          rw [map_add, hi_eqv, ha (g * h), ha g, ha h, smul_sub, mul_smul]
          abel⟩ := by
    intro c b hb a ha
    rw [QuotientAddGroup.eq]
    have hdiff : p (b - liftB c.1) = 0 := by rw [map_sub, hb, hliftB, sub_self]
    rcases (hexact _).1 hdiff with ⟨a₀, ha₀⟩
    refine ⟨a₀, fun g => ?_⟩
    apply hi_inj
    change i (-(δcoc c).1 g + a g) = i (g • a₀ - a₀)
    rw [map_add, map_neg, map_sub, hi_eqv, ha₀, (hdiff_in_A c g).choose_spec, ha g, smul_sub]
    abel
  let δ : Invariants0 F C →+ GroupH1 F A :=
    { toFun := fun c => QuotientAddGroup.mk (δcoc c)
      map_zero' := by
        rw [hδ_indep 0 0 (map_zero p) (fun _ => 0) (fun g => by rw [map_zero, smul_zero, sub_self])]
        rfl
      map_add' := fun c₁ c₂ => by
        rw [hδ_indep (c₁ + c₂) (liftB c₁.1 + liftB c₂.1)
          (by rw [map_add, hliftB, hliftB]; rfl)
          (fun g => (δcoc c₁).1 g + (δcoc c₂).1 g)
          (fun g => by
            rw [map_add, (hdiff_in_A c₁ g).choose_spec, (hdiff_in_A c₂ g).choose_spec, smul_add]
            abel)]
        rfl }
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro b
    change QuotientAddGroup.mk (δcoc (invariants0Map p hp_eqv b)) = 0
    rw [hδ_indep (invariants0Map p hp_eqv b) b.1 rfl (fun _ => 0)
      (fun g => by rw [map_zero, b.2 g, sub_self])]
    rfl
  · intro x hx
    refine QuotientAddGroup.induction_on x (fun c hc => ?_) hx
    have hcb : ∃ b : B, ∀ g : F, i (c.1 g) = g • b - b :=
      (QuotientAddGroup.eq_zero_iff _).1 hc
    rcases hcb with ⟨b, hb⟩
    have hpb_inv : p b ∈ Invariants0 F C := fun g => by
      have h0 : p (g • b - b) = 0 := by
        rw [← hb g]
        exact (hexact (i (c.1 g))).2 ⟨c.1 g, rfl⟩
      rw [map_sub, hp_eqv, sub_eq_zero] at h0
      exact h0
    refine ⟨⟨p b, hpb_inv⟩, ?_⟩
    exact hδ_indep ⟨p b, hpb_inv⟩ b rfl c.1 hb
  · intro y hy
    refine QuotientAddGroup.induction_on y (fun d hd => ?_) hy
    have hcb : ∃ c0 : C, ∀ g : F, p (d.1 g) = g • c0 - c0 :=
      (QuotientAddGroup.eq_zero_iff _).1 hd
    rcases hcb with ⟨c0, hc0⟩
    let b0 := liftB c0
    have hmem : ∀ g : F, ∃ a : A, i a = d.1 g - (g • b0 - b0) := fun g =>
      (hexact _).1 (by rw [map_sub, map_sub, hp_eqv, hliftB, hc0 g, sub_self])
    let aCoc : Cocycle1 F A :=
      ⟨fun g => (hmem g).choose, fun g h => by
        apply hi_inj
        rw [map_add, hi_eqv, (hmem (g * h)).choose_spec, (hmem g).choose_spec,
          (hmem h).choose_spec, d.2 g h, smul_sub, smul_sub, mul_smul]
        abel⟩
    refine ⟨QuotientAddGroup.mk aCoc, ?_⟩
    symm
    change (QuotientAddGroup.mk d : GroupH1 F B) = QuotientAddGroup.mk (cocycle1Map i hi_eqv aCoc)
    rw [QuotientAddGroup.eq]
    refine ⟨-b0, fun g => ?_⟩
    change -(d.1 g) + i (aCoc.1 g) = g • (-b0) - (-b0)
    rw [(hmem g).choose_spec, smul_neg]
    abel

/-! ## Split Exact Sequences & Shapiro Criterion for `VPrimes →₀ M` -/

/-- For an `H`-equivariantly split short exact sequence `0 → A → B → C → 0`:
1. `groupH1Map i : H¹(H, A) →+ H¹(H, B)` is injective;
2. `ker(groupH1Map p) = range(groupH1Map i)`. -/
theorem groupH1_split_exact {H A B C : Type u} [Group H]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [DistribMulAction H A] [DistribMulAction H B] [DistribMulAction H C]
    (i : A →+ B) (hi_eqv : ∀ (h : H) (a : A), i (h • a) = h • i a) (hi_inj : Function.Injective i)
    (p : B →+ C) (hp_eqv : ∀ (h : H) (b : B), p (h • b) = h • p b)
    (s : C →+ B) (hs_eqv : ∀ (h : H) (c : C), s (h • c) = h • s c)
    (hps : ∀ c : C, p (s c) = c)
    (hexact : ∀ b : B, p b = 0 ↔ ∃ a : A, i a = b) :
    Function.Injective (groupH1Map i hi_eqv) ∧
    ∀ y : GroupH1 H B, groupH1Map p hp_eqv y = 0 ↔ ∃ x : GroupH1 H A, groupH1Map i hi_eqv x = y := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine QuotientAddGroup.induction_on x (fun c hc => ?_) hx
    rcases (QuotientAddGroup.eq_zero_iff _).1 hc with ⟨b, hb⟩
    have hpb_inv : ∀ h : H, h • p b = p b := fun h => by
      have hbh : i (c.1 h) = h • b - b := hb h
      have h0 : p (h • b - b) = 0 := by
        rw [← hbh]
        exact (hexact (i (c.1 h))).2 ⟨c.1 h, rfl⟩
      rw [map_sub, hp_eqv, sub_eq_zero] at h0
      exact h0
    have hb'_ker : p (b - s (p b)) = 0 := by rw [map_sub, hps, sub_self]
    rcases (hexact _).1 hb'_ker with ⟨a, ha⟩
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨a, fun h => ?_⟩
    apply hi_inj
    have hbh : i (c.1 h) = h • b - b := hb h
    rw [map_sub, hi_eqv, ha, smul_sub, ← hs_eqv, hpb_inv h, hbh]
    abel
  · intro y
    constructor
    · intro hy
      refine QuotientAddGroup.induction_on y (fun d hd => ?_) hy
      rcases (QuotientAddGroup.eq_zero_iff _).1 hd with ⟨c0, hc0⟩
      let b0 := s c0
      have hmem : ∀ h : H, ∃ a : A, i a = d.1 h - (h • b0 - b0) := fun h => by
        have hch : p (d.1 h) = h • c0 - c0 := hc0 h
        exact (hexact _).1 (by rw [map_sub, map_sub, hp_eqv, hps, hch, sub_self])
      let aCoc : Cocycle1 H A :=
        ⟨fun h => (hmem h).choose, fun h₁ h₂ => by
          apply hi_inj
          rw [map_add, hi_eqv, (hmem (h₁ * h₂)).choose_spec, (hmem h₁).choose_spec,
            (hmem h₂).choose_spec, d.2 h₁ h₂, smul_sub, smul_sub, mul_smul]
          abel⟩
      refine ⟨QuotientAddGroup.mk aCoc, ?_⟩
      symm
      change (QuotientAddGroup.mk d : GroupH1 H B) = QuotientAddGroup.mk (cocycle1Map i hi_eqv aCoc)
      rw [QuotientAddGroup.eq]
      refine ⟨-b0, fun h => ?_⟩
      change -(d.1 h) + i (aCoc.1 h) = h • (-b0) - (-b0)
      rw [(hmem h).choose_spec, smul_neg]
      abel
    · rintro ⟨x, rfl⟩
      refine QuotientAddGroup.induction_on x fun c => ?_
      change (QuotientAddGroup.mk (cocycle1Map p hp_eqv (cocycle1Map i hi_eqv c)) : GroupH1 H C) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨0, fun h => ?_⟩
      change p (i (c.1 h)) = h • (0 : C) - 0
      rw [smul_zero, sub_zero]
      exact (hexact (i (c.1 h))).2 ⟨c.1 h, rfl⟩

/-- Local torus injectivity: `H¹(R_v, T) →+ H¹(K_v, T)` is injective at every place `v ∈ U^{(1)}`. -/
theorem torus_intToLoc_T_inj (D : TorusDivisorModuleData.{u}) (v : D.Divisors) :
    Function.Injective (D.intToLoc_T v) :=
  (groupH1_split_exact (D.i_RwLw v) (D.i_RwLw_eqv v) (D.i_RwLw_inj v)
    (D.val_Lw v) (D.val_Lw_eqv v) (D.split_Lw v) (D.split_Lw_eqv v)
    (D.val_split_Lw v) (D.exact_RwLwM v)).1

/-- Local integrality characterization: a local torus class in `H¹(K_v, T)` is integral at `v`
iff its valuation class in `H¹(F_w, M)` vanishes. -/
theorem torus_local_integral_iff_val_zero (D : TorusDivisorModuleData.{u}) (v : D.Divisors)
    (y : D.H1_Kv_T v) :
    (∃ z : D.H1_Rv_T v, D.intToLoc_T v z = y) ↔
      groupH1Map (D.val_Lw v) (D.val_Lw_eqv v) y = 0 :=
  ((groupH1_split_exact (D.i_RwLw v) (D.i_RwLw_eqv v) (D.i_RwLw_inj v)
    (D.val_Lw v) (D.val_Lw_eqv v) (D.split_Lw v) (D.split_Lw_eqv v)
    (D.val_split_Lw v) (D.exact_RwLwM v)).2 y).symm

/-- Helper: evaluation of `finsuppDiagSmul g f` at `Q`. -/
theorem finsuppDiagSmul_apply {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) (f : VPrimes →₀ M) (Q : VPrimes) :
    finsuppDiagSmul g f Q = g • f (g⁻¹ • Q) := rfl

theorem finsuppDiagSmul_zero {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) :
    finsuppDiagSmul g (0 : VPrimes →₀ M) = 0 := by
  ext P; simp [finsuppDiagSmul_apply]

theorem finsuppDiagSmul_add {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) (f₁ f₂ : VPrimes →₀ M) :
    finsuppDiagSmul g (f₁ + f₂) = finsuppDiagSmul g f₁ + finsuppDiagSmul g f₂ := by
  ext P; simp [finsuppDiagSmul_apply, smul_add]

theorem finsuppDiagSmul_neg {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) (f : VPrimes →₀ M) :
    finsuppDiagSmul g (-f) = -finsuppDiagSmul g f := by
  ext P; simp [finsuppDiagSmul_apply, smul_neg]

theorem finsuppDiagSmul_sum {F VPrimes M : Type u} {ι : Type*} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) (S : Finset ι) (t : ι → (VPrimes →₀ M)) :
    finsuppDiagSmul g (∑ q ∈ S, t q) = ∑ q ∈ S, finsuppDiagSmul g (t q) := by
  ext P
  rw [finsuppDiagSmul_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply, Finset.smul_sum]
  rfl

theorem finsuppDiagSmul_single {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g : F) (Q : VPrimes) (m : M) :
    finsuppDiagSmul g (Finsupp.single Q m) = Finsupp.single (g • Q) (g • m) := by
  classical
  ext P
  rw [finsuppDiagSmul_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : Q = g⁻¹ • P
  · have h' : g • Q = P := by rw [h, smul_inv_smul]
    simp [h]
  · have h' : g • Q ≠ P := fun he => h (by rw [← he, inv_smul_smul])
    simp [h, h']

/-- Shapiro kernel criterion on `M ⊗ Div(V) = VPrimes →₀ M`:
`t ∈ D.integralSubgroup` iff `t` maps to `0` in `H¹(F, VPrimes →₀ M)`. -/
theorem torus_integralSubgroup_iff_shapiro_ker (D : TorusDivisorModuleData.{u})
    (t : GroupH1 D.F D.M_L) :
    t ∈ D.integralSubgroup ↔
      @groupH1Map D.F D.M_L (D.VPrimes →₀ D.M) _ _ _ _ (finsuppDiagAction D.F D.VPrimes D.M)
        (D.i_PDiv.comp D.p_LP) (fun g a => by
          change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
          rw [D.p_LP_eqv, D.i_PDiv_eqv]) t = 0 := by
  classical
  let _ : DistribMulAction D.F (D.VPrimes →₀ D.M) := finsuppDiagAction D.F D.VPrimes D.M
  let divHom : D.M_L →+ (D.VPrimes →₀ D.M) := D.i_PDiv.comp D.p_LP
  have hdiv_eqv : ∀ (g : D.F) (a : D.M_L), divHom (g • a) = finsuppDiagSmul g (divHom a) :=
    fun g a => by
      change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
      rw [D.p_LP_eqv, D.i_PDiv_eqv]
  refine QuotientAddGroup.induction_on t fun c => ?_
  constructor
  · -- Local integrality at every v => Shapiro valuation vanishes at every v => coboundary in VPrimes →₀ M
    intro hint
    have hval0 : ∀ v : D.Divisors,
        ∃ m : D.M, ∀ h : MulAction.stabilizer D.F (D.primeAbove v),
          divHom (c.1 (h : D.F)) (D.primeAbove v) = (h : D.F) • m - m := by
      intro v
      have hv0 := (torus_local_integral_iff_val_zero D v (D.loc_T v (QuotientAddGroup.mk c))).1 (hint v)
      rcases (QuotientAddGroup.eq_zero_iff _).1 hv0 with ⟨m, hm⟩
      refine ⟨m, fun h => ?_⟩
      have hh := hm h
      change D.val_Lw v (D.loc_ML v (c.1 (h : D.F))) = (h : D.F) • m - m at hh
      rw [D.val_loc_compat v (c.1 (h : D.F))] at hh
      exact hh
    -- Finite set of active orbits appearing in the supports of divHom (c g)
    let activePrimes : Finset D.VPrimes :=
      Finset.univ.biUnion fun g : D.F => (divHom (c.1 g)).support
    let orbitOf : D.VPrimes → D.Divisors := fun Q => (D.orbit_unique Q).choose
    have horbit_mem : ∀ Q : D.VPrimes, ∃ g : D.F, g • D.primeAbove (orbitOf Q) = Q :=
      fun Q => (D.orbit_unique Q).choose_spec.1
    have horbit_eq : ∀ (v : D.Divisors) (g : D.F), orbitOf (g • D.primeAbove v) = v := by
      intro v g
      exact ((D.orbit_unique (g • D.primeAbove v)).choose_spec.2 v ⟨g, rfl⟩).symm
    let activeOrbits : Finset D.Divisors := activePrimes.image orbitOf
    let mOf : D.Divisors → D.M := fun v => if v ∈ activeOrbits then (hval0 v).choose else 0
    have hmOf_spec : ∀ (v : D.Divisors) (h : MulAction.stabilizer D.F (D.primeAbove v)),
        divHom (c.1 (h : D.F)) (D.primeAbove v) = (h : D.F) • mOf v - mOf v := by
      intro v h
      dsimp only [mOf]
      split_ifs with hv
      · exact (hval0 v).choose_spec h
      · rw [smul_zero, sub_zero]
        by_contra hne
        have hmemP : D.primeAbove v ∈ activePrimes :=
          Finset.mem_biUnion.2 ⟨(h : D.F), Finset.mem_univ _, Finsupp.mem_support_iff.2 hne⟩
        have hmemO : v ∈ activeOrbits := by
          have : orbitOf (D.primeAbove v) = v := by
            simpa using horbit_eq v 1
          exact this ▸ Finset.mem_image_of_mem orbitOf hmemP
        exact hv hmemO
    -- Define fFun Q := g₀ • mOf v - divHom (c g₀) Q where g₀ • primeAbove v = Q
    let fFun : D.VPrimes → D.M := fun Q =>
      let v := orbitOf Q
      let g₀ := (horbit_mem Q).choose
      g₀ • mOf v - divHom (c.1 g₀) Q
    have hfFun_indep : ∀ (v : D.Divisors) (g₀ : D.F),
        fFun (g₀ • D.primeAbove v) = g₀ • mOf v - divHom (c.1 g₀) (g₀ • D.primeAbove v) := by
      intro v g₀
      let Q := g₀ • D.primeAbove v
      have hv_eq : orbitOf Q = v := horbit_eq v g₀
      let g₁ := (horbit_mem Q).choose
      have hg₁ : g₁ • D.primeAbove v = Q := by
        have h := (horbit_mem Q).choose_spec
        change g₁ • D.primeAbove (orbitOf Q) = Q at h
        rw [hv_eq] at h
        exact h
      have hstab : g₀⁻¹ * g₁ ∈ MulAction.stabilizer D.F (D.primeAbove v) := by
        change (g₀⁻¹ * g₁) • D.primeAbove v = D.primeAbove v
        rw [mul_smul, hg₁]
        exact inv_smul_smul g₀ (D.primeAbove v)
      let h : MulAction.stabilizer D.F (D.primeAbove v) := ⟨g₀⁻¹ * g₁, hstab⟩
      have hg₁_eq : g₁ = g₀ * (h : D.F) := by
        change g₁ = g₀ * (g₀⁻¹ * g₁)
        rw [mul_inv_cancel_left]
      have hcoc : divHom (c.1 g₁) Q =
          divHom (c.1 g₀) Q + g₀ • divHom (c.1 (h : D.F)) (D.primeAbove v) := by
        rw [hg₁_eq, c.2 g₀ (h : D.F), map_add, hdiv_eqv]
        change divHom (c.1 g₀) Q + finsuppDiagSmul g₀ (divHom (c.1 (h : D.F))) Q = _
        rw [finsuppDiagSmul_apply]
        have hinv : g₀⁻¹ • Q = D.primeAbove v := inv_smul_smul g₀ (D.primeAbove v)
        rw [hinv]
      change g₁ • mOf (orbitOf Q) - divHom (c.1 g₁) Q = g₀ • mOf v - divHom (c.1 g₀) Q
      rw [hv_eq, hcoc, hmOf_spec v h, smul_sub, hg₁_eq, mul_smul]
      abel
    have hf_supp : (Function.support fFun).Finite := by
      let S : Finset D.VPrimes :=
        activeOrbits.biUnion fun v => Finset.univ.image fun g : D.F => g • D.primeAbove v
      refine S.finite_toSet.subset fun Q hQ => ?_
      change fFun Q ≠ 0 at hQ
      let v := orbitOf Q
      rcases horbit_mem Q with ⟨g₀, hg₀⟩
      have hv_act : v ∈ activeOrbits := by
        by_contra hnot
        have hval : fFun Q = 0 := by
          rw [← hg₀, hfFun_indep v g₀]
          have hm0 : mOf v = 0 := by simp [mOf, hnot]
          have hc0 : divHom (c.1 g₀) (g₀ • D.primeAbove v) = 0 := by
            by_contra hne
            have hmemP : g₀ • D.primeAbove v ∈ activePrimes :=
              Finset.mem_biUnion.2 ⟨g₀, Finset.mem_univ _, Finsupp.mem_support_iff.2 hne⟩
            have hmemO : v ∈ activeOrbits :=
              horbit_eq v g₀ ▸ Finset.mem_image_of_mem orbitOf hmemP
            exact hnot hmemO
          rw [hm0, smul_zero, hc0, sub_self]
        exact hQ hval
      exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨v, hv_act, Finset.mem_image.2 ⟨g₀, Finset.mem_univ _, hg₀⟩⟩)
    let f : D.VPrimes →₀ D.M := Finsupp.ofSupportFinite fFun hf_supp
    change (QuotientAddGroup.mk (cocycle1Map divHom hdiv_eqv c) : GroupH1 D.F (D.VPrimes →₀ D.M)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨f, fun g => ?_⟩
    ext Q
    change divHom (c.1 g) Q = finsuppDiagSmul g f Q - f Q
    rw [finsuppDiagSmul_apply]
    change divHom (c.1 g) Q = g • fFun (g⁻¹ • Q) - fFun Q
    let v := orbitOf Q
    rcases horbit_mem Q with ⟨g₀, hg₀⟩
    have hinvQ : g⁻¹ • Q = (g⁻¹ * g₀) • D.primeAbove v := by rw [← hg₀, mul_smul]
    rw [hinvQ, hfFun_indep v (g⁻¹ * g₀), ← hg₀, hfFun_indep v g₀, smul_sub, ← mul_smul,
      mul_inv_cancel_left]
    have hcoc : divHom (c.1 g₀) (g₀ • D.primeAbove v) =
        divHom (c.1 g) (g₀ • D.primeAbove v) +
        g • divHom (c.1 (g⁻¹ * g₀)) ((g⁻¹ * g₀) • D.primeAbove v) := by
      have hg0 : g₀ = g * (g⁻¹ * g₀) := (mul_inv_cancel_left g g₀).symm
      have h1 : divHom (c.1 g₀) = divHom (c.1 g) + finsuppDiagSmul g (divHom (c.1 (g⁻¹ * g₀))) := by
        conv_lhs => rw [hg0, c.2 g (g⁻¹ * g₀)]
        rw [map_add, hdiv_eqv]
      rw [h1, Finsupp.add_apply, finsuppDiagSmul_apply, ← mul_smul]
    rw [hcoc]
    abel
  · -- Coboundary in VPrimes →₀ M => local valuation vanishes at every v => locally integral
    intro h0 v
    rw [torus_local_integral_iff_val_zero D v]
    rcases (QuotientAddGroup.eq_zero_iff _).1 h0 with ⟨f, hf⟩
    change (QuotientAddGroup.mk _ : GroupH1 (MulAction.stabilizer D.F (D.primeAbove v)) D.M) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨f (D.primeAbove v), fun h => ?_⟩
    change D.val_Lw v (D.loc_ML v (c.1 (h : D.F))) = (h : D.F) • f (D.primeAbove v) - f (D.primeAbove v)
    rw [D.val_loc_compat v (c.1 (h : D.F))]
    have hfh := congrArg (fun x : D.VPrimes →₀ D.M => x (D.primeAbove v)) (hf (h : D.F))
    change divHom (c.1 (h : D.F)) (D.primeAbove v) =
      finsuppDiagSmul (h : D.F) f (D.primeAbove v) - f (D.primeAbove v) at hfh
    rw [finsuppDiagSmul_apply] at hfh
    have hstab : (h : D.F)⁻¹ • D.primeAbove v = D.primeAbove v := by
      have h1 : (h : D.F) • D.primeAbove v = D.primeAbove v := h.2
      calc (h : D.F)⁻¹ • D.primeAbove v = (h : D.F)⁻¹ • ((h : D.F) • D.primeAbove v) := by rw [h1]
        _ = D.primeAbove v := inv_smul_smul (h : D.F) _
    rw [hstab] at hfh
    exact hfh

/-! ## Orbit-Sum Decomposition & Finite Generation of `B` -/

/-- Sum of an `H`-invariant element of `VPrimes →₀ M` over a transversal of `F / H`
produces an `F`-invariant element. -/
noncomputable def cosetSumFinsupp {F VPrimes M : Type u} [Group F] [Fintype F]
    [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M]
    (H : Subgroup F) (f : VPrimes →₀ M) : VPrimes →₀ M := by
  classical
  let _ : Finite (F ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (F ⧸ H) := Fintype.ofFinite (F ⧸ H)
  exact ∑ q : F ⧸ H, finsuppDiagSmul (Quotient.out q) f

theorem finsuppDiagSmul_mul {F VPrimes M : Type u} [Group F] [MulAction F VPrimes]
    [AddCommGroup M] [DistribMulAction F M] (g₁ g₂ : F) (f : VPrimes →₀ M) :
    finsuppDiagSmul (g₁ * g₂) f = finsuppDiagSmul g₁ (finsuppDiagSmul g₂ f) := by
  ext P
  rw [finsuppDiagSmul_apply, finsuppDiagSmul_apply, finsuppDiagSmul_apply, mul_smul, mul_inv_rev,
    mul_smul]

theorem cosetSumFinsupp_inv {F VPrimes M : Type u} [Group F] [Fintype F]
    [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M]
    (H : Subgroup F) (f : VPrimes →₀ M)
    (hf : ∀ h : H, finsuppDiagSmul (h : F) f = f) (g : F) :
    finsuppDiagSmul g (cosetSumFinsupp H f) = cosetSumFinsupp H f := by
  classical
  let _ : Finite (F ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (F ⧸ H) := Fintype.ofFinite (F ⧸ H)
  change finsuppDiagSmul g (∑ q : F ⧸ H, finsuppDiagSmul (Quotient.out q) f) =
    ∑ q : F ⧸ H, finsuppDiagSmul (Quotient.out q) f
  rw [finsuppDiagSmul_sum]
  let e : (F ⧸ H) ≃ (F ⧸ H) := MulAction.toPerm g
  refine Fintype.sum_equiv e _ _ fun q => ?_
  have hrel : QuotientGroup.mk (g * Quotient.out q) = (e q : F ⧸ H) := by
    change QuotientGroup.mk (g * Quotient.out q) = g • q
    conv_rhs => rw [← Quotient.out_eq q]
    rfl
  have hrel' : QuotientGroup.mk (Quotient.out (e q)) = QuotientGroup.mk (g * Quotient.out q) :=
    (Quotient.out_eq (e q)).trans hrel.symm
  have hmemH : (Quotient.out (e q))⁻¹ * (g * Quotient.out q) ∈ H :=
    (QuotientGroup.eq).1 hrel'
  let h : H := ⟨(Quotient.out (e q))⁻¹ * (g * Quotient.out q), hmemH⟩
  have hmul : g * Quotient.out q = Quotient.out (e q) * (h : F) := by
    change g * Quotient.out q = Quotient.out (e q) * ((Quotient.out (e q))⁻¹ * (g * Quotient.out q))
    rw [mul_inv_cancel_left]
  rw [← finsuppDiagSmul_mul, hmul, finsuppDiagSmul_mul, hf h]

theorem cosetSumFinsupp_single_apply_of_mem {F VPrimes M : Type u} [Group F] [Fintype F]
    [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M]
    (Q : VPrimes) (m : M) (hm : ∀ h : MulAction.stabilizer F Q, (h : F) • m = m)
    (g : F) :
    cosetSumFinsupp (MulAction.stabilizer F Q) (Finsupp.single Q m) (g • Q) = g • m := by
  classical
  let H := MulAction.stabilizer F Q
  let _ : Finite (F ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (F ⧸ H) := Fintype.ofFinite (F ⧸ H)
  change (∑ q : F ⧸ H, finsuppDiagSmul (Quotient.out q) (Finsupp.single Q m)) (g • Q) = g • m
  rw [Finsupp.finsetSum_apply]
  have hterm : ∀ q : F ⧸ H,
      finsuppDiagSmul (Quotient.out q) (Finsupp.single Q m) (g • Q) =
        if (Quotient.out q) • Q = g • Q then (Quotient.out q) • m else 0 := fun q => by
    rw [finsuppDiagSmul_single, Finsupp.single_apply]
  simp_rw [hterm]
  let q₀ : F ⧸ H := QuotientGroup.mk g
  rw [Finset.sum_eq_single q₀]
  · have hq₀ : (Quotient.out q₀)⁻¹ * g ∈ H := (QuotientGroup.eq).1 (Quotient.out_eq q₀)
    let h : H := ⟨(Quotient.out q₀)⁻¹ * g, hq₀⟩
    have hmul : g = Quotient.out q₀ * (h : F) := (mul_inv_cancel_left _ _).symm
    have hactQ : (Quotient.out q₀) • Q = g • Q := by
      conv_rhs => rw [hmul, mul_smul]
      have hQ : (h : F) • Q = Q := h.2
      rw [hQ]
    rw [ite_eq_left hactQ, hmul, mul_smul, hm h]
  · intro q _ hqne
    rw [ite_eq_right]
    intro hqP
    apply hqne
    have hmem : (Quotient.out q)⁻¹ * g ∈ H := by
      change ((Quotient.out q)⁻¹ * g) • Q = Q
      rw [mul_smul, ← hqP, inv_smul_smul]
    exact (Quotient.out_eq q).symm.trans ((QuotientGroup.eq).2 hmem)
  · intro hn; exact (hn (Finset.mem_univ q₀)).elim

theorem cosetSumFinsupp_single_apply_of_notMem {F VPrimes M : Type u} [Group F] [Fintype F]
    [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M]
    (Q : VPrimes) (m : M) (P : VPrimes) (hnot : ¬ ∃ g : F, g • Q = P) :
    cosetSumFinsupp (MulAction.stabilizer F Q) (Finsupp.single Q m) P = 0 := by
  classical
  let H := MulAction.stabilizer F Q
  let _ : Finite (F ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
  let _ : Fintype (F ⧸ H) := Fintype.ofFinite (F ⧸ H)
  change (∑ q : F ⧸ H, finsuppDiagSmul (Quotient.out q) (Finsupp.single Q m)) P = 0
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [finsuppDiagSmul_single, Finsupp.single_apply, ite_eq_right]
  exact fun hqP => hnot ⟨Quotient.out q, hqP⟩

/-- Finite generation of `B = (VPrimes →₀ M)^F ⧸ div((M_L)^F)` directly from
orbit-sum decomposition and the finitely generated intermediate Picard groups `Pic_H H`. -/
theorem torus_B_fg (D : TorusDivisorModuleData.{u}) :
    let _ : DistribMulAction D.F (D.VPrimes →₀ D.M) := finsuppDiagAction D.F D.VPrimes D.M
    let divMap : Invariants0 D.F D.M_L →+ Invariants0 D.F (D.VPrimes →₀ D.M) :=
      invariants0Map (D.i_PDiv.comp D.p_LP) fun g a => by
        change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
        rw [D.p_LP_eqv, D.i_PDiv_eqv]
    AddGroup.FG (Invariants0 D.F (D.VPrimes →₀ D.M) ⧸ divMap.range) := by
  classical
  let _ : DistribMulAction D.F (D.VPrimes →₀ D.M) := finsuppDiagAction D.F D.VPrimes D.M
  let divMap : Invariants0 D.F D.M_L →+ Invariants0 D.F (D.VPrimes →₀ D.M) :=
    invariants0Map (D.i_PDiv.comp D.p_LP) fun g a => by
      change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
      rw [D.p_LP_eqv, D.i_PDiv_eqv]
  let B := Invariants0 D.F (D.VPrimes →₀ D.M) ⧸ divMap.range
  have hsmul_zsmul : ∀ (g : D.F) (k : ℤ) (m : D.M), g • (k • m) = k • (g • m) := fun g k m => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih => rw [add_zsmul, one_zsmul, smul_add, ih, add_zsmul, one_zsmul]
    | pred n ih => rw [sub_zsmul, one_zsmul, sub_eq_add_neg, smul_add, smul_neg, ih,
        add_zsmul, neg_one_zsmul]
  -- Step 1: For any H ≤ F and m ∈ M^H, build the homomorphism (D.divH_to_Pic H).range →+ B
  have hMapHM : ∀ (H : Subgroup D.F) (m : Invariants0 H D.M),
      ∃ ψ : (D.divH_to_Pic H).range →+ B,
        ∀ d : D.Div_H H,
          have hinv_f : ∀ h : H, finsuppDiagSmul (h : D.F)
              ((D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)) =
              (D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1) := fun h => by
            ext P
            rw [finsuppDiagSmul_apply]
            change (h : D.F) • ((D.pullback_H H d) ((h : D.F)⁻¹ • P) • m.1) =
              (D.pullback_H H d P) • m.1
            have hinvP := congrArg (fun x : D.VPrimes →₀ ℤ => x P) (D.pullback_H_inv H d h)
            change (D.pullback_H H d) ((h : D.F)⁻¹ • P) = D.pullback_H H d P at hinvP
            rw [hinvP, hsmul_zsmul]
            have hm_eq : (h : D.F) • m.1 = m.1 := m.2 h
            rw [hm_eq]
          ψ ⟨D.divH_to_Pic H d, ⟨d, rfl⟩⟩ =
            QuotientAddGroup.mk
              ⟨cosetSumFinsupp H ((D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)),
                cosetSumFinsupp_inv H _ hinv_f⟩ := by
    intro H m
    have hinv_f : ∀ (d : D.Div_H H) (h : H),
        finsuppDiagSmul (h : D.F)
          ((D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)) =
          (D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1) := fun d h => by
      ext P
      rw [finsuppDiagSmul_apply]
      change (h : D.F) • ((D.pullback_H H d) ((h : D.F)⁻¹ • P) • m.1) = (D.pullback_H H d P) • m.1
      have hinvP := congrArg (fun x : D.VPrimes →₀ ℤ => x P) (D.pullback_H_inv H d h)
      change (D.pullback_H H d) ((h : D.F)⁻¹ • P) = D.pullback_H H d P at hinvP
      rw [hinvP, hsmul_zsmul]
      have hm_eq : (h : D.F) • m.1 = m.1 := m.2 h
      rw [hm_eq]
    let rawMap : D.Div_H H →+ B :=
      { toFun := fun d => QuotientAddGroup.mk
          ⟨cosetSumFinsupp H ((D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)),
            cosetSumFinsupp_inv H _ (hinv_f d)⟩
        map_zero' := by
          change QuotientAddGroup.mk _ = 0
          have h0 : cosetSumFinsupp H ((D.pullback_H H 0).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)) = 0 := by
            dsimp only [cosetSumFinsupp]
            rw [map_zero, Finsupp.mapRange_zero]
            exact Finset.sum_eq_zero fun q _ => finsuppDiagSmul_zero (Quotient.out q)
          rw [show (⟨cosetSumFinsupp H ((D.pullback_H H 0).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)),
              cosetSumFinsupp_inv H _ (hinv_f 0)⟩ : Invariants0 D.F (D.VPrimes →₀ D.M)) = 0 from Subtype.ext h0]
          rfl
        map_add' := fun d₁ d₂ => by
          rw [← QuotientAddGroup.mk_add]
          congr 1
          apply Subtype.ext
          change cosetSumFinsupp H ((D.pullback_H H (d₁ + d₂)).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)) =
            cosetSumFinsupp H ((D.pullback_H H d₁).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)) +
            cosetSumFinsupp H ((D.pullback_H H d₂).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1))
          have hadd_mr : (D.pullback_H H (d₁ + d₂)).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1) =
              (D.pullback_H H d₁).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1) +
              (D.pullback_H H d₂).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1) := by
            ext P
            simp [map_add, add_zsmul]
          rw [hadd_mr]
          dsimp only [cosetSumFinsupp]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => finsuppDiagSmul_add (Quotient.out q) _ _ }
    -- rawMap vanishes on ker(divH_to_Pic H) via principalLift_H + transversal sum in M_L
    have hker_le : (D.divH_to_Pic H).ker ≤ rawMap.ker := by
      intro d hd
      rcases D.principalLift_H H d hd m with ⟨x, hx⟩
      let _ : Finite (D.F ⧸ H) := Finite.of_surjective _ QuotientGroup.mk_surjective
      let _ : Fintype (D.F ⧸ H) := Fintype.ofFinite (D.F ⧸ H)
      let xSum : D.M_L := ∑ q : D.F ⧸ H, (Quotient.out q : D.F) • x.1
      have hxSum_inv : ∀ g : D.F, g • xSum = xSum := by
        intro g
        dsimp only [xSum]
        rw [Finset.smul_sum]
        let e : (D.F ⧸ H) ≃ (D.F ⧸ H) := MulAction.toPerm g
        refine Fintype.sum_equiv e _ _ fun q => ?_
        have hrel : QuotientGroup.mk (g * Quotient.out q) = (e q : D.F ⧸ H) := by
          change QuotientGroup.mk (g * Quotient.out q) = g • q
          conv_rhs => rw [← Quotient.out_eq q]
          rfl
        have hrel' : QuotientGroup.mk (Quotient.out (e q)) = QuotientGroup.mk (g * Quotient.out q) :=
          (Quotient.out_eq (e q)).trans hrel.symm
        let h : H := ⟨(Quotient.out (e q))⁻¹ * (g * Quotient.out q), (QuotientGroup.eq).1 hrel'⟩
        have hmul : g * Quotient.out q = Quotient.out (e q) * (h : D.F) :=
          (mul_inv_cancel_left _ _).symm
        have hx_h : (h : D.F) • x.1 = x.1 := x.2 h
        rw [← mul_smul, hmul, mul_smul, hx_h]
      change QuotientAddGroup.mk _ = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨⟨xSum, hxSum_inv⟩, ?_⟩
      apply Subtype.ext
      change D.i_PDiv (D.p_LP xSum) =
        cosetSumFinsupp H ((D.pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1))
      dsimp only [xSum, cosetSumFinsupp]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [D.p_LP_eqv, D.i_PDiv_eqv, hx]
    let ψ : (D.divH_to_Pic H).range →+ B :=
      (QuotientAddGroup.lift (D.divH_to_Pic H).ker rawMap hker_le).comp
        (QuotientAddGroup.quotientKerEquivRange (D.divH_to_Pic H)).symm.toAddMonoidHom
    refine ⟨ψ, fun d => ?_⟩
    change QuotientAddGroup.lift _ rawMap hker_le
      ((QuotientAddGroup.quotientKerEquivRange (D.divH_to_Pic H)).symm ⟨D.divH_to_Pic H d, ⟨d, rfl⟩⟩) = _
    have hq : (QuotientAddGroup.quotientKerEquivRange (D.divH_to_Pic H)).symm
        ⟨D.divH_to_Pic H d, ⟨d, rfl⟩⟩ = QuotientAddGroup.mk d := by
      apply (QuotientAddGroup.quotientKerEquivRange (D.divH_to_Pic H)).injective
      rw [AddEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  -- Step 2: Finite generating set of M^H for each H ≤ F, hence finite index set Σ H, S_H
  have hSubFin : Finite (Subgroup D.F) :=
    Finite.of_injective (fun H : Subgroup D.F => (H : Set D.F)) SetLike.coe_injective
  let _ : Fintype (Subgroup D.F) := Fintype.ofFinite (Subgroup D.F)
  have hMH_fg : ∀ H : Subgroup D.F, ∃ S : Finset (Invariants0 H D.M),
      AddSubgroup.closure (S : Set (Invariants0 H D.M)) = ⊤ := fun H => by
    have hfg : AddGroup.FG (Invariants0 H D.M) := addGroup_fg_subgroup (Invariants0 H D.M)
    rcases AddGroup.fg_iff.1 hfg with ⟨S, hS, hSfin⟩
    exact ⟨hSfin.toFinset, by simpa using hS⟩
  let genSet : ∀ H : Subgroup D.F, Finset (Invariants0 H D.M) := fun H => (hMH_fg H).choose
  let Idx := Σ H : Subgroup D.F, { m : Invariants0 H D.M // m ∈ genSet H }
  let _ : Fintype Idx := inferInstance
  let fam : Idx → Type u := fun p => (D.divH_to_Pic p.1).range
  let _ : ∀ p : Idx, AddCommGroup (fam p) := fun _ => inferInstance
  have hfam_fg : ∀ p : Idx, AddGroup.FG (fam p) := fun p => addGroup_fg_subgroup (D.divH_to_Pic p.1).range
  let _ : ∀ p : Idx, Module.Finite ℤ (fam p) :=
    fun p => Module.Finite.iff_addGroup_fg.2 (hfam_fg p)
  have _ : AddGroup.FG (∀ p : Idx, fam p) := Module.Finite.iff_addGroup_fg.1 inferInstance
  let sumMap : (∀ p : Idx, fam p) →+ B :=
    { toFun := fun f => ∑ p : Idx, (hMapHM p.1 p.2.1).choose (f p)
      map_zero' := by simp
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => map_add _ (f p) (g p) }
  -- Step 3: Prove sumMap is surjective via orbit-sum induction on x.1.support.card
  refine AddGroup.fg_of_surjective (f := sumMap) ?_
  have horbit_in_range : ∀ (Q : D.VPrimes) (m : Invariants0 (MulAction.stabilizer D.F Q) D.M),
      have hinv : ∀ h : MulAction.stabilizer D.F Q,
          finsuppDiagSmul (h : D.F) (Finsupp.single Q m.1) = Finsupp.single Q m.1 := fun h => by
        have hm_eq : (h : D.F) • m.1 = m.1 := m.2 h
        rw [finsuppDiagSmul_single, h.2, hm_eq]
      (QuotientAddGroup.mk
        ⟨cosetSumFinsupp (MulAction.stabilizer D.F Q) (Finsupp.single Q m.1),
          cosetSumFinsupp_inv _ _ hinv⟩ : B) ∈ sumMap.range := by
    intro Q m
    let H := MulAction.stabilizer D.F Q
    rcases D.pullback_single Q with ⟨dQ, hdQ⟩
    have hmr_single : ∀ (n : Invariants0 H D.M),
        (D.pullback_H H dQ).mapRange (fun k : ℤ => k • n.1) (zero_zsmul n.1) =
          Finsupp.single Q n.1 := fun n => by
      rw [hdQ]
      ext P
      simp [Finsupp.single_apply]
    have hm_cl : m ∈ AddSubgroup.closure (genSet H : Set (Invariants0 H D.M)) :=
      (hMH_fg H).choose_spec.symm ▸ trivial
    refine AddSubgroup.closure_induction
      (p := fun (n : Invariants0 H D.M) _ =>
        have hinv : ∀ h : H,
            finsuppDiagSmul (h : D.F) (Finsupp.single Q n.1) = Finsupp.single Q n.1 := fun h => by
          have hn_eq : (h : D.F) • n.1 = n.1 := n.2 h
          rw [finsuppDiagSmul_single, h.2, hn_eq]
        (QuotientAddGroup.mk
          ⟨cosetSumFinsupp H (Finsupp.single Q n.1),
            cosetSumFinsupp_inv _ _ hinv⟩ : B) ∈ sumMap.range)
      ?_ ?_ ?_ ?_ hm_cl
    · intro n hn
      let p₀ : Idx := ⟨H, ⟨n, hn⟩⟩
      refine ⟨fun p => if hp : p = p₀ then hp ▸ ⟨D.divH_to_Pic H dQ, ⟨dQ, rfl⟩⟩ else 0, ?_⟩
      change ∑ p : Idx, (hMapHM p.1 p.2.1).choose _ = _
      rw [Finset.sum_eq_single p₀]
      · rw [dite_eq_left rfl]
        have hspec := (hMapHM H n).choose_spec dQ
        change (hMapHM H n).choose ⟨D.divH_to_Pic H dQ, ⟨dQ, rfl⟩⟩ = _
        rw [hspec]
        congr 1
        apply Subtype.ext
        change cosetSumFinsupp H ((D.pullback_H H dQ).mapRange (fun k : ℤ => k • n.1) (zero_zsmul n.1)) =
          cosetSumFinsupp H (Finsupp.single Q n.1)
        rw [hmr_single n]
      · intro p _ hp
        simp [hp]
      · intro h; exact (h (Finset.mem_univ p₀)).elim
    · have h0 : cosetSumFinsupp H (Finsupp.single Q (0 : D.M)) = 0 := by
        dsimp only [cosetSumFinsupp]
        rw [Finsupp.single_zero]
        exact Finset.sum_eq_zero fun q _ => finsuppDiagSmul_zero (Quotient.out q)
      change (QuotientAddGroup.mk
        ⟨cosetSumFinsupp H (Finsupp.single Q (0 : D.M)), _⟩ : B) ∈ sumMap.range
      have hsub0 : (⟨cosetSumFinsupp H (Finsupp.single Q (0 : D.M)),
          cosetSumFinsupp_inv _ _ (fun h => by rw [finsuppDiagSmul_single, h.2, smul_zero])⟩ :
          Invariants0 D.F (D.VPrimes →₀ D.M)) = 0 := Subtype.ext h0
      convert sumMap.range.zero_mem using 1
      change QuotientAddGroup.mk _ = QuotientAddGroup.mk 0
      exact congrArg QuotientAddGroup.mk (Subtype.ext h0)
    · intro a b _ _ ha hb
      have hadd := sumMap.range.add_mem ha hb
      have heq : cosetSumFinsupp H (Finsupp.single Q (a.1 + b.1)) =
          cosetSumFinsupp H (Finsupp.single Q a.1) + cosetSumFinsupp H (Finsupp.single Q b.1) := by
        rw [Finsupp.single_add]
        dsimp only [cosetSumFinsupp]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => finsuppDiagSmul_add (Quotient.out q) _ _
      convert hadd using 1
      rw [← QuotientAddGroup.mk_add]
      congr 1
      exact Subtype.ext heq
    · intro a _ ha
      have hneg := sumMap.range.neg_mem ha
      have heq : cosetSumFinsupp H (Finsupp.single Q (-a.1)) =
          -(cosetSumFinsupp H (Finsupp.single Q a.1)) := by
        rw [Finsupp.single_neg]
        dsimp only [cosetSumFinsupp]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun q _ => finsuppDiagSmul_neg (Quotient.out q) _
      convert hneg using 1
      rw [← QuotientAddGroup.mk_neg]
      congr 1
      exact Subtype.ext heq
  -- Strong induction on x.1.support.card
  intro b
  refine QuotientAddGroup.induction_on b fun x => ?_
  change QuotientAddGroup.mk x ∈ sumMap.range
  have hind : ∀ n : ℕ, ∀ y : Invariants0 D.F (D.VPrimes →₀ D.M),
      y.1.support.card ≤ n → (QuotientAddGroup.mk y : B) ∈ sumMap.range := by
    intro n
    induction n with
    | zero =>
      intro y hy
      have hsupp : y.1.support = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hy)
      have hy0 : y = 0 := Subtype.ext (Finsupp.support_eq_empty.1 hsupp)
      rw [hy0]
      exact sumMap.range.zero_mem
    | succ k ih =>
      intro y hy
      by_cases hne : y.1.support.Nonempty
      · rcases hne with ⟨Q, hQ⟩
        let H := MulAction.stabilizer D.F Q
        have hm_inv : ∀ h : H, (h : D.F) • y.1 Q = y.1 Q := fun h => by
          have hyh := congrArg (fun f : D.VPrimes →₀ D.M => f Q) (y.2 (h : D.F))
          change finsuppDiagSmul (h : D.F) y.1 Q = y.1 Q at hyh
          rw [finsuppDiagSmul_apply] at hyh
          have hinvQ : (h : D.F)⁻¹ • Q = Q := by
            calc (h : D.F)⁻¹ • Q = (h : D.F)⁻¹ • ((h : D.F) • Q) := by rw [h.2]
              _ = Q := inv_smul_smul (h : D.F) Q
          rw [hinvQ] at hyh
          exact hyh
        let m : Invariants0 H D.M := ⟨y.1 Q, hm_inv⟩
        have hinv_s : ∀ h : H, finsuppDiagSmul (h : D.F) (Finsupp.single Q m.1) =
            Finsupp.single Q m.1 := fun h => by
          have hm_eq : (h : D.F) • m.1 = m.1 := m.2 h
          rw [finsuppDiagSmul_single, h.2, hm_eq]
        let orb : Invariants0 D.F (D.VPrimes →₀ D.M) :=
          ⟨cosetSumFinsupp H (Finsupp.single Q m.1), cosetSumFinsupp_inv H _ hinv_s⟩
        let rem : Invariants0 D.F (D.VPrimes →₀ D.M) := y - orb
        have hsub : rem.1.support ⊆ y.1.support.erase Q := by
          intro P hP
          have hremP : rem.1 P ≠ 0 := Finsupp.mem_support_iff.1 hP
          change y.1 P - cosetSumFinsupp H (Finsupp.single Q m.1) P ≠ 0 at hremP
          have hnot_orb : ¬ ∃ g : D.F, g • Q = P := by
            rintro ⟨g, rfl⟩
            rw [cosetSumFinsupp_single_apply_of_mem Q m.1 hm_inv g] at hremP
            have hact := congrArg (fun f : D.VPrimes →₀ D.M => f (g • Q)) (y.2 g)
            change finsuppDiagSmul g y.1 (g • Q) = y.1 (g • Q) at hact
            rw [finsuppDiagSmul_apply, inv_smul_smul] at hact
            exact hremP (sub_eq_zero.2 hact.symm)
          rw [cosetSumFinsupp_single_apply_of_notMem Q m.1 P hnot_orb, sub_zero] at hremP
          refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 hremP⟩
          intro hPQ
          exact hnot_orb ⟨1, by rw [one_smul, hPQ]⟩
        have hcard_lt : rem.1.support.card ≤ k := by
          have h1 : rem.1.support.card ≤ (y.1.support.erase Q).card := Finset.card_le_card hsub
          have h2 : (y.1.support.erase Q).card = y.1.support.card - 1 := Finset.card_erase_of_mem hQ
          have h3 : 1 ≤ y.1.support.card := Finset.one_le_card.2 ⟨Q, hQ⟩
          omega
        have hrem_mem := ih rem hcard_lt
        have horb_mem := horbit_in_range Q m
        have hsum_eq : y = rem + orb := (sub_add_cancel y orb).symm
        rw [hsum_eq, QuotientAddGroup.mk_add]
        exact sumMap.range.add_mem hrem_mem horb_mem
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hy0 : y = 0 := Subtype.ext (Finsupp.support_eq_empty.1 hne)
        rw [hy0]
        exact sumMap.range.zero_mem
  exact hind x.1.support.card x le_rfl

/-! ## Proof of Lemma 4.1 (`hi:constants`) -/

/-- Proof of **Lemma 4.1 (`hi:constants`)**:
1. `ker(H¹(F, M ⊗ lˣ) → H¹(F, M ⊗ Lˣ))` is finite;
2. Its image is contained in `I_U(T)` (`D.constantsToGeneric.range ≤ D.integralSubgroup`);
3. Its image has finite index in `I_U(T)`. -/
theorem proof_lemma_4_1_hi_constants (D : TorusDivisorModuleData.{u}) :
    Finite D.constantsToGeneric.ker ∧
    D.constantsToGeneric.range ≤ D.integralSubgroup ∧
    Finite (D.integralSubgroup ⧸
      (D.constantsToGeneric.range.addSubgroupOf D.integralSubgroup)) := by
  let _ : DistribMulAction D.F (D.VPrimes →₀ D.M) := finsuppDiagAction D.F D.VPrimes D.M
  let i_lE_H1 := groupH1Map D.i_lE D.i_lE_eqv
  let p_EEl_H1 := groupH1Map D.p_EEl D.p_EEl_eqv
  let i_EL_H1 := groupH1Map D.i_EL D.i_EL_eqv
  let p_LP_H1 := groupH1Map D.p_LP D.p_LP_eqv
  let i_PDiv_H1 := groupH1Map D.i_PDiv D.i_PDiv_eqv
  have hcomp_eq : D.constantsToGeneric = i_EL_H1.comp i_lE_H1 := by
    apply AddMonoidHom.ext
    intro x
    refine QuotientAddGroup.induction_on x fun _ => rfl
  rcases groupH1_connecting_hom D.i_lE D.i_lE_eqv D.i_lE_inj D.p_EEl D.p_EEl_eqv D.p_EEl_surj
    D.exact_lEEl with ⟨δ_El, _, hker_lE, hker_EEl⟩
  rcases groupH1_connecting_hom D.i_EL D.i_EL_eqv D.i_EL_inj D.p_LP D.p_LP_eqv D.p_LP_surj
    D.exact_ELP with ⟨δ_P, hδP_zero, hker_EL, hker_LP⟩
  rcases groupH1_connecting_hom D.i_PDiv D.i_PDiv_eqv D.i_PDiv_inj D.p_DivPic D.p_DivPic_eqv
    D.p_DivPic_surj D.exact_PDivPic with ⟨δ_Pic, _, hker_PDiv, _⟩
  -- Step 1: ker(H¹(F, M_l) → H¹(F, M_E)) is finite
  have hker_lE_fin : Finite i_lE_H1.ker := by
    have _ : AddGroup.FG (Invariants0 D.F D.M_El) :=
      addGroup_fg_subgroup (Invariants0 D.F D.M_El)
    have _ : AddGroup.FG δ_El.range :=
      AddGroup.fg_of_surjective δ_El.rangeRestrict_surjective
    have hδ_range_fin : Finite δ_El.range :=
      finite_of_fg_of_nsmul_eq_zero Fintype.card_pos fun x =>
        Subtype.ext (card_nsmul_eq_zero_groupH1 x.1)
    let _ := hδ_range_fin
    exact Finite.of_injective
      (fun x : i_lE_H1.ker => (⟨x.1, hker_lE x.1 x.2⟩ : δ_El.range))
      fun a b h => Subtype.ext (congrArg (fun z : δ_El.range => z.1) h)
  -- Step 2: B = (VPrimes →₀ M)^F ⧸ div((M_L)^F) is finitely generated (via torus_B_fg)
  let divMap : Invariants0 D.F D.M_L →+ Invariants0 D.F (D.VPrimes →₀ D.M) :=
    invariants0Map (D.i_PDiv.comp D.p_LP) fun g a => by
      change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
      rw [D.p_LP_eqv, D.i_PDiv_eqv]
  let B := Invariants0 D.F (D.VPrimes →₀ D.M) ⧸ divMap.range
  have hB_fg : AddGroup.FG B := torus_B_fg D
  -- Step 3: ker(H¹(F, M_E) → H¹(F, M_L)) is finite
  have hker_EL_fin : Finite i_EL_H1.ker := by
    let i_P_inv : Invariants0 D.F D.M_P →+ Invariants0 D.F (D.VPrimes →₀ D.M) :=
      invariants0Map D.i_PDiv D.i_PDiv_eqv
    let toB : Invariants0 D.F D.M_P →+ B :=
      (QuotientAddGroup.mk' divMap.range).comp i_P_inv
    have htoB_ker_le : toB.ker ≤ δ_P.ker := by
      intro x hx
      have hmem : i_P_inv x ∈ divMap.range := (QuotientAddGroup.eq_zero_iff _).1 hx
      rcases hmem with ⟨y, hy⟩
      have hxy : invariants0Map D.p_LP D.p_LP_eqv y = x := by
        apply Subtype.ext
        apply D.i_PDiv_inj
        exact congrArg Subtype.val hy
      rw [← hxy]
      exact hδP_zero y
    let B_sub : AddSubgroup B := toB.range
    have _ : AddGroup.FG B_sub := addGroup_fg_subgroup B_sub
    let lift_δ : (Invariants0 D.F D.M_P ⧸ toB.ker) →+ GroupH1 D.F D.M_E :=
      QuotientAddGroup.lift toB.ker δ_P htoB_ker_le
    let e_sub : B_sub ≃+ (Invariants0 D.F D.M_P ⧸ toB.ker) :=
      (QuotientAddGroup.quotientKerEquivRange toB).symm
    let ψ : B_sub →+ GroupH1 D.F D.M_E := lift_δ.comp e_sub.toAddMonoidHom
    have _ : AddGroup.FG ψ.range :=
      AddGroup.fg_of_surjective ψ.rangeRestrict_surjective
    have hψ_range_fin : Finite ψ.range :=
      finite_of_fg_of_nsmul_eq_zero Fintype.card_pos fun x =>
        Subtype.ext (card_nsmul_eq_zero_groupH1 x.1)
    let _ := hψ_range_fin
    refine Finite.of_injective
      (fun x : i_EL_H1.ker => (⟨x.1, ?_⟩ : ψ.range))
      fun a b h => Subtype.ext (congrArg (fun z : ψ.range => z.1) h)
    rcases hker_EL x.1 x.2 with ⟨c, hc⟩
    refine ⟨⟨toB c, ⟨c, rfl⟩⟩, ?_⟩
    change lift_δ (e_sub ⟨toB c, ⟨c, rfl⟩⟩) = x.1
    have he : e_sub ⟨toB c, ⟨c, rfl⟩⟩ = QuotientAddGroup.mk c := by
      apply (QuotientAddGroup.quotientKerEquivRange toB).injective
      rw [AddEquiv.apply_symm_apply]
      rfl
    rw [he]
    exact hc
  have hker_total : Finite D.constantsToGeneric.ker := by
    let restrictMap : D.constantsToGeneric.ker →+ i_EL_H1.ker :=
      { toFun := fun x => ⟨i_lE_H1 x.1, by
          change i_EL_H1 (i_lE_H1 x.1) = 0
          rw [← AddMonoidHom.comp_apply, ← hcomp_eq]
          exact x.2⟩
        map_zero' := Subtype.ext (map_zero i_lE_H1)
        map_add' := fun a b => Subtype.ext (map_add i_lE_H1 a.1 b.1) }
    have hker_r : Finite restrictMap.ker := by
      let _ := hker_lE_fin
      exact Finite.of_injective
        (fun x : restrictMap.ker => (⟨x.1.1, congrArg Subtype.val x.2⟩ : i_lE_H1.ker))
        fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : i_lE_H1.ker => z.1) h))
    let _ := hker_EL_fin
    have hrange_r : Finite restrictMap.range := Subtype.finite
    exact finite_of_finite_ker_of_finite_range restrictMap hker_r hrange_r
  -- Step 4: ker(H¹(F, M_P) → H¹(F, VPrimes →₀ M)) is finite
  have hker_PDiv_fin : Finite i_PDiv_H1.ker := by
    have _ : AddGroup.FG (Invariants0 D.F D.M_Pic) :=
      addGroup_fg_subgroup (Invariants0 D.F D.M_Pic)
    have _ : AddGroup.FG δ_Pic.range :=
      AddGroup.fg_of_surjective δ_Pic.rangeRestrict_surjective
    have hδ_range_fin : Finite δ_Pic.range :=
      finite_of_fg_of_nsmul_eq_zero Fintype.card_pos fun x =>
        Subtype.ext (card_nsmul_eq_zero_groupH1 x.1)
    let _ := hδ_range_fin
    exact Finite.of_injective
      (fun x : i_PDiv_H1.ker => (⟨x.1, hker_PDiv x.1 x.2⟩ : δ_Pic.range))
      fun a b h => Subtype.ext (congrArg (fun z : δ_Pic.range => z.1) h)
  have hH1_El_fin : Finite (GroupH1 D.F D.M_El) := groupH1_finite_of_fg
  -- Step 5: Image of constantsToGeneric lies inside D.integralSubgroup (via Shapiro criterion)
  have hrange_le_int : D.constantsToGeneric.range ≤ D.integralSubgroup := by
    rintro _ ⟨c, rfl⟩
    rw [torus_integralSubgroup_iff_shapiro_ker D]
    refine QuotientAddGroup.induction_on c fun d => ?_
    change (QuotientAddGroup.mk (cocycle1Map (D.i_PDiv.comp D.p_LP) _
      (cocycle1Map (D.i_EL.comp D.i_lE) _ d)) : GroupH1 D.F (D.VPrimes →₀ D.M)) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨0, fun g => ?_⟩
    change D.i_PDiv (D.p_LP (D.i_EL (D.i_lE (d.1 g)))) = g • (0 : D.VPrimes →₀ D.M) - 0
    rw [smul_zero, sub_zero, (D.exact_ELP (D.i_EL (D.i_lE (d.1 g)))).2 ⟨D.i_lE (d.1 g), rfl⟩,
      map_zero]
  -- Step 6: I_U(T) / im(constantsToGeneric) is finite (via Shapiro criterion)
  refine ⟨hker_total, hrange_le_int, ?_⟩
  let Q := D.integralSubgroup ⧸ (D.constantsToGeneric.range.addSubgroupOf D.integralSubgroup)
  let mapP : D.integralSubgroup →+ i_PDiv_H1.ker :=
    { toFun := fun x => ⟨p_LP_H1 x.1, by
        change i_PDiv_H1 (p_LP_H1 x.1) = 0
        have hx := (torus_integralSubgroup_iff_shapiro_ker D x.1).1 x.2
        have hcomp_p : i_PDiv_H1 (p_LP_H1 x.1) = groupH1Map (D.i_PDiv.comp D.p_LP)
            (fun g a => by
              change D.i_PDiv (D.p_LP (g • a)) = finsuppDiagSmul g (D.i_PDiv (D.p_LP a))
              rw [D.p_LP_eqv, D.i_PDiv_eqv]) x.1 :=
          QuotientAddGroup.induction_on x.1 fun _ => rfl
        rw [hcomp_p]
        exact hx⟩
      map_zero' := Subtype.ext (map_zero p_LP_H1)
      map_add' := fun a b => Subtype.ext (map_add p_LP_H1 a.1 b.1) }
  have hmapP_kill : D.constantsToGeneric.range.addSubgroupOf D.integralSubgroup ≤ mapP.ker := by
    intro x hx
    rcases hx with ⟨c, hc⟩
    apply Subtype.ext
    change p_LP_H1 x.1 = 0
    have hx_eq : x.1 = D.constantsToGeneric c := hc.symm
    rw [hx_eq, hcomp_eq]
    change p_LP_H1 (i_EL_H1 (i_lE_H1 c)) = 0
    refine QuotientAddGroup.induction_on (i_lE_H1 c) fun d => ?_
    change (QuotientAddGroup.mk (cocycle1Map D.p_LP D.p_LP_eqv
      (cocycle1Map D.i_EL D.i_EL_eqv d)) : GroupH1 D.F D.M_P) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨0, fun g => ?_⟩
    change D.p_LP (D.i_EL (d.1 g)) = g • (0 : D.M_P) - 0
    rw [smul_zero, sub_zero]
    exact (D.exact_ELP (D.i_EL (d.1 g))).2 ⟨d.1 g, rfl⟩
  let qToP : Q →+ i_PDiv_H1.ker := QuotientAddGroup.lift _ mapP hmapP_kill
  let _ := hker_PDiv_fin
  have hrange_qToP : Finite qToP.range := Subtype.finite
  have hker_qToP : Finite qToP.ker := by
    let _ := hH1_El_fin
    have hlift_El : ∀ q : qToP.ker, ∃ z : GroupH1 D.F D.M_El,
        ∃ e : GroupH1 D.F D.M_E, p_EEl_H1 e = z ∧
          ∃ he : i_EL_H1 e ∈ D.integralSubgroup,
            QuotientAddGroup.mk (⟨i_EL_H1 e, he⟩ : D.integralSubgroup) = q.1 := by
      intro q
      refine QuotientAddGroup.induction_on q.1 (fun x hx => ?_) q.2
      have hpx : p_LP_H1 x.1 = 0 := congrArg Subtype.val hx
      rcases hker_LP x.1 hpx with ⟨e, he⟩
      refine ⟨p_EEl_H1 e, e, rfl, he.symm ▸ x.2, ?_⟩
      congr 1
      exact Subtype.ext he
    let toEl : qToP.ker → GroupH1 D.F D.M_El := fun q => (hlift_El q).choose
    have hinj : Function.Injective toEl := by
      intro q₁ q₂ heq
      rcases (hlift_El q₁).choose_spec with ⟨e₁, he₁_z, he₁_int, hq₁⟩
      rcases (hlift_El q₂).choose_spec with ⟨e₂, he₂_z, he₂_int, hq₂⟩
      have hdiff_z : p_EEl_H1 (e₁ - e₂) = 0 := by
        rw [map_sub, he₁_z, he₂_z]
        exact sub_eq_zero.2 heq
      rcases hker_EEl (e₁ - e₂) hdiff_z with ⟨c, hc⟩
      apply Subtype.ext
      rw [← hq₁, ← hq₂, QuotientAddGroup.eq]
      refine ⟨-c, ?_⟩
      change D.constantsToGeneric (-c) = (-(⟨i_EL_H1 e₁, he₁_int⟩ : D.integralSubgroup) +
        ⟨i_EL_H1 e₂, he₂_int⟩).1
      rw [map_neg, hcomp_eq, AddMonoidHom.comp_apply, hc, map_sub]
      change -(i_EL_H1 e₁ - i_EL_H1 e₂) = -(i_EL_H1 e₁) + i_EL_H1 e₂
      abel
    exact Finite.of_injective toEl hinj
  exact finite_of_finite_ker_of_finite_range qToP hker_qToP hrange_qToP

/-! ## Proof of Proposition 4.2 (`hi:special`) -/

/-- Proof of **Proposition 4.2, incidence-variety core (unconditional)**. -/
theorem proof_prop_4_2_incidence_dimension_and_pairing
    {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N)
    {G C : Type u} [Group G] [MulAction G C] (c₁ c₂ : C) (hne : c₁ ≠ c₂) :
    d + N - 1 < 2 * d + N - 2 ∧
    Disjoint { p : C × C | p.1 = p.2 } { p : C × C | p.1 ≠ p.2 } ∧
    ({ p : C × C | p.1 = p.2 }.Nonempty) ∧
    ({ p : C × C | p.1 ≠ p.2 }.Nonempty) ∧
    (∀ (g : G) (p : C × C), p.1 = p.2 → g • p.1 = g • p.2) ∧
    (∀ (g : G) (p : C × C), p.1 ≠ p.2 → g • p.1 ≠ g • p.2) := by
  refine ⟨by omega, ?_, ⟨(c₁, c₁), rfl⟩, ⟨(c₁, c₂), hne⟩, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro p hp1 hp2
    exact hp2 hp1
  · intro g p hp
    exact congrArg (g • ·) hp
  · intro g p hp heq
    apply hp
    have h1 := congrArg (g⁻¹ • ·) heq
    simpa [inv_smul_smul] using h1

/-- Local integral lifting at a single divisor `v` for `1 → T → S → A → 1`:
if `T_to_S t` is integral at `v` and `S_to_A (T_to_S t) = 0`, then `t` is locally integral
at `D.divEquiv v`. -/
theorem semiabelian_lift_integral_at (D : SemiabelianHyperplaneData.{u})
    (v : D.abelianExt.Divisors)
    (t : GroupH1 D.torusU.F D.torusU.M_L)
    (hint : ∃ z : D.H1_Rv_S v, D.intToLoc_S v z = D.loc_S v (D.T_to_S t))
    (hA0 : D.S_to_A (D.T_to_S t) = 0) :
    ∃ u : D.torusU.H1_Rv_T (D.divEquiv v),
      D.torusU.intToLoc_T (D.divEquiv v) u = D.torusU.loc_T (D.divEquiv v) t := by
  rcases hint with ⟨z, hz⟩
  have hAz : D.S_to_A_Rv v z = 0 := by
    apply D.abelianExt.intToLoc_inj v
    rw [map_zero, ← D.S_to_A_int_compat v z, hz, D.S_to_A_loc_compat v _, hA0, map_zero]
  rcases D.exact_TSA_Rv v z hAz with ⟨w₁, hw₁⟩
  have hdiff : D.T_to_S_Kv v (D.torusU.loc_T (D.divEquiv v) t - D.torusU.intToLoc_T (D.divEquiv v) w₁) = 0 := by
    rw [map_sub, D.T_to_S_loc_compat, D.T_to_S_int_compat, hw₁, hz, sub_self]
  rcases D.proper_connect_int v _ hdiff with ⟨w₂, hw₂, _⟩
  refine ⟨w₁ + w₂, ?_⟩
  rw [map_add, hw₂]
  abel

/-- Injectivity of `H¹(R_v, S) → H¹(K_v, S)` (Proposition 4.3, lines 764–766):
proved from properness for `A` (`abelianExt.intToLoc_inj`), the proved torus injection
`torus_intToLoc_T_inj`, and `A(R_v) = A(K_v)` (`proper_connect_int`). -/
theorem semiabelian_intToLoc_S_inj (D : SemiabelianHyperplaneData.{u})
    (v : D.abelianExt.Divisors) :
    Function.Injective (D.intToLoc_S v) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  have hAz : D.S_to_A_Rv v z = 0 := by
    apply D.abelianExt.intToLoc_inj v
    rw [map_zero, ← D.S_to_A_int_compat v z, hz, map_zero]
  rcases D.exact_TSA_Rv v z hAz with ⟨w, rfl⟩
  have hw_Kv : D.T_to_S_Kv v (D.torusU.intToLoc_T (D.divEquiv v) w) = 0 := by
    rw [D.T_to_S_int_compat v w, hz]
  rcases D.proper_connect_int v _ hw_Kv with ⟨w', hw'_eq, hw'_zero⟩
  have hww' : w' = w := torus_intToLoc_T_inj D.torusU (D.divEquiv v) hw'_eq
  rw [← hww']
  exact hw'_zero

/-- Global integral lifting for `1 → T → S → A → 1`:
if `T_to_S t ∈ I_U(S)` and `S_to_A (T_to_S t) = 0`, then `t ∈ I_U(T)`. -/
theorem semiabelian_lift_integral (D : SemiabelianHyperplaneData.{u})
    (t : GroupH1 D.torusU.F D.torusU.M_L)
    (hint : D.T_to_S t ∈ D.integralS)
    (hA0 : D.S_to_A (D.T_to_S t) = 0) :
    t ∈ D.torusU.integralSubgroup := by
  intro w
  let v : D.abelianExt.Divisors := D.divEquiv.symm w
  have hv_eq : D.divEquiv v = w := D.divEquiv.apply_symm_apply w
  exact hv_eq ▸ semiabelian_lift_integral_at D v t (hint v) hA0

/-- Derived `|F|`-annihilation on `connect_AD`: follows from `card_nsmul_eq_zero_groupH1`
and `D.hstab_D : stabilizer = ⊤`. -/
theorem connect_AD_kill_card (D : SemiabelianHyperplaneData.{u}) (x : D.A_RD) :
    Fintype.card D.torusU.F • D.connect_AD x = 0 := by
  classical
  have hcard : Fintype.card (MulAction.stabilizer D.torusU.F (D.torusU.primeAbove (D.divEquiv D.divD))) =
      Fintype.card D.torusU.F := by
    let e : (MulAction.stabilizer D.torusU.F (D.torusU.primeAbove (D.divEquiv D.divD))) ≃ D.torusU.F :=
      { toFun := fun g => g.1
        invFun := fun g => ⟨g, D.hstab_D.symm ▸ trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  rw [← hcard]
  exact card_nsmul_eq_zero_groupH1 (D.connect_AD x)

/-- Finiteness of the connecting image of `A(R_D)` in `H¹(K_D, T)`. -/
theorem connect_AD_range_finite (D : SemiabelianHyperplaneData.{u}) :
    Finite D.connect_AD.range := by
  have hred_fg : AddGroup.FG D.red_AD.range := addGroup_fg_subgroup D.red_AD.range
  have hquot_fin : Finite (D.red_AD.range ⧸ nsmulSubgroup D.red_AD.range (Fintype.card D.torusU.F)) :=
    finite_quotient_nsmul_of_fg Fintype.card_pos
  let _ := hquot_fin
  have hker_le : D.red_AD.ker ≤ D.connect_AD.ker := by
    intro x hx
    rcases D.red_AD_ker_div x hx with ⟨y, rfl⟩
    change D.connect_AD (Fintype.card D.torusU.F • y) = 0
    rw [map_nsmul]
    exact connect_AD_kill_card D y
  let fromRange : D.red_AD.range →+ D.torusU.H1_Kv_T (D.divEquiv D.divD) :=
    (QuotientAddGroup.lift D.red_AD.ker D.connect_AD hker_le).comp
      (QuotientAddGroup.quotientKerEquivRange D.red_AD).symm.toAddMonoidHom
  have hfrom_apply : ∀ x : D.A_RD, fromRange ⟨D.red_AD x, ⟨x, rfl⟩⟩ = D.connect_AD x := by
    intro x
    change QuotientAddGroup.lift D.red_AD.ker D.connect_AD hker_le
      ((QuotientAddGroup.quotientKerEquivRange D.red_AD).symm ⟨D.red_AD x, ⟨x, rfl⟩⟩) =
      D.connect_AD x
    have hq : (QuotientAddGroup.quotientKerEquivRange D.red_AD).symm ⟨D.red_AD x, ⟨x, rfl⟩⟩ =
        QuotientAddGroup.mk x := by
      apply (QuotientAddGroup.quotientKerEquivRange D.red_AD).injective
      rw [AddEquiv.apply_symm_apply]
      rfl
    rw [hq]
    rfl
  have hkill_from : nsmulSubgroup D.red_AD.range (Fintype.card D.torusU.F) ≤ fromRange.ker := by
    rintro _ ⟨⟨_, ⟨x, rfl⟩⟩, rfl⟩
    change fromRange (Fintype.card D.torusU.F • ⟨D.red_AD x, ⟨x, rfl⟩⟩) = 0
    rw [map_nsmul, hfrom_apply]
    exact connect_AD_kill_card D x
  let fromQuot : (D.red_AD.range ⧸ nsmulSubgroup D.red_AD.range (Fintype.card D.torusU.F)) →+
      D.torusU.H1_Kv_T (D.divEquiv D.divD) :=
    QuotientAddGroup.lift _ fromRange hkill_from
  exact finite_subtype_of_exists_lift fromQuot fun ⟨_, ⟨x, hx⟩⟩ =>
    ⟨QuotientAddGroup.mk ⟨D.red_AD x, ⟨x, rfl⟩⟩, (hfrom_apply x).trans hx⟩

/-- Abstract helper: if `S ≤ G` has finite index (`Finite (G ⧸ S)`) and `f` restricted to `S`
has finite kernel, then `f : G →+ H` has finite kernel. -/
theorem finite_ker_of_finite_quot_of_finite_subker
    {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (S : AddSubgroup G)
    (hquot : Finite (G ⧸ S))
    (hsubker : Finite (f.comp S.subtype).ker) :
    Finite f.ker := by
  let _ := hquot
  let _ := hsubker
  let toQ : f.ker →+ (G ⧸ S) := (QuotientAddGroup.mk' S).comp f.ker.subtype
  have hrange_fin : Finite toQ.range := Subtype.finite
  have hker_fin : Finite toQ.ker := by
    refine Finite.of_injective
      (fun x : toQ.ker =>
        (⟨⟨x.1.1, (QuotientAddGroup.eq_zero_iff _).1 x.2⟩, x.1.2⟩ : (f.comp S.subtype).ker))
      fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : (f.comp S.subtype).ker => z.1.1) h))
  exact finite_of_finite_ker_of_finite_range toQ hker_fin hrange_fin

/-- **Proposition 4.2, torus case**:
proves the constants-reduction comparison directly from local injectivity `H¹(R_D, T) ↪ H¹(K_D, T)`
and deduces `Finite ker(loc_T divD |_{I_U(T)})`. -/
theorem prop_4_2_torus_finite_ker (D : SemiabelianHyperplaneData.{u}) :
    Finite ((D.torusU.loc_T (D.divEquiv D.divD)).comp D.torusU.integralSubgroup.subtype).ker := by
  have hU := proof_lemma_4_1_hi_constants D.torusU
  have hD := proof_lemma_4_1_hi_constants D.torusD
  refine finite_ker_of_finite_quot_of_finite_subker
    ((D.torusU.loc_T (D.divEquiv D.divD)).comp D.torusU.integralSubgroup.subtype)
    (D.torusU.constantsToGeneric.range.addSubgroupOf D.torusU.integralSubgroup)
    hU.2.2 ?_
  -- Construct the comparison map GroupH1 torusU.F torusU.M_l →+ GroupH1 torusD.F torusD.M_l and its left inverse
  let eF : D.torusD.F ≃* D.torusU.F :=
    D.hF_eq.trans
      { toFun := fun h => (h : D.torusU.F)
        invFun := fun g => ⟨g, D.hstab_D.symm ▸ trivial⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  have hMl_symm_eqv : ∀ (g : D.torusU.F) (b : D.torusD.M_l),
      D.hMl_eq.symm (eF.symm g • b) = g • D.hMl_eq.symm b := fun g b => by
    apply D.hMl_eq.injective
    rw [AddEquiv.apply_symm_apply]
    have h1 := D.hMl_eq_eqv (eF.symm g) (D.hMl_eq.symm b)
    have h2 : (D.hF_eq (eF.symm g) : D.torusU.F) = g := eF.apply_symm_apply g
    rw [h2, AddEquiv.apply_symm_apply] at h1
    exact h1.symm
  let toD_coc : Cocycle1 D.torusU.F D.torusU.M_l →+ Cocycle1 D.torusD.F D.torusD.M_l :=
    { toFun := fun c => ⟨fun g => D.hMl_eq (c.1 (eF g)), fun g₁ g₂ => by
        change D.hMl_eq (c.1 (eF (g₁ * g₂))) = D.hMl_eq (c.1 (eF g₁)) + g₁ • D.hMl_eq (c.1 (eF g₂))
        rw [map_mul, c.2, map_add]
        congr 1
        exact D.hMl_eq_eqv g₁ (c.1 (eF g₂))⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero D.hMl_eq)
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun g => map_add D.hMl_eq _ _) }
  let fromD_coc : Cocycle1 D.torusD.F D.torusD.M_l →+ Cocycle1 D.torusU.F D.torusU.M_l :=
    { toFun := fun c => ⟨fun g => D.hMl_eq.symm (c.1 (eF.symm g)), fun g₁ g₂ => by
        change D.hMl_eq.symm (c.1 (eF.symm (g₁ * g₂))) =
          D.hMl_eq.symm (c.1 (eF.symm g₁)) + g₁ • D.hMl_eq.symm (c.1 (eF.symm g₂))
        rw [map_mul, c.2, map_add]
        congr 1
        exact hMl_symm_eqv g₁ (c.1 (eF.symm g₂))⟩
      map_zero' := Subtype.ext (funext fun _ => map_zero D.hMl_eq.symm)
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun g => map_add D.hMl_eq.symm _ _) }
  let toD : GroupH1 D.torusU.F D.torusU.M_l →+ GroupH1 D.torusD.F D.torusD.M_l :=
    QuotientAddGroup.map (Coboundary1 _ _) (Coboundary1 _ _) toD_coc
      (fun c ⟨a, ha⟩ => ⟨D.hMl_eq a, fun g => by
        change D.hMl_eq (c.1 (eF g)) = g • D.hMl_eq a - D.hMl_eq a
        rw [ha (eF g), map_sub]
        congr 1
        exact D.hMl_eq_eqv g a⟩)
  let fromD : GroupH1 D.torusD.F D.torusD.M_l →+ GroupH1 D.torusU.F D.torusU.M_l :=
    QuotientAddGroup.map (Coboundary1 _ _) (Coboundary1 _ _) fromD_coc
      (fun c ⟨b, hb⟩ => ⟨D.hMl_eq.symm b, fun g => by
        change D.hMl_eq.symm (c.1 (eF.symm g)) = g • D.hMl_eq.symm b - D.hMl_eq.symm b
        rw [hb (eF.symm g), map_sub]
        congr 1
        exact hMl_symm_eqv g b⟩)
  have hfrom_to : ∀ x, fromD (toD x) = x := fun x =>
    QuotientAddGroup.induction_on x fun c => by
      change QuotientAddGroup.mk (fromD_coc (toD_coc c)) = QuotientAddGroup.mk c
      congr 1
      apply Subtype.ext
      funext g
      change D.hMl_eq.symm (D.hMl_eq (c.1 (eF (eF.symm g)))) = c.1 g
      rw [eF.apply_symm_apply, AddEquiv.symm_apply_apply]
  -- Prove constants-reduction vanishing directly via torus_intToLoc_T_inj
  have hker_red : ∀ c : GroupH1 D.torusU.F D.torusU.M_l,
      D.torusU.loc_T (D.divEquiv D.divD) (D.torusU.constantsToGeneric c) = 0 →
      D.torusD.constantsToGeneric (toD c) = 0 := by
    intro c hc
    refine QuotientAddGroup.induction_on c (fun d hd => ?_) hc
    let cRw : GroupH1 (MulAction.stabilizer D.torusU.F (D.torusU.primeAbove (D.divEquiv D.divD)))
        (D.torusU.M_Rw (D.divEquiv D.divD)) :=
      groupH1ResMap (MulAction.stabilizer D.torusU.F (D.torusU.primeAbove (D.divEquiv D.divD)))
        D.constToRwD D.constToRwD_eqv (QuotientAddGroup.mk d)
    have hint_eq : D.torusU.intToLoc_T (D.divEquiv D.divD) cRw = 0 := by
      have heq : D.torusU.intToLoc_T (D.divEquiv D.divD) cRw =
          D.torusU.loc_T (D.divEquiv D.divD) (D.torusU.constantsToGeneric (QuotientAddGroup.mk d)) := by
        change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
        congr 1
        apply Subtype.ext
        funext h
        exact D.constToRwD_compat (d.1 (h : D.torusU.F))
      exact heq.trans hd
    have hcRw0 : cRw = 0 :=
      (torus_intToLoc_T_inj D.torusU (D.divEquiv D.divD)) (hint_eq.trans (map_zero _).symm)
    rcases (QuotientAddGroup.eq_zero_iff _).1 hcRw0 with ⟨u, hu⟩
    change (QuotientAddGroup.mk _ : GroupH1 D.torusD.F D.torusD.M_L) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨D.redRwD u, fun g => ?_⟩
    change D.torusD.i_EL (D.torusD.i_lE (D.hMl_eq (d.1 (eF g)))) = g • D.redRwD u - D.redRwD u
    have hhg : (D.hF_eq g : D.torusU.F) = eF g := rfl
    rw [← D.redRwD_const, ← hhg]
    have hu_g := hu (D.hF_eq g)
    change D.constToRwD (d.1 (D.hF_eq g : D.torusU.F)) = D.hF_eq g • u - u at hu_g
    rw [hu_g, map_sub, D.redRwD_eqv]
  let _ := hD.1
  have hlift : ∀ x : (((D.torusU.loc_T (D.divEquiv D.divD)).comp D.torusU.integralSubgroup.subtype).comp
      (D.torusU.constantsToGeneric.range.addSubgroupOf D.torusU.integralSubgroup).subtype).ker,
      ∃ u : D.torusD.constantsToGeneric.ker,
        D.torusU.constantsToGeneric (fromD u.1) = x.1.1.1 := by
    intro x
    rcases x.1.2 with ⟨c, hc⟩
    have hloc0 : D.torusU.loc_T (D.divEquiv D.divD) (D.torusU.constantsToGeneric c) = 0 := by
      have hx0 : D.torusU.loc_T (D.divEquiv D.divD) x.1.1.1 = 0 := x.2
      rw [hc]
      exact hx0
    exact ⟨⟨toD c, hker_red c hloc0⟩, by rw [hfrom_to c]; exact hc⟩
  exact Finite.of_injective (fun x => (hlift x).choose) fun a b h => by
    have ha := (hlift a).choose_spec
    have hb := (hlift b).choose_spec
    have hval : a.1.1.1 = b.1.1.1 := ha.symm.trans ((congrArg (fun u : D.torusD.constantsToGeneric.ker =>
      D.torusU.constantsToGeneric (fromD u.1)) h).trans hb)
    exact Subtype.ext (Subtype.ext (Subtype.ext hval))

/-- Single-hyperplane specialization theorem used by both Proposition 4.2 and Proposition 4.3. -/
theorem prop_4_2_hi_special_at (D : SemiabelianHyperplaneData.{u})
    (y : D.H1_Kv_S D.divD) :
    { s : D.H1_K_S | s ∈ D.integralS ∧ D.loc_S D.divD s = y }.Finite := by
  by_cases hne : { s : D.H1_K_S | s ∈ D.integralS ∧ D.loc_S D.divD s = y }.Nonempty
  · rcases hne with ⟨s₀, hs₀_int, hs₀_y⟩
    suffices hker_fin : Finite ((D.loc_S D.divD).comp D.integralS.subtype).ker by
      let _ := hker_fin
      have hsub_fin : Finite { s : D.H1_K_S // s ∈ D.integralS ∧ D.loc_S D.divD s = y } :=
        Finite.of_injective
          (fun s : { s : D.H1_K_S // s ∈ D.integralS ∧ D.loc_S D.divD s = y } =>
            (⟨⟨s.1 - s₀, D.integralS.sub_mem s.2.1 hs₀_int⟩, by
              change D.loc_S D.divD (s.1 - s₀) = 0
              rw [map_sub, s.2.2, hs₀_y, sub_self]⟩ : ((D.loc_S D.divD).comp D.integralS.subtype).ker))
          fun a b h => by
            have hab : a.1 - s₀ = b.1 - s₀ := congrArg (fun z => z.1.1) h
            exact Subtype.ext (sub_left_inj.1 hab)
      exact Set.finite_coe_iff.1 hsub_fin
    let KS := ((D.loc_S D.divD).comp D.integralS.subtype).ker
    let mapA : KS →+ D.abelianExt.H1_K_A := D.S_to_A.comp (D.integralS.subtype.comp KS.subtype)
    have hA_range_fin : Finite mapA.range := by
      have hsp_fin : Finite D.abelianPt.sp_c.ker := proof_theorem_3_1_ab_point D.abelianPt
      let _ := hsp_fin
      have hmap : ∀ a : mapA.range,
          ∃ u : D.abelianExt.H1_U_A, D.abelianExt.toGeneric u = a.1 ∧
            D.hUA_eq u ∈ D.abelianPt.sp_c.ker := by
        rintro ⟨a, ⟨⟨s, hs_int⟩, hs_D⟩, rfl⟩
        have ha_int : D.abelianExt.IsIntegral (D.S_to_A s) := fun v => by
          rcases hs_int v with ⟨z, hz⟩
          exact ⟨D.S_to_A_Rv v z, (D.S_to_A_int_compat v z).symm.trans
            ((congrArg (D.S_to_A_Kv v) hz).trans (D.S_to_A_loc_compat v s))⟩
        have hext := proof_lemma_3_3_ab_extend D.abelianExt (D.S_to_A s) ha_int
        rcases hext.1 with ⟨u, hu, _⟩
        have hlocD0 : D.abelianExt.loc D.divD (D.S_to_A s) = 0 := by
          have hs_D' : D.loc_S D.divD s = 0 := hs_D
          rw [← D.S_to_A_loc_compat D.divD s, hs_D', map_zero]
        have hsm0 : D.abelianExt.restrictSmooth D.divD u = 0 := hext.2 u hu D.divD hlocD0
        exact ⟨u, hu, D.pointOnD_vanish u hsm0⟩
      exact Finite.of_injective
        (fun a : mapA.range => (⟨D.hUA_eq (hmap a).choose, (hmap a).choose_spec.2⟩ : D.abelianPt.sp_c.ker))
        fun a₁ a₂ h => by
          have hu : (hmap a₁).choose = (hmap a₂).choose :=
            D.hUA_eq.injective (congrArg Subtype.val h)
          apply Subtype.ext
          rw [← (hmap a₁).choose_spec.1, ← (hmap a₂).choose_spec.1, hu]
    have hA_ker_fin : Finite mapA.ker := by
      have hT_ker_fin : Finite ((D.torusU.loc_T (D.divEquiv D.divD)).comp
          D.torusU.integralSubgroup.subtype).ker := prop_4_2_torus_finite_ker D
      have hconn_fin : Finite D.connect_AD.range := connect_AD_range_finite D
      have hpre_fin : (((D.torusU.loc_T (D.divEquiv D.divD)).comp
          D.torusU.integralSubgroup.subtype) ⁻¹'
          (D.connect_AD.range : Set (D.torusU.H1_Kv_T (D.divEquiv D.divD)))).Finite :=
        finite_preimage_of_finite_ker _ hT_ker_fin (Set.finite_coe_iff.1 hconn_fin)
      let _ : Finite (((D.torusU.loc_T (D.divEquiv D.divD)).comp
          D.torusU.integralSubgroup.subtype) ⁻¹'
          (D.connect_AD.range : Set (D.torusU.H1_Kv_T (D.divEquiv D.divD)))) := hpre_fin.to_subtype
      let SubS := { s : D.H1_K_S // s ∈ D.integralS ∧ D.loc_S D.divD s = 0 ∧ D.S_to_A s = 0 }
      have hfin_S : Finite SubS :=
        finite_subtype_of_exists_lift
          (fun t : (((D.torusU.loc_T (D.divEquiv D.divD)).comp
              D.torusU.integralSubgroup.subtype) ⁻¹'
              (D.connect_AD.range : Set (D.torusU.H1_Kv_T (D.divEquiv D.divD)))) => D.T_to_S t.1.1)
          fun s => by
            rcases D.exact_TSA s.1 s.2.2.2 with ⟨t, ht⟩
            have ht_int : t ∈ D.torusU.integralSubgroup :=
              semiabelian_lift_integral D t (ht.symm ▸ s.2.1) (ht.symm ▸ s.2.2.2)
            have ht_Kv0 : D.T_to_S_Kv D.divD (D.torusU.loc_T (D.divEquiv D.divD) t) = 0 := by
              rw [D.T_to_S_loc_compat D.divD t, ht, s.2.2.1]
            have ht_conn : D.torusU.loc_T (D.divEquiv D.divD) t ∈ D.connect_AD.range :=
              D.locD_T_in_connect _ ht_Kv0
            exact ⟨⟨⟨t, ht_int⟩, ht_conn⟩, ht⟩
      let _ := hfin_S
      exact Finite.of_injective
        (fun x : mapA.ker => (⟨x.1.1.1, x.1.1.2, x.1.2, x.2⟩ : SubS))
        fun a b h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : SubS => z.1) h)))
    exact finite_of_finite_ker_of_finite_range mapA hA_ker_fin hA_range_fin
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-- Proof of **Proposition 4.2 (`hi:special`)**:
wires `proof_prop_4_2_incidence_dimension_and_pairing` into Bertini nonemptiness
and proves finite fibres on the shared ambient `D.integralS` for every
`H ∈ D.generalHyperplanes`. -/
theorem proof_prop_4_2_hi_special (D : SemiabelianGeneralHyperplaneData.{u}) :
    D.generalHyperplanes.Nonempty ∧
    ∀ (H : D.Hyperplane) (hH : H ∈ D.generalHyperplanes)
      (y : (D.atHyperplane H hH).H1_Kv_S (D.atHyperplane H hH).divD),
      { s : D.H1_K_S |
        s ∈ D.integralS ∧
          (D.atHyperplane H hH).loc_S (D.atHyperplane H hH).divD (D.ambientEquiv H hH s) = y }.Finite := by
  have hdim_inc : D.dimU + D.N - 1 < 2 * D.dimU + D.N - 2 :=
    (proof_prop_4_2_incidence_dimension_and_pairing (G := PUnit.{u + 1}) (C := ULift.{u} Bool)
      D.hdimU D.hN (ULift.up false) (ULift.up true) (by intro h; cases h)).1
  have hne : D.generalHyperplanes.Nonempty :=
    D.bertini_incidence_nonempty ⟨hdim_inc, fun G C _ _ c₁ c₂ hne =>
      (proof_prop_4_2_incidence_dimension_and_pairing D.hdimU D.hN c₁ c₂ hne).2⟩
  refine ⟨hne, fun H hH y => ?_⟩
  have hfin := prop_4_2_hi_special_at (D.atHyperplane H hH) y
  exact (hfin.preimage (D.ambientEquiv H hH).injective.injOn).subset fun s ⟨hs_int, hs_y⟩ =>
    ⟨D.ambientIntegral H hH s hs_int, hs_y⟩

end DiscreteSelmer.Proofs
