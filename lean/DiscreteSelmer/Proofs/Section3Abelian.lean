/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Defs.Core
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 3 Proofs: Abelian Specialization (`Lemma 3.2`, `Theorem 3.1`, `Lemma 3.3`, `Theorem 1.2`)

Proves the cohomological deductions of Section 3 from Lean's three standard axioms, given
the cited external inputs in `DiscreteSelmer.Defs.Core` (geometric Brauer finiteness
`[Goel]`/`[Qin]`, normalized Leray lift `[GoelPos]`, biduality & Poincaré reducibility
`[AbMilne]`, Chow trace & Lang–Néron `[AbTrace]`, purity of branch locus `[AbStacks]`,
and Weil extension on smooth bases):
* `Lemma 3.2`: finiteness of `H¹(Ū, 𝒜)^{G_k}` using the full geometric Kummer map
  `H¹(Ū', 𝒜[2]) → H¹(Ū', 𝒜)`;
* `Theorem 3.1`: exponent bound and finite-level Kummer finiteness of `ker(sp_c)`;
* `Lemma 3.3`: unique extension of locally integral classes and smooth-locus vanishing
  deduced from properness (`intToLoc_inj`) and Weil extension (`smoothToGeneric_inj`);
* `Theorem 1.2`: finiteness of `Sha_U(A)` and `ker(sp_c)`.
-/

/-! ## General Finiteness & Finitely-Generated Abelian Group Helpers -/

/-- If a finite type `α` surjects via `f : α → β` onto the elements of a subtype `P`,
then `Subtype P` is finite. -/
theorem finite_subtype_of_exists_lift {α β : Type*} [Finite α] {P : β → Prop}
    (f : α → β) (h : ∀ y : Subtype P, ∃ x : α, f x = y.1) : Finite (Subtype P) :=
  Finite.of_injective (fun y => (h y).choose) fun y₁ y₂ heq =>
    Subtype.ext ((h y₁).choose_spec.symm.trans ((congrArg f heq).trans (h y₂).choose_spec))

/-- If `φ : G →+ H` has finite kernel and finite range, then `G` is finite. -/
theorem finite_of_finite_ker_of_finite_range {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hker : Finite φ.ker) (hrange : Finite φ.range) : Finite G := by
  have hquot : Finite (G ⧸ φ.ker) :=
    Finite.of_equiv φ.range (QuotientAddGroup.quotientKerEquivRange φ).symm.toEquiv
  let _ := hker
  let _ := hquot
  have hsurj : Function.Surjective (fun p : (G ⧸ φ.ker) × φ.ker =>
      Quotient.out p.1 + p.2.1) := by
    intro x
    let qx : G ⧸ φ.ker := QuotientAddGroup.mk x
    refine ⟨(qx, ⟨x - Quotient.out qx, ?_⟩), ?_⟩
    · have hmk : (QuotientAddGroup.mk (x - Quotient.out qx) : G ⧸ φ.ker) = 0 := by
        rw [QuotientAddGroup.mk_sub]
        have hout : (QuotientAddGroup.mk (Quotient.out qx) : G ⧸ φ.ker) = qx :=
          Quotient.out_eq qx
        rw [hout, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).1 hmk
    · exact add_sub_cancel (Quotient.out qx) x
  exact Finite.of_surjective _ hsurj

/-- Preimage of a finite set under an additive group homomorphism with finite kernel is finite. -/
theorem finite_preimage_of_finite_ker {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (φ : G →+ H) (hker : Finite φ.ker) {S : Set H} (hS : S.Finite) :
    (φ ⁻¹' S).Finite := by
  let _ := hker
  let _ : Finite S := hS.to_subtype
  classical
  let pick : S → G := fun s => if h : ∃ x : G, φ x = s.1 then h.choose else 0
  have hfin : Finite { x : G // φ x ∈ S } :=
    finite_subtype_of_exists_lift (α := S × φ.ker) (β := G)
      (fun p => pick p.1 + p.2.1) fun y => by
        have hex : ∃ x : G, φ x = (⟨φ y.1, y.2⟩ : S).1 := ⟨y.1, rfl⟩
        refine ⟨(⟨φ y.1, y.2⟩, ⟨y.1 - hex.choose, ?_⟩), ?_⟩
        · change φ (y.1 - hex.choose) = 0
          rw [map_sub, hex.choose_spec, sub_self]
        · dsimp only [pick]
          rw [dite_eq_left hex]
          abel
  exact Set.finite_coe_iff.1 hfin

/-- Every finite additive group has a positive uniform exponent (`Nat.card G • x = 0`). -/
theorem natCard_nsmul_eq_zero {G : Type*} [AddCommGroup G] [Finite G] (x : G) :
    Nat.card G • x = 0 := by
  have hdvd : addOrderOf x ∣ Nat.card G := addOrderOf_dvd_natCard x
  rcases hdvd with ⟨k, hk⟩
  rw [hk, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, smul_zero]

/-- In a finitely generated abelian group `L`, there exists a positive integer `e > 0`
annihilating every torsion element of `L`. -/
theorem exists_pos_exponent_torsion_of_fg {L : Type*} [AddCommGroup L] [AddGroup.FG L] :
    ∃ e : ℕ, 0 < e ∧ ∀ x : L, (∃ k : ℕ, 0 < k ∧ k • x = 0) → e • x = 0 := by
  let _ : Module.Finite ℤ L := Module.Finite.iff_addGroup_fg.2 inferInstance
  let _ : IsNoetherian ℤ L := isNoetherian_of_isNoetherianRing_of_finite ℤ L
  let T : Submodule ℤ L :=
    { carrier := { x : L | ∃ k : ℕ, 0 < k ∧ k • x = 0 }
      zero_mem' := ⟨1, Nat.one_pos, one_nsmul 0⟩
      add_mem' := fun {a b} ⟨ka, hka, ha⟩ ⟨kb, hkb, hb⟩ =>
        ⟨ka * kb, Nat.mul_pos hka hkb, by
          rw [smul_add, mul_comm ka kb, mul_nsmul', ha, smul_zero, zero_add,
            mul_comm kb ka, mul_nsmul', hb, smul_zero]⟩
      smul_mem' := fun r {x} ⟨k, hk, hx⟩ =>
        ⟨k, hk, by
          change k • (r • x) = 0
          rw [← natCast_zsmul, ← mul_zsmul, mul_comm (k : ℤ) r, mul_zsmul,
            natCast_zsmul, hx, zsmul_zero]⟩ }
  have hTfg : T.FG := IsNoetherian.noetherian T
  rcases hTfg with ⟨S, hS⟩
  classical
  have hpick : ∀ s : S, ∃ k : ℕ, 0 < k ∧ k • (s : L) = 0 := fun s => by
    have hs : (s : L) ∈ T := hS ▸ Submodule.subset_span s.2
    exact hs
  let e : ℕ := ∏ s : S, (hpick s).choose
  have he_pos : 0 < e := Finset.prod_pos fun s _ => (hpick s).choose_spec.1
  refine ⟨e, he_pos, fun x hx => ?_⟩
  have hxT : x ∈ T := hx
  rw [← hS] at hxT
  refine Submodule.span_induction (p := fun y _ => e • y = 0) ?_ ?_ ?_ ?_ hxT
  · intro y hy
    have hdvd : (hpick ⟨y, hy⟩).choose ∣ e :=
      Finset.dvd_prod_of_mem (fun s : S => (hpick s).choose) (Finset.mem_univ (⟨y, hy⟩ : S))
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_comm, mul_nsmul', (hpick ⟨y, hy⟩).choose_spec.2, smul_zero]
  · exact smul_zero e
  · intro a b _ _ ha hb
    rw [smul_add, ha, hb, add_zero]
  · intro r a _ ha
    change e • (r • a) = 0
    rw [← natCast_zsmul, ← mul_zsmul, mul_comm (e : ℤ) r, mul_zsmul,
      natCast_zsmul, ha, zsmul_zero]

/-- For a finitely generated abelian group `M` and `n > 0`, the quotient `M / nM` is finite. -/
theorem finite_quotient_nsmul_of_fg {M : Type*} [AddCommGroup M] [AddGroup.FG M]
    {n : ℕ} (hn : 0 < n) : Finite (M ⧸ nsmulSubgroup M n) := by
  rcases AddGroup.fg_iff.1 (inferInstance : AddGroup.FG M) with ⟨S, hS, hS_fin⟩
  let _ : Fintype S := hS_fin.fintype
  classical
  let Q := M ⧸ nsmulSubgroup M n
  let π : M →+ Q := QuotientAddGroup.mk' (nsmulSubgroup M n)
  have hkill : ∀ q : Q, n • q = 0 := fun q =>
    QuotientAddGroup.induction_on q fun x =>
      (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
  let f : (S → Fin n) → Q := fun c => ∑ s : S, (c s).1 • π s.1
  have hsurj : Function.Surjective f := by
    intro q
    refine QuotientAddGroup.induction_on q fun x => ?_
    have hx : x ∈ AddSubgroup.closure S := hS.symm ▸ trivial
    change ∃ c : S → Fin n, f c = π x
    refine AddSubgroup.closure_induction (p := fun y _ => ∃ c : S → Fin n, f c = π y)
      ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨fun s => if s.1 = y then ⟨1 % n, Nat.mod_lt 1 hn⟩ else ⟨0, hn⟩, ?_⟩
      have hsum : f (fun s => if s.1 = y then ⟨1 % n, Nat.mod_lt 1 hn⟩ else ⟨0, hn⟩) =
          (1 % n) • π y := by
        dsimp only [f]
        rw [Finset.sum_eq_single ⟨y, hy⟩]
        · simp
        · intro s _ hs
          have hne : s.1 ≠ y := fun h => hs (Subtype.ext h)
          simp [hne]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      rw [hsum]
      by_cases hn1 : n = 1
      · subst hn1
        have h0 : π y = 0 := by simpa using hkill (π y)
        simp [h0]
      · have h1lt : 1 < n := by omega
        rw [Nat.mod_eq_of_lt h1lt, one_nsmul]
    · exact ⟨fun _ => ⟨0, hn⟩, by simp [f]⟩
    · intro a b _ _ ⟨ca, hca⟩ ⟨cb, hcb⟩
      refine ⟨fun s => ⟨((ca s).1 + (cb s).1) % n, Nat.mod_lt _ hn⟩, ?_⟩
      rw [map_add, ← hca, ← hcb]
      dsimp only [f]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← add_nsmul]
      have hdiv := Nat.div_add_mod ((ca s).1 + (cb s).1) n
      conv_rhs => rw [← hdiv, add_nsmul, mul_comm n _, mul_nsmul', hkill, smul_zero, zero_add]
    · intro a _ ⟨ca, hca⟩
      refine ⟨fun s => ⟨(n - (ca s).1) % n, Nat.mod_lt _ hn⟩, ?_⟩
      rw [map_neg, ← hca]
      dsimp only [f]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      apply eq_neg_of_add_eq_zero_left
      rw [← add_nsmul]
      have hlt : (ca s).1 < n := (ca s).2
      by_cases h0 : (ca s).1 = 0
      · simp [h0]
      · have hsub : n - (ca s).1 < n := by omega
        rw [Nat.mod_eq_of_lt hsub, Nat.sub_add_cancel (le_of_lt hlt), hkill]
  exact Finite.of_surjective f hsurj

/-! ## Proof of Lemma 3.2 (`ab:geom`) -/

/-- Proof of **Lemma 3.2 (`ab:geom`)**: `H¹(Ū, 𝒜)^{G_k}` is finite.
Uses the genuine geometric Kummer map `kummer2 : H¹(Ū', 𝒜[2]) → H¹(Ū', 𝒜)` targeting the
full geometric group before intersecting with `G_k`-invariants (`invariantsIncl`). -/
theorem proof_lemma_3_2_ab_geom (D : AbelianGeomBrauerData.{u}) :
    Finite D.H1_Ubar_A_Gk := by
  let comp : D.H1_U'bar_A_Gk →+ D.H2_Ybar_Gm_Gk := D.lerayLift.comp D.bidual
  have hker : Finite comp.ker := by
    have hlift : ∀ x : comp.ker, ∃ y : D.H1_U'bar_A2, D.kummer2 y = D.invariantsIncl x.1 := by
      intro x
      have hbx : D.bidual x.1 = 0 := by
        apply D.lerayLift_inj
        rw [map_zero]
        exact x.2
      have h2x : 2 • x.1 = 0 := by
        rw [← D.oneSubInv_bidual x.1, hbx, map_zero]
      have h2full : 2 • D.invariantsIncl x.1 = 0 := by
        rw [← map_nsmul, h2x, map_zero]
      exact D.kummer2_surj_two_tors (D.invariantsIncl x.1) h2full
    exact Finite.of_injective (fun x : comp.ker => (hlift x).choose) fun x₁ x₂ h =>
      Subtype.ext (D.invariantsIncl_inj
        ((hlift x₁).choose_spec.symm.trans ((congrArg D.kummer2 h).trans (hlift x₂).choose_spec)))
  have hrange : Finite comp.range := by
    let emb : comp.range → { b : D.H2_Ybar_Gm_Gk // ∃ n : ℕ, 0 < n ∧ n • b = 0 } :=
      fun y => ⟨y.1, by
        rcases y.2 with ⟨x, hx⟩
        rcases D.hH1_torsion x with ⟨n, hn, hnx⟩
        exact ⟨n, hn, by rw [← hx, ← map_nsmul, hnx, map_zero]⟩⟩
    have hemb : Function.Injective emb := fun y₁ y₂ h =>
      Subtype.ext (congrArg (fun z : { b : D.H2_Ybar_Gm_Gk // ∃ n : ℕ, 0 < n ∧ n • b = 0 } => z.1) h)
    exact Finite.of_injective emb hemb
  have hU' : Finite D.H1_U'bar_A_Gk := finite_of_finite_ker_of_finite_range comp hker hrange
  exact Finite.of_injective D.shrink D.shrink_inj

/-! ## Proof of Theorem 3.1 (`ab:point`) -/

/-- Stage 1 of **Theorem 3.1**: there exists a positive integer `n > 0` killing
`ker(H¹(U, 𝒜) → H¹(k(c), 𝒜_c))`. -/
theorem ab_point_exponent_bound (D : AbelianPointSpecData.{u}) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ D.sp_c.ker, n • x = 0 := by
  have hgeom_fin : Finite D.geom.H1_Ubar_A_Gk := proof_lemma_3_2_ab_geom D.geom
  let _ := hgeom_fin
  let e₁ : ℕ := Nat.card D.geom.H1_Ubar_A_Gk
  have he₁_pos : 0 < e₁ := Nat.card_pos
  rcases exists_pos_exponent_torsion_of_fg (L := D.L) with ⟨eL, heL_pos, heL_kill⟩
  let e₂ : ℕ := D.d_L * eL
  have he₂_pos : 0 < e₂ := Nat.mul_pos D.hd_L heL_pos
  have he₂_kill : ∀ z : D.H1_k_L, e₂ • z = 0 := fun z => by
    have hres : eL • D.res_L z = 0 := by
      apply D.eval_L_inj
      rw [map_zero, map_nsmul]
      funext g
      change eL • D.eval_L (D.res_L z) g = 0
      exact heL_kill _ (D.eval_L_tors (D.res_L z) g)
    calc e₂ • z = (eL * D.d_L) • z := by rw [Nat.mul_comm]
      _ = eL • (D.d_L • z) := mul_nsmul' z eL D.d_L
      _ = eL • D.cores_L (D.res_L z) := by rw [D.cores_res_L]
      _ = D.cores_L (eL • D.res_L z) := (map_nsmul D.cores_L eL _).symm
      _ = 0 := by rw [hres, map_zero]
  let n : ℕ := D.r * D.deg_c * e₂ * e₁
  have hn_pos : 0 < n :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos D.hr D.hdeg_c) he₂_pos) he₁_pos
  refine ⟨n, hn_pos, fun x hx => ?_⟩
  have hx1 : D.hs_res (e₁ • x) = 0 := by
    rw [map_nsmul]
    exact natCard_nsmul_eq_zero (D.hs_res x)
  rcases D.hs_exact (e₁ • x) hx1 with ⟨y, hy⟩
  have hy2 : D.to_L (e₂ • y) = 0 := by
    rw [map_nsmul]
    exact he₂_kill (D.to_L y)
  rcases D.trace_exact (e₂ • y) hy2 with ⟨b, hb⟩
  have hsp_b : D.tau_c_star (D.res_B b) = 0 := by
    rw [← D.sp_tau_compat b, hb, map_nsmul, hy, ← mul_nsmul', map_nsmul, hx, smul_zero]
  have hr_res : D.r • D.res_B b = 0 := by
    rw [← D.poincare_comp, hsp_b, map_zero]
  have hkill_b : (D.r * D.deg_c) • b = 0 := by
    calc (D.r * D.deg_c) • b = D.r • (D.deg_c • b) := mul_nsmul' b D.r D.deg_c
      _ = D.r • D.cores_B (D.res_B b) := by rw [D.cores_res_B]
      _ = D.cores_B (D.r • D.res_B b) := (map_nsmul D.cores_B D.r _).symm
      _ = 0 := by rw [hr_res, map_zero]
  calc n • x = (D.r * D.deg_c) • (e₂ • (e₁ • x)) := by
        rw [← mul_nsmul', ← mul_nsmul']
    _ = (D.r * D.deg_c) • D.hs_infl (D.tau_star b) := by
        rw [← hy, ← map_nsmul D.hs_infl, ← hb]
    _ = D.hs_infl (D.tau_star ((D.r * D.deg_c) • b)) := by
        rw [map_nsmul, map_nsmul]
    _ = 0 := by rw [hkill_b, map_zero, map_zero]

/-- Proof of **Theorem 3.1 (`ab:point`)**: `ker(H¹(U, 𝒜) → H¹(k(c), 𝒜_c))` is finite. -/
theorem proof_theorem_3_1_ab_point (D : AbelianPointSpecData.{u}) :
    Finite D.sp_c.ker := by
  rcases ab_point_exponent_bound D with ⟨n, hn_pos, hn_kill⟩
  let K := D.kummerLevel n hn_pos
  -- Step 2a: ker(H¹(U, F) → H¹(k(c), F_c)) is finite
  have hkerF : Finite K.sp_F.ker := by
    let restr : K.sp_F.ker →+ K.H1_Ubar_F := K.hs_res_F.comp K.sp_F.ker.subtype
    have hrestr_ker : Finite restr.ker := by
      have hfin_sub : Finite { u : K.H1_U_F // u ∈ K.sp_F.ker ∧ K.hs_res_F u = 0 } :=
        finite_subtype_of_exists_lift (fun z : K.H1_Gal_FUbar => K.hs_infl_F (K.infl_Gal z))
          fun u => by
            rcases K.hs_exact_F u.1 u.2.2 with ⟨y, hy⟩
            have hres_k' : K.res_k' y = 0 := by
              apply K.eval_k'_inj
              rw [map_zero, ← K.eval_compat y, hy]
              have hsp : K.sp_F u.1 = 0 := u.2.1
              rw [hsp, map_zero]
            rcases K.infl_res_exact y hres_k' with ⟨z, hz⟩
            exact ⟨z, by rw [hz, hy]⟩
      let _ := hfin_sub
      exact Finite.of_injective
        (fun u : restr.ker => (⟨u.1.1, u.1.2, u.2⟩ : { u : K.H1_U_F // u ∈ K.sp_F.ker ∧ K.hs_res_F u = 0 }))
        fun a b h => Subtype.ext (Subtype.ext
          (congrArg (fun z : { u : K.H1_U_F // u ∈ K.sp_F.ker ∧ K.hs_res_F u = 0 } => z.1) h))
    have hrestr_range : Finite restr.range := Subtype.finite
    exact finite_of_finite_ker_of_finite_range restr hrestr_ker hrestr_range
  -- Step 2b: Kummer image of 𝒜_c(k(c))/n in H¹(k(c), F_c) is finite (by Mordell–Weil)
  have hkum_c_fin : Finite K.kummer_c_pts.range := by
    have hquot_fin : Finite (D.Ac_kc ⧸ nsmulSubgroup D.Ac_kc n) :=
      finite_quotient_nsmul_of_fg hn_pos
    let _ := hquot_fin
    let liftMap : (D.Ac_kc ⧸ nsmulSubgroup D.Ac_kc n) →+ K.H1_kc_Fc :=
      QuotientAddGroup.lift (nsmulSubgroup D.Ac_kc n) K.kummer_c_pts
        (fun _ ⟨P, hP⟩ => hP ▸ K.kummer_c_pts_kill_n P)
    exact finite_subtype_of_exists_lift liftMap fun ⟨z, P, hP⟩ =>
      ⟨QuotientAddGroup.mk P, hP⟩
  -- Step 2c: Preimage of this finite subgroup in H¹(U, F) is finite and surjects onto ker(sp_c)
  have hpre_fin : (K.sp_F ⁻¹' (K.kummer_c_pts.range : Set K.H1_kc_Fc)).Finite :=
    finite_preimage_of_finite_ker K.sp_F hkerF (Set.toFinite _)
  let _ : Finite (K.sp_F ⁻¹' (K.kummer_c_pts.range : Set K.H1_kc_Fc)) := hpre_fin.to_subtype
  exact finite_subtype_of_exists_lift
    (fun y : (K.sp_F ⁻¹' (K.kummer_c_pts.range : Set K.H1_kc_Fc)) => K.kummer_U y.1)
    fun x => by
      rcases K.kummer_U_surj_ntors x.1 (hn_kill x.1 x.2) with ⟨y, hy⟩
      have hy_mem : y ∈ K.sp_F ⁻¹' (K.kummer_c_pts.range : Set K.H1_kc_Fc) := by
        change K.sp_F y ∈ K.kummer_c_pts.range
        have hkc : K.kummer_c (K.sp_F y) = 0 := by
          rw [K.kummer_compat, hy]
          exact x.2
        exact K.kummer_c_exact (K.sp_F y) hkc
      exact ⟨⟨y, hy_mem⟩, hy⟩

/-! ## Proof of Lemma 3.3 (`ab:extend`) and Theorem 1.2 (`mainab`) -/

/-- Proof of **Lemma 3.3 (`ab:extend`)**: unique extension of locally integral classes on `U`
and vanishing on the smooth locus of any divisor where the class vanishes locally. -/
theorem proof_lemma_3_3_ab_extend (D : AbelianExtendData.{u})
    (x : D.H1_K_A) (hx : D.IsIntegral x) :
    (∃! u : D.H1_U_A, D.toGeneric u = x) ∧
    (∀ (u : D.H1_U_A), D.toGeneric u = x → ∀ v : D.Divisors, D.loc v x = 0 →
      D.restrictSmooth v u = 0) := by
  constructor
  · rcases D.hKA_torsion x with ⟨n, hn_pos, hnx⟩
    rcases D.kummer_K_surj n hn_pos x hnx with ⟨y, hy⟩
    have hunram : ∀ v : D.Divisors, ∃ w : D.H1_Rv_An n v, D.intToLoc_n n v w = D.loc_n n v y := by
      intro v
      rcases hx v with ⟨z, hz⟩
      have hnz : n • z = 0 := by
        apply D.intToLoc_inj v
        rw [map_zero, map_nsmul, hz, ← map_nsmul, hnx, map_zero]
      rcases D.kummer_Rv_surj n hn_pos v z hnz with ⟨w₁, hw₁⟩
      have hdiff_zero : D.kummer_Kv n hn_pos v (D.loc_n n v y - D.intToLoc_n n v w₁) = 0 := by
        rw [map_sub, D.kummer_loc_compat, hy, D.kummer_int_compat, hw₁, hz, sub_self]
      rcases D.proper_kummer_diff n hn_pos v _ hdiff_zero with ⟨w₂, hw₂⟩
      refine ⟨w₁ + w₂, ?_⟩
      rw [map_add, hw₂]
      abel
    rcases D.purity_extend n hn_pos y hunram with ⟨u_n, hu_n⟩
    refine ⟨D.kummer_U n hn_pos u_n, ?_, fun u' hu' => ?_⟩
    · dsimp only
      rw [D.kummer_generic_compat, hu_n, hy]
    · apply D.toGeneric_inj
      rw [hu', D.kummer_generic_compat, hu_n, hy]
  · intro u hu v hv
    have hRv : D.toRv v u = 0 := by
      apply D.intToLoc_inj v
      rw [map_zero, D.toRv_compat v u, hu, hv]
    apply D.smoothToGeneric_inj v
    rw [map_zero, D.restrictSmooth_compat v u, hRv, map_zero]

/-- Proof of **Theorem 1.2 (`mainab`)**: finiteness of `Sha_U(A)` on the smooth open
divisor interface `extData` and finiteness of the specialization kernel at `c ∈ U`. -/
theorem proof_theorem_1_2_mainab
    (extData : AbelianExtendData.{u}) (ptData : AbelianPointSpecData.{u})
    (hUA : extData.H1_U_A ≃+ ptData.H1_U_A) (v0 : extData.Divisors)
    (pointOnDiv0 : ∀ u : extData.H1_U_A,
      extData.restrictSmooth v0 u = 0 → ptData.sp_c (hUA u) = 0) :
    Finite { x : extData.H1_K_A // ∀ v : extData.Divisors, extData.loc v x = 0 } ∧
    Finite ptData.sp_c.ker := by
  have hsp_fin : Finite ptData.sp_c.ker := proof_theorem_3_1_ab_point ptData
  refine ⟨?_, hsp_fin⟩
  let _ := hsp_fin
  have hmap : ∀ x : { x : extData.H1_K_A // ∀ v : extData.Divisors, extData.loc v x = 0 },
      ∃ u : extData.H1_U_A, extData.toGeneric u = x.1 ∧ hUA u ∈ ptData.sp_c.ker := by
    intro x
    have hint : extData.IsIntegral x.1 := fun v =>
      ⟨0, (map_zero _).trans (x.2 v).symm⟩
    have hext := proof_lemma_3_3_ab_extend extData x.1 hint
    rcases hext.1 with ⟨u, hu, _⟩
    have hsm : extData.restrictSmooth v0 u = 0 := hext.2 u hu v0 (x.2 v0)
    exact ⟨u, hu, pointOnDiv0 u hsm⟩
  let φ : { x : extData.H1_K_A // ∀ v : extData.Divisors, extData.loc v x = 0 } → ptData.sp_c.ker :=
    fun x => ⟨hUA (hmap x).choose, (hmap x).choose_spec.2⟩
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ h
    have hu : (hmap x₁).choose = (hmap x₂).choose := hUA.injective (congrArg Subtype.val h)
    apply Subtype.ext
    rw [← (hmap x₁).choose_spec.1, ← (hmap x₂).choose_spec.1, hu]
  exact Finite.of_injective φ hφ_inj

end DiscreteSelmer.Proofs
