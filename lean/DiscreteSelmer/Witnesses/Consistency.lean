/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Defs.Core
public import DiscreteSelmer.Witnesses.SurfaceExamples
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DiscreteSelmer.Witnesses

universe u

/-!
# Joint-Consistency Witnesses (Version 1)

Explicit, kernel-verified witnesses proving non-vacuity and satisfiability for
21 of the 26 input structures declared in `DiscreteSelmer.Defs.Core` — using genuinely
nontrivial groups and rings (`ZMod 2`, `ℤ`, `ℚ`, `PowerSeries ℚ`, `LaurentSeries ℚ`, and
`Localization.AtPrime` subalgebras of `ℚ`) and strictly Lean's three standard foundations
(`propext`, `Classical.choice`, `Quot.sound`):
* Section 2 (5 of 10): `NumberFieldNormInputs`, `LocalPlaceData`, `LocalCurvePlaceData`,
  `AbelianPlaceFactor`, `VerticalSpreadingData` (`ℚ / ℚ`);
* Section 3 (8 of 8): `AbelianGeomBrauerData`, `FiniteLevelKummerData`,
  `AbelianPointSpecData` (with every group genuinely nontrivial, `ZMod 2` or `ℤ`),
  `AbelianExtendData`, `CohomologyInverseSystem`, `TateSpecializationData` (any `PSet`),
  `TateHilbertDensityData`, `DiscreteSelmerData`;
* Section 4 (8 of 8): `TorusDivisorModuleData`, `SemiabelianHyperplaneData`,
  `SemiabelianGeneralHyperplaneData`, `VerticalDVRTestData`, `FiniteChoicesData`
  (both `dimU = 2` and `dimU = 1, trdeg_k = 1` branches), `FiniteComponentShaInput`,
  `SolvableGroupData`, and `MainVarietyContext` (`trdeg_k = 0, dimX = 2` branch).

The five unwitnessed Section 2 structures (`CurvePullbackData`, `NumberFieldCurveData`,
`BranchLocalDVRData`, `QSevenDimTorusData`, `EverywhereGoodReductionData`) and the
low-transcendence-degree (`trdeg_k = 0, dimX = 1`) branch of `MainVarietyContext` are
not witnessed here.
-/

lemma two_smul_zmod2 (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  fin_cases x <;> decide

lemma norm_self_apply {E : Type*} [Field E] (x : E) : Algebra.norm E x = x := by
  have h := Algebra.norm_self E
  exact congrFun (congrArg DFunLike.coe h) x

/-! ## Section 3 Witnesses -/

/-- Nontrivial witness for `AbelianGeomBrauerData` (all groups `ZMod 2`, `invariantsIncl = id`,
`bidual = id`, `lerayLift = id`, `kummer2 = id`, `oneSubInv = 0` since `2 • x = 0` in `ZMod 2`). -/
abbrev witness_AbelianGeomBrauerData : AbelianGeomBrauerData.{0} where
  H1_Ubar_A_Gk := ZMod 2
  H1_U'bar_A_Gk := ZMod 2
  H1_U'bar_A := ZMod 2
  invariantsIncl := AddMonoidHom.id (ZMod 2)
  invariantsIncl_inj := Function.injective_id
  H1_U'bar_P_Gk := ZMod 2
  H2_Ybar_Gm_Gk := ZMod 2
  H1_U'bar_A2 := ZMod 2
  shrink := AddMonoidHom.id (ZMod 2)
  shrink_inj := Function.injective_id
  bidual := AddMonoidHom.id (ZMod 2)
  oneSubInv := 0
  oneSubInv_bidual := fun x => (two_smul_zmod2 x).symm
  lerayLift := AddMonoidHom.id (ZMod 2)
  lerayLift_inj := Function.injective_id
  kummer2 := AddMonoidHom.id (ZMod 2)
  kummer2_surj_two_tors := fun x _ => ⟨x, rfl⟩
  hH1_torsion := fun x => ⟨2, by decide, two_smul_zmod2 x⟩

/-- Nontrivial witness for `AbelianPointSpecData`: all group carriers (including `H1_k_L`,
`H1_k'_L`, `L`, `Ac_kc`, and all 7 finite-level Kummer groups at every `n > 0`) are
nontrivial (`ZMod 2` or `ℤ`), with zero `PUnit` groups. -/
abbrev witness_AbelianPointSpecData : AbelianPointSpecData.{0} where
  geom := witness_AbelianGeomBrauerData
  H1_U_A := ZMod 2
  H1_kc_Ac := ZMod 2
  sp_c := 0
  H1_k_M := ZMod 2
  hs_infl := AddMonoidHom.id (ZMod 2)
  hs_res := 0
  hs_exact := fun x _ => ⟨x, rfl⟩
  H1_k_B := ZMod 2
  H1_kc_B := ZMod 2
  H1_k_L := ZMod 2
  H1_k'_L := ZMod 2
  L := ZMod 2
  tau_star := AddMonoidHom.id (ZMod 2)
  to_L := 0
  trace_exact := fun y _ => ⟨y, rfl⟩
  d_L := 2
  hd_L := by decide
  res_L := 0
  cores_L := 0
  cores_res_L := fun z => (two_smul_zmod2 z).symm
  Gal_k'_idx := Fin 1
  eval_L :=
    { toFun := fun z _ => z
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  eval_L_inj := fun _ _ h => congrFun h 0
  eval_L_tors := fun z _ => ⟨2, by decide, two_smul_zmod2 z⟩
  r := 2
  hr := by decide
  deg_c := 2
  hdeg_c := by decide
  res_B := 0
  cores_B := 0
  cores_res_B := fun b => (two_smul_zmod2 b).symm
  tau_c_star := AddMonoidHom.id (ZMod 2)
  h_c_star := 0
  poincare_comp := fun b => (two_smul_zmod2 b).symm
  sp_tau_compat := fun _ => rfl
  Ac_kc := ℤ
  kummerLevel := fun _ _ =>
    { H1_U_F := ZMod 2
      H1_kc_Fc := ZMod 2
      H1_Ubar_F := ZMod 2
      H1_k_FUbar := ZMod 2
      H1_k'_FUbar := ZMod 2
      H1_k'_Fc := ZMod 2
      H1_Gal_FUbar := ZMod 2
      sp_F := 0
      hs_infl_F := AddMonoidHom.id (ZMod 2)
      hs_res_F := 0
      hs_exact_F := fun x _ => ⟨x, rfl⟩
      infl_Gal := AddMonoidHom.id (ZMod 2)
      res_k' := 0
      infl_res_exact := fun y _ => ⟨y, rfl⟩
      res_kc_k' := 0
      eval_k' := AddMonoidHom.id (ZMod 2)
      eval_k'_inj := Function.injective_id
      eval_compat := fun _ => rfl
      kummer_U := AddMonoidHom.id (ZMod 2)
      kummer_U_surj_ntors := fun x _ => ⟨x, rfl⟩
      kummer_c_pts := 0
      kummer_c := AddMonoidHom.id (ZMod 2)
      kummer_c_exact := fun z hz => ⟨0, hz.symm⟩
      kummer_c_pts_kill_n := fun _ => rfl
      kummer_compat := fun _ => rfl }

/-- Nontrivial witness for `AbelianExtendData` (`H¹(K, A) = H¹(U, 𝒜) = H¹(k(v), 𝒜_v) = ZMod 2`). -/
abbrev witness_AbelianExtendData : AbelianExtendData.{0} where
  H1_K_A := ZMod 2
  H1_U_A := ZMod 2
  toGeneric := AddMonoidHom.id (ZMod 2)
  toGeneric_inj := Function.injective_id
  hKA_torsion := fun x => ⟨2, by decide, two_smul_zmod2 x⟩
  Divisors := PUnit
  H1_Kv_A := fun _ => ZMod 2
  H1_Rv_A := fun _ => ZMod 2
  loc := fun _ => AddMonoidHom.id (ZMod 2)
  intToLoc := fun _ => AddMonoidHom.id (ZMod 2)
  intToLoc_inj := fun _ => Function.injective_id
  H1_K_An := fun _ => ZMod 2
  H1_U_An := fun _ => ZMod 2
  H1_Kv_An := fun _ _ => ZMod 2
  H1_Rv_An := fun _ _ => ZMod 2
  kummer_K := fun _ _ => AddMonoidHom.id (ZMod 2)
  kummer_K_surj := fun _ _ x _ => ⟨x, rfl⟩
  kummer_U := fun _ _ => AddMonoidHom.id (ZMod 2)
  toGeneric_n := fun _ _ => AddMonoidHom.id (ZMod 2)
  kummer_generic_compat := fun _ _ _ => rfl
  loc_n := fun _ _ => AddMonoidHom.id (ZMod 2)
  intToLoc_n := fun _ _ => AddMonoidHom.id (ZMod 2)
  kummer_Kv := fun _ _ _ => AddMonoidHom.id (ZMod 2)
  kummer_Rv := fun _ _ _ => AddMonoidHom.id (ZMod 2)
  kummer_Rv_surj := fun _ _ _ z _ => ⟨z, rfl⟩
  kummer_loc_compat := fun _ _ _ _ => rfl
  kummer_int_compat := fun _ _ _ _ => rfl
  proper_kummer_diff := fun _ _ _ d _ => ⟨d, rfl⟩
  purity_extend := fun _ _ y _ => ⟨y, rfl⟩
  toRv := fun _ => AddMonoidHom.id (ZMod 2)
  toRv_compat := fun _ _ => rfl
  H1_kv_Av := fun _ => ZMod 2
  resToKv := fun _ => AddMonoidHom.id (ZMod 2)
  H1_smooth_locus := fun _ => ZMod 2
  restrictSmooth := fun _ => AddMonoidHom.id (ZMod 2)
  smoothToGeneric := fun _ => AddMonoidHom.id (ZMod 2)
  smoothToGeneric_inj := fun _ => Function.injective_id
  restrictSmooth_compat := fun _ _ => rfl

/-- Witness for `TateSpecializationData PSet` for any prime set `PSet` (`A(K) = ℤ`,
`𝒜_c(k(c)) = ℤ`, `sp_pts = id`, `sysU.G n = ℤ / nℤ`, nontrivial `pointData`). -/
abbrev witness_TateSpecializationData (PSet : Set ℕ) : TateSpecializationData.{0} PSet where
  pointData := witness_AbelianPointSpecData
  A_K := ℤ
  sp_pts := AddMonoidHom.id ℤ
  sysU :=
    { G := fun n => ℤ ⧸ nsmulSubgroup ℤ n
      trans := fun hmn => modTransition ℤ hmn
      trans_self := fun _ x => QuotientAddGroup.induction_on x fun _ => rfl
      trans_comp := fun _ _ x => QuotientAddGroup.induction_on x fun _ => rfl }
  sysc :=
    { G := fun n => ℤ ⧸ nsmulSubgroup ℤ n
      trans := fun hmn => modTransition ℤ hmn
      trans_self := fun _ x => QuotientAddGroup.induction_on x fun _ => rfl
      trans_comp := fun _ _ x => QuotientAddGroup.induction_on x fun _ => rfl }
  sp_sys := fun _ => AddMonoidHom.id _
  sp_sys_compat := fun _ _ => rfl
  kumU_in := fun _ => AddMonoidHom.id _
  kumU_out := fun _ => 0
  kumU_in_inj := fun _ => Function.injective_id
  kumU_exact := fun _ x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  kumU_in_compat := fun _ _ _ _ => rfl
  kumU_out_compat := fun _ _ _ _ => Subtype.ext (smul_zero _)
  kumc_in := fun _ => AddMonoidHom.id _
  kumc_out := fun _ => 0
  kumc_in_inj := fun _ => Function.injective_id
  kumc_exact := fun _ x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  kumc_in_compat := fun _ _ _ _ => rfl
  kumc_out_compat := fun _ _ _ _ => Subtype.ext (smul_zero _)
  sp_kum_in_compat := fun _ _ => rfl
  sp_kum_out_compat := fun _ _ => rfl

/-- Nontrivial witness for `TateHilbertDensityData` (`A(K) = 𝒜_c(k(c)) = ℤ`,
simultaneous across all prime sets `PSet`). -/
abbrev witness_TateHilbertDensityData : TateHilbertDensityData.{0} where
  A_K := ℤ
  ClosedPoint := PUnit
  ZariskiOpen := PUnit
  memOpen := fun _ _ => True
  tateAt := fun _ PSet => witness_TateSpecializationData PSet
  A_K_eq := fun _ _ => AddEquiv.refl ℤ
  Ac_kc := fun _ => ℤ
  Ac_kc_eq := fun _ _ => AddEquiv.refl ℤ
  sp_pts := fun _ => AddMonoidHom.id ℤ
  sp_pts_compat := fun _ _ _ => rfl
  h_tors_inj := fun _ _ _ hx => hx
  hilbert_irred_point := fun ℓ _ _ =>
    ⟨PUnit.unit, trivial, ⟨id, Function.injective_id⟩,
      ℤ ⧸ nsmulSubgroup ℤ ℓ, ℤ ⧸ nsmulSubgroup ℤ ℓ, inferInstance, inferInstance,
      AddMonoidHom.id _, AddMonoidHom.id _, AddMonoidHom.id _,
      Function.injective_id, Function.injective_id, fun _ => rfl⟩

/-- Nontrivial witness for `DiscreteSelmerData`. -/
def witness_DiscreteSelmerData : DiscreteSelmerData.{0} where
  Sha_U_A := PUnit
  extData := witness_AbelianExtendData
  ptData := witness_AbelianPointSpecData
  hUA := AddEquiv.refl (ZMod 2)
  div0 := PUnit.unit
  pointOnDiv0 := fun _ _ => rfl
  shaEmbed := 0
  shaEmbed_inj := fun _ _ _ => rfl
  shaEmbed_loc_zero := fun _ _ => rfl
  DiscreteSelmerGroup := ZMod 2
  kummerImage := ⊤
  st_prop_3_7 := fun _ => rfl

/-! ## Section 4 Witnesses -/

/-- Helper: `PUnit →₀ ℤ` is finitely generated (isomorphic to `ℤ`). -/
instance instFG_punitFinsuppInt : AddGroup.FG (PUnit →₀ ℤ) :=
  AddGroup.fg_of_surjective (f := (Finsupp.singleAddHom PUnit.unit : ℤ →+ (PUnit →₀ ℤ))) fun f =>
    ⟨f PUnit.unit, by
      ext
      simp⟩

/-- Helper: trivial `DistribMulAction` of any group on any additive group. -/
@[instance_reducible]
def trivialDistribAction (G A : Type*) [Group G] [AddCommGroup A] : DistribMulAction G A where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_zero := fun _ => rfl
  smul_add := fun _ _ _ => rfl

/-- Helper: trivial `MulAction` of any group on `PUnit`. -/
@[instance_reducible]
def trivialPUnitAction (G : Type*) [Group G] : MulAction G PUnit where
  smul := fun _ x => x
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl

/-- Nontrivial witness for `TorusDivisorModuleData` (`F = Multiplicative (ZMod 2)`,
`M = M_l = M_E = M_L = ℤ`, `M_El = ZMod 2` via `0 → ℤ →[·2] ℤ → ZMod 2 → 0`,
`M_Rw = ℤ`, `M_Lw = ℤ × ℤ`, `VPrimes = Divisors = PUnit`). -/
noncomputable abbrev witness_TorusDivisorModuleData : TorusDivisorModuleData.{0} where
  F := Multiplicative (ZMod 2)
  M := ℤ
  instActM := trivialDistribAction _ _
  VPrimes := PUnit
  instActVPrimes := trivialPUnitAction _
  M_l := ℤ
  instActMl := trivialDistribAction _ _
  M_E := ℤ
  instActME := trivialDistribAction _ _
  M_El := ZMod 2
  instActMEl := trivialDistribAction _ _
  M_L := ℤ
  instActML := trivialDistribAction _ _
  M_P := PUnit
  instActMP := trivialDistribAction _ _
  M_Pic := PUnit →₀ ℤ
  instActMPic := trivialDistribAction _ _
  i_lE :=
    { toFun := fun n => 2 * n
      map_zero' := mul_zero 2
      map_add' := fun a b => mul_add 2 a b }
  i_lE_eqv := fun _ _ => rfl
  i_lE_inj := fun a b h => by
    change 2 * a = 2 * b at h
    linarith
  p_EEl := Int.castAddHom (ZMod 2)
  p_EEl_eqv := fun _ _ => rfl
  p_EEl_surj := fun x => ⟨x.val, by simp⟩
  exact_lEEl := fun x => by
    change (x : ZMod 2) = 0 ↔ ∃ y : ℤ, 2 * y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩
  i_EL := AddMonoidHom.id ℤ
  i_EL_eqv := fun _ _ => rfl
  i_EL_inj := Function.injective_id
  p_LP := 0
  p_LP_eqv := fun _ _ => rfl
  p_LP_surj := fun _ => ⟨0, rfl⟩
  exact_ELP := fun x => ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  i_PDiv := 0
  i_PDiv_eqv := fun _ _ => by
    ext
    rfl
  i_PDiv_inj := fun _ _ _ => rfl
  p_DivPic := AddMonoidHom.id (PUnit →₀ ℤ)
  p_DivPic_eqv := fun _ _ => by
    ext
    rfl
  p_DivPic_surj := Function.surjective_id
  exact_PDivPic := fun x => ⟨fun hx => ⟨PUnit.unit, hx.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  Div_H := fun _ => PUnit →₀ ℤ
  Pic_H := fun _ => PUnit →₀ ℤ
  divH_to_Pic := fun _ => AddMonoidHom.id _
  pullback_H := fun _ => AddMonoidHom.id _
  pullback_H_inv := fun _ _ _ => by
    ext
    rfl
  pullback_single := fun Q => ⟨Finsupp.single Q 1, rfl⟩
  principalLift_H := fun _ _ hd _ => ⟨0, by
    change (0 : PUnit →₀ ℤ) = _
    rw [hd]
    ext
    simp⟩
  Divisors := PUnit
  primeAbove := fun _ => PUnit.unit
  orbit_unique := fun Q => ⟨PUnit.unit, ⟨1, Subsingleton.elim _ Q⟩, fun v _ => Subsingleton.elim v _⟩
  M_Rw := fun _ => ℤ
  instActMRw := fun _ => trivialDistribAction _ _
  M_Lw := fun _ => ℤ × ℤ
  instActMLw := fun _ => trivialDistribAction _ _
  i_RwLw := fun _ => AddMonoidHom.inl ℤ ℤ
  i_RwLw_eqv := fun _ _ _ => rfl
  i_RwLw_inj := fun _ _ _ h => congrArg Prod.fst h
  val_Lw := fun _ => AddMonoidHom.snd ℤ ℤ
  val_Lw_eqv := fun _ _ _ => rfl
  split_Lw := fun _ => AddMonoidHom.inr ℤ ℤ
  split_Lw_eqv := fun _ _ _ => rfl
  val_split_Lw := fun _ _ => rfl
  exact_RwLwM := fun _ x =>
    ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨_, hu⟩ => by rw [← hu]; rfl⟩
  loc_ML := fun _ => AddMonoidHom.inl ℤ ℤ
  loc_ML_eqv := fun _ _ _ => rfl
  val_loc_compat := fun _ _ => rfl

/-- Helper: `GroupH1` of a group of exponent 2 acting trivially on a 2-torsion-free abelian group
is zero. -/
lemma groupH1_trivial_exp2_eq_zero {G A : Type u} [Group G] [AddCommGroup A]
    [DistribMulAction G A] (hsm : ∀ (g : G) (a : A), g • a = a)
    (hg2 : ∀ g : G, g * g = 1) (htf : ∀ a : A, a + a = 0 → a = 0)
    (t : GroupH1 G A) : t = 0 := by
  refine QuotientAddGroup.induction_on t fun c => ?_
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨0, fun g => ?_⟩
  have h11 : c.1 1 = c.1 1 + c.1 1 := by
    have h := c.2 1 1
    rw [mul_one, hsm] at h
    exact h
  have h1 : c.1 1 = 0 := by
    have := sub_eq_zero.mpr h11.symm
    simpa [add_sub_cancel_left] using this
  have hmul : c.1 g + c.1 g = 0 := by
    have h := c.2 g g
    rw [hg2 g, hsm, h1] at h
    exact h.symm
  rw [hsm, sub_self]
  exact htf (c.1 g) hmul

lemma zmod2_mul_self (g : Multiplicative (ZMod 2)) : g * g = 1 := by
  have hz : Multiplicative.toAdd g + Multiplicative.toAdd g = (0 : ZMod 2) := by
    rw [← two_nsmul]
    exact two_smul_zmod2 _
  exact Multiplicative.toAdd.injective (α := ZMod 2) hz

lemma witness_H1_Kv_T_eq_zero (v : witness_TorusDivisorModuleData.Divisors)
    (t : witness_TorusDivisorModuleData.H1_Kv_T v) : t = 0 := by
  let _ := witness_TorusDivisorModuleData.instActMLw v
  exact groupH1_trivial_exp2_eq_zero (fun _ _ => rfl)
    (fun g => Subtype.ext (zmod2_mul_self g.1))
    (fun a ha => Prod.ext (by have h := congrArg Prod.fst ha; change a.1 + a.1 = 0 at h; change a.1 = 0; linarith)
      (by have h := congrArg Prod.snd ha; change a.2 + a.2 = 0 at h; change a.2 = 0; linarith)) t

/-- Witness for `SemiabelianHyperplaneData` (`dimU = 2`, nontrivial `F = ℤ/2`, `H¹(K, S) = ZMod 2`). -/
noncomputable abbrev witness_SemiabelianHyperplaneData : SemiabelianHyperplaneData.{0} where
  dimU := 2
  hdimU := le_rfl
  torusU := witness_TorusDivisorModuleData
  torusD := witness_TorusDivisorModuleData
  abelianExt := witness_AbelianExtendData
  abelianPt := witness_AbelianPointSpecData
  hUA_eq := AddEquiv.refl (ZMod 2)
  divEquiv := Equiv.refl PUnit
  divD := PUnit.unit
  pointOnD_vanish := fun _ _ => rfl
  hstab_D := by
    ext g
    simp [MulAction.mem_stabilizer_iff]
  hF_eq :=
    { toFun := fun g => ⟨g, rfl⟩
      invFun := fun g => g.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  hMl_eq := AddEquiv.refl ℤ
  hMl_eq_eqv := fun _ _ => rfl
  constToRwD :=
    { toFun := fun n => 2 * n
      map_zero' := mul_zero 2
      map_add' := fun a b => mul_add 2 a b }
  constToRwD_eqv := fun _ _ => rfl
  constToRwD_compat := fun _ => rfl
  redRwD := AddMonoidHom.id ℤ
  redRwD_eqv := fun _ _ => rfl
  redRwD_const := fun _ => rfl
  H1_K_S := ZMod 2
  H1_Kv_S := fun _ => ZMod 2
  H1_Rv_S := fun _ => ZMod 2
  loc_S := fun _ => AddMonoidHom.id (ZMod 2)
  intToLoc_S := fun _ => AddMonoidHom.id (ZMod 2)
  T_to_S := 0
  S_to_A := AddMonoidHom.id (ZMod 2)
  exact_TSA := fun s hs => ⟨0, hs.symm⟩
  T_to_S_Kv := fun _ => 0
  T_to_S_Rv := fun _ => 0
  S_to_A_Kv := fun _ => AddMonoidHom.id (ZMod 2)
  S_to_A_Rv := fun _ => AddMonoidHom.id (ZMod 2)
  T_to_S_loc_compat := fun _ _ => rfl
  T_to_S_int_compat := fun _ _ => rfl
  S_to_A_loc_compat := fun _ _ => rfl
  S_to_A_int_compat := fun _ _ => rfl
  exact_TSA_Rv := fun _ z hz => ⟨0, hz.symm⟩
  proper_connect_int := fun v d _ => ⟨0, (map_zero _).trans (witness_H1_Kv_T_eq_zero v d).symm, rfl⟩
  A_RD := ℤ
  A_D_kD := ℤ
  red_AD := AddMonoidHom.id ℤ
  red_AD_ker_div := fun x hx => ⟨0, by rw [smul_zero]; exact hx.symm⟩
  connect_AD := 0
  locD_T_in_connect := fun d _ => ⟨0, (witness_H1_Kv_T_eq_zero PUnit.unit d).symm⟩

/-- Witness for `SemiabelianGeneralHyperplaneData` (`dimU = 2`, `N = 2`, shared ambient `ZMod 2`). -/
noncomputable def witness_SemiabelianGeneralHyperplaneData : SemiabelianGeneralHyperplaneData.{0} where
  dimU := 2
  hdimU := le_rfl
  N := 2
  hN := le_rfl
  H1_K_S := witness_SemiabelianHyperplaneData.H1_K_S
  integralS := witness_SemiabelianHyperplaneData.integralS
  Hyperplane := PUnit
  generalHyperplanes := Set.univ
  bertini_incidence_nonempty := fun _ => Set.univ_nonempty
  atHyperplane := fun _ _ => witness_SemiabelianHyperplaneData
  ambientEquiv := fun _ _ => AddEquiv.refl _
  ambientIntegral := fun _ _ _ hs => hs

/-- Witness for `VerticalDVRSharedUnifData` at any cocycle `c` over `witness_SemiabelianHyperplaneData`. -/
noncomputable def witness_VerticalDVRSharedUnifData (s : witness_SemiabelianHyperplaneData.torusU.Divisors)
    (c : @Cocycle1 witness_SemiabelianHyperplaneData.torusU.F
      witness_SemiabelianHyperplaneData.torusU.M_L _ _
      witness_SemiabelianHyperplaneData.torusU.instActML) :
    VerticalDVRSharedUnifData.{0} witness_SemiabelianHyperplaneData s c where
  M_Rhat := ℤ
  instActMRhat := trivialDistribAction _ _
  M_Jhat := ℤ × ℤ
  instActMJhat := trivialDistribAction _ _
  i_RJ := AddMonoidHom.inl ℤ ℤ
  i_RJ_eqv := fun _ _ => rfl
  i_RJ_inj := fun _ _ h => congrArg Prod.fst h
  val_J := AddMonoidHom.snd ℤ ℤ
  val_J_eqv := fun _ _ => rfl
  exact_RJM := fun x => ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨_, hu⟩ => by rw [← hu]; rfl⟩
  eval_c := 0
  RegularUnitsNearY := ℤ
  regToRw := AddMonoidHom.id ℤ
  regToRhat := AddMonoidHom.id ℤ
  unifSplit_Lw := AddMonoidHom.inr ℤ ℤ
  val_unifSplit_Lw := fun _ => rfl
  unifSplit_J := AddMonoidHom.inr ℤ ℤ
  val_unifSplit_J := fun _ => rfl
  cocycle_shared_unif := fun h => by
    have hzero : c.1 (h : witness_SemiabelianHyperplaneData.torusU.F) = 0 := by
      have h1 : c.1 (1 : witness_SemiabelianHyperplaneData.torusU.F) = 0 := by
        have hmul := c.2 (1 : witness_SemiabelianHyperplaneData.torusU.F) 1
        rw [one_mul] at hmul
        change c.1 1 = c.1 1 + c.1 1 at hmul
        linarith
      have hsq := c.2 (h : witness_SemiabelianHyperplaneData.torusU.F) h
      rw [zmod2_mul_self h.1, h1] at hsq
      change (0 : ℤ) = c.1 h.1 + c.1 h.1 at hsq
      linarith
    exact ⟨0, 0, by
      change (c.1 h.1, (0 : ℤ)) = ((0 : ℤ), 0) + (0, 0)
      rw [hzero]
      rfl, rfl⟩

/-- Witness for `VerticalDVRSchemeData` using the genuine scheme-level
`exampleSurfaceSpreadData` and `exampleRelativeEtaleDVR`. -/
noncomputable def witness_VerticalDVRSchemeData (s : witness_SemiabelianHyperplaneData.torusU.Divisors)
    (c : @Cocycle1 witness_SemiabelianHyperplaneData.torusU.F
      witness_SemiabelianHyperplaneData.torusU.M_L _ _
      witness_SemiabelianHyperplaneData.torusU.instActML) :
    VerticalDVRSchemeData.{0} (fun _ : PUnit => ZMod 2) witness_SemiabelianHyperplaneData
      (fun _ => PUnit.unit) (fun _ x => x) s c
      SurfaceExamples.exampleSurfaceSpreadData.cMap
      SurfaceExamples.exampleRelativeEtaleDVR PUnit.unit
      (witness_VerticalDVRSharedUnifData s c)
      (SurfaceSpreading.groupSchemeEtaleH1Over SurfaceExamples.exampleRelativeEtaleDVR.specToU
        SurfaceExamples.exampleSurfaceSpreadData.ext.S)
      (SurfaceSpreading.groupSchemeEtaleH1Over SurfaceExamples.exampleRelativeEtaleDVR.specFracToU
        SurfaceExamples.exampleSurfaceSpreadData.ext.S)
      (SurfaceSpreading.groupSchemeEtaleH1Over SurfaceExamples.exampleRelativeEtaleDVR.specToU
        SurfaceExamples.exampleSurfaceSpreadData.ext.A)
      (SurfaceSpreading.groupSchemeEtaleH1Over SurfaceExamples.exampleRelativeEtaleDVR.specFracToU
        SurfaceExamples.exampleSurfaceSpreadData.ext.A)
      (SurfaceSpreading.groupSchemeEtaleH1Over SurfaceExamples.exampleSurfaceSpreadData.cMap
        SurfaceExamples.exampleSurfaceSpreadData.ext.S)
      SurfaceExamples.exampleSurfaceSpreadData.zCover where
  intToLoc_RS := 0
  intToLoc_RA := 0
  intToLoc_RA_inj := fun a b _ =>
    (SurfaceExamples.subsingleton_groupSchemeEtaleH1Over_unit
      SurfaceExamples.exampleRelativeEtaleDVR.specToU).elim a b
  T_to_S_J := 0
  T_to_S_R := 0
  S_to_A_J := 0
  S_to_A_R := 0
  T_to_S_RJ_compat := fun _ => rfl
  S_to_A_RJ_compat := fun _ => rfl
  S_to_A_T_zero_J := fun _ => rfl
  exact_TSA_R := fun z _ => ⟨0,
    (SurfaceExamples.subsingleton_groupSchemeEtaleH1Over_unit
      SurfaceExamples.exampleRelativeEtaleDVR.specToU).elim _ z⟩
  proper_connect_R := fun d _ => ⟨0, by
    rw [map_zero]
    exact (@groupH1_trivial_exp2_eq_zero _ _ _ _ (witness_VerticalDVRSharedUnifData s c).instActMJhat
      (fun _ _ => rfl)
      (fun g => Subtype.ext (zmod2_mul_self g.1))
      (fun a ha => Prod.ext (by have h := congrArg Prod.fst ha; change a.1 + a.1 = 0 at h; change a.1 = 0; linarith)
        (by have h := congrArg Prod.snd ha; change a.2 + a.2 = 0 at h; change a.2 = 0; linarith)) d).symm⟩
  redToJ_S := 0
  redToJ_T_compat := fun _ _ => rfl
  ptJOf := fun _ => SurfaceExamples.exampleRelativeEtaleDVR.specFracToU
  ptJOf_comm := fun _ => CategoryTheory.Category.comp_id _
  pullbackR := fun _ _ => 0
  pullbackJ := fun _ _ => 0
  pullback_compat := fun _ _ _ => rfl
  redToJ_eval_compat := fun _ => rfl

/-- Witness for `FiniteChoicesData` (`dimU = 2` branch). -/
noncomputable abbrev witness_FiniteChoicesData : FiniteChoicesData.{0} where
  dimU := 2
  trdeg_k := 0
  hdimU_pos := by decide
  htrdeg_ge_two := by decide
  H1_K_S := witness_SemiabelianHyperplaneData.H1_K_S
  Divisors := PUnit
  H1_Kv_S := fun _ => witness_SemiabelianHyperplaneData.H1_Kv_S PUnit.unit
  loc := fun _ => witness_SemiabelianHyperplaneData.loc_S PUnit.unit
  C_Kv := fun _ => ZMod 2
  eval_z := fun _ x => x
  higherDim := fun _ =>
    ⟨witness_SemiabelianHyperplaneData, AddEquiv.refl _, PUnit.unit,
      AddMonoidHom.id _, fun a _ _ => ⟨a, rfl⟩, fun _ => rfl⟩
  curveCase := fun h => by omega

/-- Witness for `FiniteChoicesData` (`dimU = 1, trdeg_k = 1` curve branch). -/
noncomputable def witness_FiniteChoicesData_curve : FiniteChoicesData.{0} where
  dimU := 1
  trdeg_k := 1
  hdimU_pos := by decide
  htrdeg_ge_two := by decide
  H1_K_S := ZMod 2
  Divisors := PUnit
  H1_Kv_S := fun _ => ZMod 2
  loc := fun _ => AddMonoidHom.id (ZMod 2)
  C_Kv := fun _ => ZMod 2
  eval_z := fun _ x => x
  higherDim := fun h => by omega
  curveCase := fun _ =>
    ⟨witness_AbelianExtendData, witness_AbelianPointSpecData, AddEquiv.refl _,
      PUnit.unit, AddMonoidHom.id (ZMod 2), fun _ => 0, witness_SemiabelianHyperplaneData,
      SurfaceExamples.exampleSurfaceSpreadData, AddEquiv.refl (ZMod 2), PUnit.unit, 0,
      fun _ => PUnit.unit, fun _ => AddMonoidHom.id (ZMod 2), fun _ x => x, PUnit, ⟨PUnit.unit⟩,
      fun _ => PUnit.unit,
      fun a _ => ⟨fun _ => ⟨a, rfl⟩, fun _ _ => ⟨0, rfl⟩⟩,
      fun _ hs => hs,
      fun _ => rfl,
      fun d _ => witness_SemiabelianHyperplaneData.locD_T_in_connect d rfl,
      fun w => Or.inl ⟨PUnit.unit, Subsingleton.elim _ w⟩,
      fun _ _ => rfl,
      fun _ _ => rfl,
      fun _ _ c _ _ _ _ _ =>
        ⟨⟨_, _, _, SurfaceExamples.exampleRelativeEtaleDVR, PUnit.unit,
          witness_VerticalDVRSharedUnifData PUnit.unit c,
          witness_VerticalDVRSchemeData PUnit.unit c⟩⟩⟩

/-- Witness for `FiniteComponentShaInput` (`PUnit` trivial component cohomology). -/
def witness_FiniteComponentShaInput :
    FiniteComponentShaInput.{0} PUnit PUnit.unit (fun _ : PUnit => PUnit)
      (fun _ => PUnit.unit) (fun _ _ => PUnit.unit) where
  splitGroup := fun _ => PUnit
  splitSet := fun _ => PUnit
  decompSubgroup := fun _ => ⊤
  fibre_transitive := fun _ _ _ _ => ⟨1, rfl⟩
  local_fixed_point := fun _ _ => ⟨PUnit.unit, fun _ => rfl⟩
  global_point_trivial := fun _ _ => rfl

/-- Witness for `SolvableGroupData` (`dimX = 2`, `H¹(K, G) = ZMod 2`). -/
noncomputable abbrev witness_SolvableGroupData : SolvableGroupData.{0} where
  dimX := 2
  trdeg_k := 0
  hdimX_pos := by decide
  htrdeg_ge_two := by decide
  H1_K_G := witness_FiniteChoicesData.H1_K_S
  base_G := 0
  Divisors := PUnit
  H1_Kv_G := fun _ => witness_FiniteChoicesData.H1_K_S
  base_Kv := fun _ => 0
  loc_G := fun _ x => x
  twistAt := fun α =>
    ⟨witness_FiniteChoicesData, witness_FiniteChoicesData.H1_K_S,
      fun _ => witness_FiniteChoicesData.H1_K_S,
      fun _ => witness_FiniteChoicesData.H1_K_S,
      fun _ => 0,
      fun _ x => x,
      fun _ x => x,
      PUnit, PUnit.unit,
      fun _ => PUnit, fun _ => PUnit.unit, fun _ _ => PUnit.unit,
      witness_FiniteComponentShaInput,
      Equiv.addRight (-α),
      fun _ => PUnit.unit,
      fun _ _ => PUnit.unit,
      id,
      fun _ x => x,
      fun _ c => c,
      id,
      fun _ x => x,
      fun _ => witness_FiniteChoicesData.H1_K_S,
      fun _ => 0,
      fun β => Equiv.addRight (-β),
      fun _ x => x,
      fun _ => PUnit,
      fun _ => inferInstance,
      fun β => Equiv.addRight (-β),
      fun _ _ => 0,
      fun x hx _ => by
        change x + (-α) = 0
        rw [hx PUnit.unit, add_neg_cancel],
      fun _ => rfl,
      fun _ _ => rfl,
      fun x _ => ⟨x, rfl⟩,
      fun _ _ => rfl,
      fun _ y hy => ⟨y, rfl⟩,
      fun _ _ => rfl,
      fun _ _ => rfl,
      fun β => add_neg_cancel β,
      fun _ _ => rfl,
      fun _ _ h => ⟨PUnit.unit, h.symm⟩⟩

/-- Witness for `MainVarietyContext` (`trdeg_k = 0`, `dimX = 2`, `trdeg_ℚ K = 2`,
with ambient `CommGroup` `Multiplicative (ZMod 2)` on torus cohomology). -/
noncomputable def witness_MainVarietyContext : MainVarietyContext.{0} where
  trdeg_k := 0
  dimX := 2
  hdimX_pos := by decide
  SolvableGroup := PUnit
  solvH1 := fun _ => Multiplicative (ZMod 2)
  solvDiv := witness_SolvableGroupData.Divisors
  solvLocH1 := fun _ _ => Multiplicative (ZMod 2)
  solvLoc := fun _ _ x => x
  solvBase := fun _ => 1
  solvableDataOfTrdeg := fun _ _ =>
    ⟨witness_SolvableGroupData, Multiplicative.toAdd, Equiv.refl _,
      fun _ => Multiplicative.toAdd, fun _ _ => rfl⟩
  AbelianNormTorus := PUnit
  torusAsSolvable := fun _ => PUnit.unit
  torusH1CommGroup := fun _ => inferInstance
  torusLocCommGroup := fun _ _ => inferInstance
  torusBase_one := fun _ => rfl
  torusLoc_one := fun _ _ => rfl
  torusLoc_mul := fun _ _ _ _ => rfl
  curveCompletion := fun _ h => by omega

/-! ## Section 2 Concrete Number-Field, Complete-DVR, and Spreading-Out DVR Witnesses -/

/-- Polymorphic witness for `NumberFieldNormInputs E E m` over any number field `E` and `m > 0`. -/
noncomputable def witness_NumberFieldNormInputs_self (E : Type u) [Field E] [NumberField E]
    (m : ℕ) (hm : 0 < m) : NumberFieldNormInputs.{u} E E m where
  hm := hm
  B := PUnit
  galIso :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => AlgEquiv.refl
      left_inv := fun σ => by
        ext x
        exact (AlgEquiv.commutes σ x).symm
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  hexp := fun _ => rfl
  Places := PUnit
  localNorm := fun _ => ⊤
  global_le_local := fun _ _ _ => trivial
  decompGroup := fun _ => ⊤
  localReciprocity := fun _ => 1
  localReciprocity_ker_le := fun _ _ _ => trivial
  knot_finite := by
    have hsub : Subsingleton ((iInf (fun _ : PUnit => (⊤ : Subgroup Eˣ)) : Subgroup Eˣ) ⧸
        (normSubgroup E E).subgroupOf (iInf (fun _ : PUnit => (⊤ : Subgroup Eˣ)) : Subgroup Eˣ)) := by
      refine ⟨fun a b => ?_⟩
      refine QuotientGroup.induction_on a fun x => QuotientGroup.induction_on b fun y => ?_
      rw [QuotientGroup.eq]
      change (x⁻¹ * y : Eˣ) ∈ normSubgroup E E
      refine ⟨x⁻¹ * y, ?_⟩
      apply Units.ext
      exact norm_self_apply _
    infer_instance
  tateDualEmbed := 0
  tateDualEmbed_inj := fun f g _ => by
    have hsub : Subsingleton ((iInf (fun _ : PUnit => (⊤ : Subgroup Eˣ)) : Subgroup Eˣ) ⧸
        (normSubgroup E E).subgroupOf (iInf (fun _ : PUnit => (⊤ : Subgroup Eˣ)) : Subgroup Eˣ)) := by
      refine ⟨fun a b => ?_⟩
      refine QuotientGroup.induction_on a fun u => QuotientGroup.induction_on b fun v => ?_
      rw [QuotientGroup.eq]
      change (u⁻¹ * v : Eˣ) ∈ normSubgroup E E
      refine ⟨u⁻¹ * v, ?_⟩
      apply Units.ext
      exact norm_self_apply _
    apply AddMonoidHom.ext
    intro x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx, map_zero, map_zero]

/-- Witness for `NumberFieldNormInputs ℚ ℚ 2`. -/
noncomputable def witness_NumberFieldNormInputs : NumberFieldNormInputs.{0} ℚ ℚ 2 :=
  witness_NumberFieldNormInputs_self ℚ 2 (by decide)

/-- Concrete witness for `LocalPlaceData ℚ ℚ`. -/
noncomputable def witness_LocalPlaceData : LocalPlaceData.{0} ℚ ℚ where
  Kv := ℚ
  Iw := PUnit
  Lw := fun _ => ℚ
  norm_compat := fun x => by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    rfl

/-- Any characteristic-zero field ring-isomorphic to `ℚ` is finite-dimensional over `ℚ`. -/
lemma finiteDimensional_of_ringEquiv_rat {K : Type*} [Field K] [CharZero K] (e : K ≃+* ℚ) :
    FiniteDimensional ℚ K := by
  refine ⟨⟨{1}, eq_top_iff.2 fun y _ => ?_⟩⟩
  rw [Finset.coe_singleton, Submodule.mem_span_singleton]
  refine ⟨e y, ?_⟩
  rw [Rat.smul_def, mul_one]
  exact e.injective (map_ratCast e (e y))

/-- `ResidueField (PowerSeries ℚ)` has characteristic zero and is 1-dimensional over `ℚ`. -/
instance instCharZero_residueFieldPowerSeriesRat :
    CharZero (IsLocalRing.ResidueField (PowerSeries ℚ)) :=
  (RingHom.charZero_iff (PowerSeries.residueFieldOfPowerSeries (k := ℚ)).toRingHom.injective).2
    inferInstance

instance instNumberField_residueFieldPowerSeriesRat :
    NumberField (IsLocalRing.ResidueField (PowerSeries ℚ)) where
  to_charZero := inferInstance
  to_finiteDimensional :=
    finiteDimensional_of_ringEquiv_rat (PowerSeries.residueFieldOfPowerSeries (k := ℚ))

/-- Concrete complete-DVR witness for `LocalCurvePlaceData 2` using `PowerSeries ℚ`
and `LaurentSeries ℚ` (`e_v = 1`, residue field `≃+* ℚ`). -/
noncomputable def witness_LocalCurvePlaceData : LocalCurvePlaceData.{0} 2 where
  Rv := PowerSeries ℚ
  instCompleteRv := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  Kv := LaurentSeries ℚ
  Lw := LaurentSeries ℚ
  Ow := PowerSeries ℚ
  alg_compat := fun _ => rfl
  e_v := 1
  he_v_pos := by decide
  hm_pos := by decide
  hcomm_loc := ⟨⟨fun σ τ => by
    have hσ : σ = 1 := AlgEquiv.ext fun y => σ.commutes y
    have hτ : τ = 1 := AlgEquiv.ext fun y => τ.commutes y
    rw [hσ, hτ]⟩⟩
  hexp_loc := fun σ => by
    have h1 : σ = 1 := AlgEquiv.ext fun y => σ.commutes y
    rw [h1, one_pow]
  inertiaGen := AlgEquiv.refl
  inertiaGen_order := orderOf_one
  unitNorm := MonoidHom.id (PowerSeries ℚ)ˣ
  unitNorm_compat := fun u => by
    apply Units.ext
    exact (norm_self_apply (algebraMap (PowerSeries ℚ) (LaurentSeries ℚ) (u : PowerSeries ℚ))).symm
  unitNorm_residue := fun u => by
    rw [pow_one, norm_self_apply]
    rfl
  residueInputs :=
    witness_NumberFieldNormInputs_self (IsLocalRing.ResidueField (PowerSeries ℚ)) 2 (by decide)

/-- Concrete `LocalPlaceData ℚ ℚ` with chosen local target field `LaurentSeries ℚ`, plus
matching `AbelianPlaceFactor ℚ ℚ 2` witnessed by `witness_LocalCurvePlaceData`. -/
noncomputable abbrev witness_LocalPlaceData_laurent : LocalPlaceData.{0} ℚ ℚ where
  Kv := LaurentSeries ℚ
  Iw := PUnit
  Lw := fun _ => LaurentSeries ℚ
  norm_compat := fun x => by
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.prod_singleton]
    rw [norm_self_apply, norm_self_apply]

noncomputable def witness_AbelianPlaceFactor :
    AbelianPlaceFactor.{0} ℚ ℚ 2 witness_LocalPlaceData_laurent where
  factorPlace := witness_LocalCurvePlaceData
  factorIndex := PUnit.unit
  factorIsoKv := RingEquiv.refl (LaurentSeries ℚ)
  factorIsoLw := RingEquiv.refl (LaurentSeries ℚ)
  factorIso_compat := fun _ => rfl
  primeUnitInRv := fun p hp =>
    Units.map PowerSeries.C.toMonoidHom (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero))
  primeUnitInRv_compat := fun p _ => by
    change algebraMap (PowerSeries ℚ) (LaurentSeries ℚ) (PowerSeries.C (p : ℚ)) =
      algebraMap ℚ (LaurentSeries ℚ) (p : ℚ)
    simp only [map_natCast]

/-- Helper: `Ideal.span {(p : ℤ)}` is a nonzero prime ideal for every `p.Prime`. -/
lemma intSpanPrime_isPrime (p : ℕ) (hp : p.Prime) : (Ideal.span {(p : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp)

lemma intSpanPrime_ne_bot (p : ℕ) (hp : p.Prime) : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
  simp [hp.ne_zero]

/-- Localization of `ℤ` at `(p)` realized as a concrete subalgebra of `ℚ`. -/
noncomputable abbrev IntLocalSubalgebra (p : ℕ) (hp : p.Prime) : Subalgebra ℤ ℚ :=
  letI : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
  Localization.subalgebra.ofField ℚ (Ideal.span {(p : ℤ)}).primeCompl
    (Ideal.span {(p : ℤ)}).primeCompl_le_nonZeroDivisors

/-- Concrete spreading-out DVR witness for `VerticalSpreadingData ℚ ℚ` using the
localization of `ℤ` at `(p)` inside `ℚ` at every rational prime `p`. -/
noncomputable def witness_VerticalSpreadingData : VerticalSpreadingData.{0} ℚ ℚ where
  badPrimes := ∅
  Rp := fun p hp _ => IntLocalSubalgebra p hp
  instDVRRp := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
      (intSpanPrime_ne_bot p hp) (IntLocalSubalgebra p hp)
  instFracRpK := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Ideal.span {(p : ℤ)}).primeCompl (IntLocalSubalgebra p hp) ℚ
  Sp := fun p hp _ => IntLocalSubalgebra p hp
  instDVRSp := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
      (intSpanPrime_ne_bot p hp) (IntLocalSubalgebra p hp)
  instFracSpL := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
      (Ideal.span {(p : ℤ)}).primeCompl (IntLocalSubalgebra p hp) ℚ
  instAlgRpSp := fun p hp _ => Algebra.id (IntLocalSubalgebra p hp)
  instTowerRpSpL := fun p hp _ => IsScalarTower.left (IntLocalSubalgebra p hp)
  instTowerRpKL := fun _ _ _ => IsScalarTower.right
  hSp_integral := fun _ _ _ => ⟨fun x => isIntegral_algebraMap (x := x)⟩
  hp_unif_down := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    have : IsDiscreteValuationRing (IntLocalSubalgebra p hp) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
        (intSpanPrime_ne_bot p hp) (IntLocalSubalgebra p hp)
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)})
      (IntLocalSubalgebra p hp)
    rw [Ideal.map_span, Set.image_singleton] at hmap
    simpa only [eq_comm, map_natCast] using hmap
  hp_unif_up := fun p hp _ => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    have : IsDiscreteValuationRing (IntLocalSubalgebra p hp) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
        (intSpanPrime_ne_bot p hp) (IntLocalSubalgebra p hp)
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {(p : ℤ)})
      (IntLocalSubalgebra p hp)
    rw [Ideal.map_span, Set.image_singleton] at hmap
    simpa only [eq_comm, map_natCast] using hmap
  hq_unit := fun p hp _ q hq hne => by
    have : (Ideal.span {(p : ℤ)}).IsPrime := intSpanPrime_isPrime p hp
    have hq_not_mem : (q : ℤ) ∉ Ideal.span {(p : ℤ)} := by
      rw [Ideal.mem_span_singleton, Int.ofNat_dvd]
      intro hdvd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).1 hdvd).symm
    have hu := IsLocalization.map_units (IntLocalSubalgebra p hp)
      (⟨(q : ℤ), hq_not_mem⟩ : (Ideal.span {(p : ℤ)}).primeCompl)
    simpa only [map_natCast] using hu

end DiscreteSelmer.Witnesses
