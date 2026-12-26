/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Defs.Core
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth

@[expose] public section

/-!
# Concrete Compiled Examples of All Four Surface-Spreading Scheme Objects (Proposition 4.3)

Constructs concrete, non-vacuous, kernel-checked examples in pure Mathlib `v4.35.0` of every
scheme-level definition in `DiscreteSelmer.Defs.SurfaceSpreading`:

1. `exampleCurveQ`: the smooth geometrically integral affine line `B = 𝔸¹_ℚ` over `ℚ`;
2. `exampleSurfaceQ`: the smooth quasi-projective surface `𝒰 = 𝔸¹_B ⟶ B` with geometrically
   integral curve fibres, proving `IsQuasiProjectiveOver` via the open immersion `𝔸¹_B ↪ ℙ¹_B`;
3. `exampleSemiabelian`: the semiabelian scheme `1 → 𝔾_{m,𝒰} → 𝔾_{m,𝒰} → 0_𝒰 → 1` over `𝒰`;
4. Concrete synthesized `AddCommGroup` instances on genuine étale cohomology `groupSchemeEtaleH1`
   and `groupSchemeEtaleH1Over` (`H¹(𝒰_et, 𝔾_{m,𝒰})` and `H¹(C, S_C)`);
5. `exampleRelativeEtaleDVR` and a compiled application of `valuative_extend_over_dvr`: the relative étale coordinate `t = X`
   at the origin `y = (T, X) ∈ 𝒰_s` (`s = (T) ∈ B`), whose zero-locus local ring
   `R = Localization.AtPrime p_y.asIdeal ≃ ℚ[T]_{(T)}` is proved to be a DVR, together with a
   concrete valuative-criterion extension over `Spec R`.
-/

namespace DiscreteSelmer.Witnesses.SurfaceExamples

open CategoryTheory Limits Opposite AlgebraicGeometry MonObj CartesianMonoidalCategory
open DiscreteSelmer.SurfaceSpreading
open scoped MonoidalCategory CategoryTheory.MonObj

/-! ## 1. Concrete Smooth Geometrically Integral Curve `B = 𝔸¹_ℚ` -/

/-- Concrete example of `SmoothCurveOver ℚ`: the affine line `𝔸¹_ℚ = 𝔸(ULift (Fin 1); Spec ℚ)`. -/
noncomputable def exampleCurveQ : SmoothCurveOver ℚ where
  B := 𝔸(ULift.{0} (Fin 1); Spec ↧ℚ)
  toBase := 𝔸(ULift.{0} (Fin 1); Spec ↧ℚ) ↘ Spec ↧ℚ

/-! ## 2. Concrete Smooth Quasi-Projective Surface `𝒰 = 𝔸¹_B ⟶ B` (Embedded Openly in `ℙ¹_B`) -/

section AffineLineInProj1

attribute [local instance] MvPolynomial.gradedAlgebra

private abbrev P1Graded :=
  MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)

private lemma x0_mem_deg1 :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) (ULift.{0} ℤ)) ∈ P1Graded 1 := by
  simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using
    (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2))

/-- Ring equivalence `MvPolynomial (ULift (Fin 1)) (ULift ℤ) ≃+* HomogeneousLocalization.Away P1Graded X₀`
identifying the standard affine chart `D_+(X₀) ⊆ ℙ¹_ℤ` with `𝔸¹_ℤ` via `X ↦ X₁ / X₀`. -/
private noncomputable def aff1EquivAwayX0 :
    MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ) ≃+*
      HomogeneousLocalization.Away P1Graded (MvPolynomial.X (0 : Fin 2)) := by
  let A := HomogeneousLocalization.Away P1Graded (MvPolynomial.X (0 : Fin 2))
  let x0 : MvPolynomial (Fin 2) (ULift.{0} ℤ) := MvPolynomial.X 0
  let x1 : MvPolynomial (Fin 2) (ULift.{0} ℤ) := MvPolynomial.X 1
  have hx0 : x0 ∈ P1Graded 1 := x0_mem_deg1
  have hx1 : x1 ∈ P1Graded 1 := by
    simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using
      (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (1 : Fin 2))
  let t : A := HomogeneousLocalization.mk ⟨1, ⟨x1, hx1⟩, ⟨x0, hx0⟩, Submonoid.mem_powers x0⟩
  let toFun : MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ) →+* A :=
    MvPolynomial.eval₂Hom ((Int.castRingHom A).comp (ULift.ringEquiv (R := ℤ)).toRingHom) (fun _ => t)
  let ev : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ) :=
    MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin 2 => if i = 0 then 1 else MvPolynomial.X (ULift.up 0))
  have hev_x0 : ev x0 = 1 := by simp [ev, x0]
  have hev_x1 : ev x1 = MvPolynomial.X (ULift.up 0) := by simp [ev, x1]
  have hev_submonoid : ∀ y : Submonoid.powers x0, IsUnit (ev y.1) := by
    rintro ⟨s, ⟨n, rfl⟩⟩
    rw [map_pow, hev_x0, one_pow]
    exact isUnit_one
  let evLoc : Localization.Away x0 →+* MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ) :=
    IsLocalization.lift (M := Submonoid.powers x0) hev_submonoid
  let valHom : A →+* Localization.Away x0 :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := HomogeneousLocalization.val_mul
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := HomogeneousLocalization.val_add }
  let invFun : A →+* MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ) := evLoc.comp valHom
  have hLeft : invFun.comp toFun = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      cases c with | up z =>
      change invFun (toFun (MvPolynomial.C (ULift.up z))) = MvPolynomial.C (ULift.up z)
      induction z using Int.induction_on with
      | zero =>
        change invFun (toFun (MvPolynomial.C (0 : ULift.{0} ℤ))) = MvPolynomial.C (0 : ULift.{0} ℤ)
        simp
      | succ k ih =>
        have hstep : ULift.up ((k : ℤ) + 1) = ULift.up (k : ℤ) + (1 : ULift.{0} ℤ) := rfl
        rw [hstep, map_add, map_one, map_add, map_one, map_add, map_one, ih]
      | pred k ih =>
        have hstep : ULift.up (-(k : ℤ) - 1) = ULift.up (-(k : ℤ)) - (1 : ULift.{0} ℤ) := rfl
        rw [hstep, map_sub, map_one, map_sub, map_one, map_sub, map_one, ih]
    · intro i
      cases i with | up j =>
      fin_cases j
      change invFun (toFun (MvPolynomial.X (ULift.up 0))) = MvPolynomial.X (ULift.up 0)
      have ht_eq : toFun (MvPolynomial.X (ULift.up 0)) = t := by simp [toFun]
      rw [ht_eq]
      have hval_t : valHom t = IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩ := by
        change t.val = _
        rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
      change evLoc (valHom t) = MvPolynomial.X (ULift.up 0)
      rw [hval_t]
      exact (IsLocalization.lift_mk'_spec (M := Submonoid.powers x0) hev_submonoid x1
        (MvPolynomial.X (ULift.up 0)) ⟨x0, Submonoid.mem_powers x0⟩).mpr (by simp [hev_x0, hev_x1])
  have hRight : toFun.comp invFun = RingHom.id _ := by
    ext a
    obtain ⟨⟨d, ⟨num, hnum⟩, ⟨den, hden⟩, hmem⟩, rfl⟩ := HomogeneousLocalization.mk_surjective a
    obtain ⟨k, hk⟩ := hmem
    have hden_eq : den = x0 ^ k := hk.symm
    subst hden_eq
    let sPow : Submonoid.powers x0 := ⟨x0 ^ k, ⟨k, rfl⟩⟩
    have hval_mk : valHom (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨x0 ^ k, hden⟩, sPow.2⟩) =
        IsLocalization.mk' (Localization.Away x0) num sPow := by
      change (HomogeneousLocalization.mk _).val = _
      rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    change valHom (toFun (evLoc (valHom (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨x0 ^ k, hden⟩, sPow.2⟩)))) =
      (HomogeneousLocalization.mk ⟨d, ⟨num, hnum⟩, ⟨x0 ^ k, hden⟩, sPow.2⟩).val
    rw [hval_mk]
    have hev_mk : evLoc (IsLocalization.mk' (Localization.Away x0) num sPow) = ev num :=
      (IsLocalization.lift_mk'_spec (M := Submonoid.powers x0) hev_submonoid num (ev num) sPow).mpr
        (by simp [sPow, map_pow, hev_x0])
    rw [hev_mk, HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
    by_cases hnum0 : num = 0
    · subst hnum0
      simp
    · have hdk : d = k := by
        have hx0k_deg : x0 ^ k ∈ P1Graded k := by
          simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using
            (MvPolynomial.isHomogeneous_X (ULift.{0} ℤ) (0 : Fin 2)).pow k
        have _ : IsDomain (ULift.{0} ℤ) := (ULift.ringEquiv (R := ℤ)).toMulEquiv.isDomain ℤ
        have hne0 : x0 ^ k ≠ 0 := pow_ne_zero k (MvPolynomial.X_ne_zero 0)
        have h1 : (x0 ^ k).IsHomogeneous d := by
          simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using hden
        have h2 : (x0 ^ k).IsHomogeneous k := by
          simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using hx0k_deg
        exact h1.inj_right h2 hne0
      subst hdk
      rw [IsLocalization.eq_mk'_iff_mul_eq]
      change valHom (toFun (ev num)) * algebraMap _ (Localization.Away x0) (x0 ^ d) =
        algebraMap _ (Localization.Away x0) num
      have hnum_hom : num.IsHomogeneous d := by
        simpa [P1Graded, MvPolynomial.mem_homogeneousSubmodule] using hnum
      conv_lhs => rw [MvPolynomial.as_sum num]
      conv_rhs => rw [MvPolynomial.as_sum num]
      rw [map_sum, map_sum, map_sum, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_deg : m 0 + m 1 = d := by
        have hdeg := hnum_hom (MvPolynomial.mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hdeg
      have hev_mon : ev (MvPolynomial.monomial m (num.coeff m)) =
          MvPolynomial.C (num.coeff m) * (MvPolynomial.X (ULift.up 0)) ^ (m 1) := by
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C,
          Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [ev]
      rw [hev_mon, map_mul, map_pow, map_mul, map_pow]
      have hC : valHom (toFun (MvPolynomial.C (num.coeff m))) =
          algebraMap (MvPolynomial (Fin 2) (ULift.{0} ℤ)) (Localization.Away x0)
            (MvPolynomial.C (num.coeff m)) := by
        cases num.coeff m with | up z =>
        induction z using Int.induction_on with
        | zero =>
          change valHom (toFun (MvPolynomial.C (0 : ULift.{0} ℤ))) =
            algebraMap _ _ (MvPolynomial.C (0 : ULift.{0} ℤ))
          simp
        | succ k ih =>
          have hstep : ULift.up ((k : ℤ) + 1) = ULift.up (k : ℤ) + (1 : ULift.{0} ℤ) := rfl
          rw [hstep, map_add, map_one, map_add, map_one, map_add, map_one, map_add, map_one,
            map_add, map_one, ih]
        | pred k ih =>
          have hstep : ULift.up (-(k : ℤ) - 1) = ULift.up (-(k : ℤ)) - (1 : ULift.{0} ℤ) := rfl
          rw [hstep, map_sub, map_one, map_sub, map_one, map_sub, map_one, map_sub, map_one,
            map_sub, map_one, ih]
      have ht : valHom (toFun (MvPolynomial.X (ULift.up 0))) =
          IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩ := by
        have ht_eq : toFun (MvPolynomial.X (ULift.up 0)) = t := by simp [toFun]
        rw [ht_eq]
        change t.val = _
        rw [HomogeneousLocalization.val_mk, Localization.mk_eq_mk']
      rw [hC, ht]
      have hpow_mk : (IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩) ^ (m 1) *
          algebraMap _ (Localization.Away x0) (x0 ^ d) =
          algebraMap _ (Localization.Away x0) (x0 ^ (m 0) * x1 ^ (m 1)) := by
        have hsub : x0 ^ d = x0 ^ (m 0) * x0 ^ (m 1) := by rw [← pow_add, hm_deg]
        rw [hsub, map_mul, ← _root_.mul_assoc]
        have hcancel : (IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩) ^ (m 1) *
            algebraMap _ (Localization.Away x0) (x0 ^ (m 1)) =
            algebraMap _ (Localization.Away x0) (x1 ^ (m 1)) := by
          rw [map_pow, ← mul_pow]
          have h1 : IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩ *
              algebraMap _ (Localization.Away x0) x0 =
              algebraMap _ (Localization.Away x0) x1 :=
            (mul_comm _ _).trans (IsLocalization.mk'_spec' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩)
          rw [h1, map_pow]
        calc _ = ((IsLocalization.mk' (Localization.Away x0) x1 ⟨x0, Submonoid.mem_powers x0⟩) ^ (m 1) *
              algebraMap _ (Localization.Away x0) (x0 ^ (m 1))) *
              algebraMap _ (Localization.Away x0) (x0 ^ (m 0)) := by ring
          _ = algebraMap _ (Localization.Away x0) (x1 ^ (m 1)) *
              algebraMap _ (Localization.Away x0) (x0 ^ (m 0)) := by rw [hcancel]
          _ = algebraMap _ (Localization.Away x0) (x0 ^ (m 0) * x1 ^ (m 1)) := by
              rw [map_mul, mul_comm]
      rw [_root_.mul_assoc, hpow_mk, ← map_mul]
      congr 1
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun p => RingHom.congr_fun hLeft p
      right_inv := fun a => RingHom.congr_fun hRight a
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }

/-- Concrete proof that `𝔸(ULift (Fin 1); B) ↘ B` is quasi-projective over any base `B`
via the open immersion `𝔸¹_B ≅ B × D_+(X₀) ↪ B × ℙ¹_ℤ = ℙ¹_B`. -/
theorem isQuasiProjectiveOver_affineLine (B : Scheme.{0}) :
    IsQuasiProjectiveOver B (𝔸(ULift.{0} (Fin 1); B) ↘ B) := by
  let awayMap : Spec ↧(HomogeneousLocalization.Away P1Graded (MvPolynomial.X (0 : Fin 2))) ⟶
      projectiveSpaceℤ.{0} 1 :=
    Proj.awayι P1Graded (MvPolynomial.X (0 : Fin 2)) x0_mem_deg1 zero_lt_one
  have hAwayOpen : IsOpenImmersion awayMap := by
    change IsOpenImmersion (Proj.awayι _ _ _ _)
    infer_instance
  have hAwayQC : QuasiCompact awayMap := by
    have hSep : IsSeparated (Proj.toSpecZero P1Graded) := Proj.isSeparated P1Graded
    have hQS : QuasiSeparated (Proj.toSpecZero P1Graded) :=
      @IsSeparated.instQuasiSeparated _ _ _ hSep
    have hComp : QuasiCompact (awayMap ≫ Proj.toSpecZero P1Graded) := inferInstance
    exact @QuasiCompact.of_comp _ _ _ awayMap (Proj.toSpecZero P1Graded) hComp hQS
  let isoChart : Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ)) ≅
      Spec ↧(HomogeneousLocalization.Away P1Graded (MvPolynomial.X (0 : Fin 2))) :=
    Scheme.Spec.mapIso aff1EquivAwayX0.symm.toCommRingCatIso.op
  let openImmZ : Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ)) ⟶ projectiveSpaceℤ.{0} 1 :=
    isoChart.hom ≫ awayMap
  have hOpenZ : IsOpenImmersion openImmZ :=
    MorphismProperty.comp_mem _ _ _ inferInstance hAwayOpen
  have hQCZ : QuasiCompact openImmZ :=
    MorphismProperty.comp_mem _ _ _ inferInstance hAwayQC
  let j : 𝔸(ULift.{0} (Fin 1); B) ⟶ projectiveSpaceOver B 1 :=
    pullback.map (terminal.from B) (terminal.from _) (terminal.from B) (terminal.from _)
      (𝟙 B) openImmZ (𝟙 _) (by simp) (by simp)
  have hj_fst : j ≫ pullback.fst (terminal.from B) (terminal.from (projectiveSpaceℤ.{0} 1)) =
      pullback.fst (terminal.from B)
        (terminal.from (Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ)))) := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.fst _ _ = pullback.fst _ _
    simp
  have hj_snd : j ≫ pullback.snd (terminal.from B) (terminal.from (projectiveSpaceℤ.{0} 1)) =
      AffineSpace.toSpecMvPoly (ULift.{0} (Fin 1)) B ≫ openImmZ := by
    change pullback.map _ _ _ _ _ _ _ _ _ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ openImmZ
    simp
  have hPB : IsPullback j (AffineSpace.toSpecMvPoly (ULift.{0} (Fin 1)) B)
      (pullback.snd (terminal.from B) (terminal.from (projectiveSpaceℤ.{0} 1))) openImmZ := by
    refine IsPullback.of_right ?_ hj_snd (IsPullback.of_hasPullback _ _)
    rw [hj_fst]
    have hterm : openImmZ ≫ terminal.from (projectiveSpaceℤ.{0} 1) =
        terminal.from (Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ))) :=
      Subsingleton.elim _ _
    rw [hterm]
    exact IsPullback.of_hasPullback (terminal.from B)
      (terminal.from (Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) (ULift.{0} ℤ))))
  have hOpen : IsOpenImmersion j := MorphismProperty.of_isPullback hPB.flip hOpenZ
  have hQC : QuasiCompact j := MorphismProperty.of_isPullback hPB.flip hQCZ
  exact ⟨1, j, inferInstance, hQC, hj_fst⟩

end AffineLineInProj1

/-- Concrete example of `SmoothQuasiProjectiveSurfaceOverCurve ℚ`:
the affine plane `𝒰 = 𝔸¹_B ⟶ B = 𝔸¹_ℚ`, smooth of relative dimension 1 with geometrically
integral curve fibres and openly embedded in `ℙ¹_B`. -/
noncomputable def exampleSurfaceQ : SmoothQuasiProjectiveSurfaceOverCurve ℚ where
  base := exampleCurveQ
  𝒰 := 𝔸(ULift.{0} (Fin 1); exampleCurveQ.B)
  toB := 𝔸(ULift.{0} (Fin 1); exampleCurveQ.B) ↘ exampleCurveQ.B
  hQuasiProj := isQuasiProjectiveOver_affineLine exampleCurveQ.B

/-! ## 3. Concrete Semiabelian Scheme `1 → 𝔾_{m,𝒰} → 𝔾_{m,𝒰} → 0_𝒰 → 1` over `𝒰` -/

/-- The trivial 0-dimensional abelian scheme `0_𝒰 = 𝟙_ (Over 𝒰)` over any scheme `𝒰`. -/
instance instIsAbelianSchemeTrivial (𝒰 : Scheme.{0}) :
    IsAbelianScheme (𝟙_ (Over 𝒰)) := by
  have : IsIso (𝟙_ (Over 𝒰)).hom := inferInstanceAs (IsIso (𝟙 𝒰))
  have : GeometricallyConnected (𝟙_ (Over 𝒰)).hom := by
    refine ⟨fun {K} _ f Z fst snd hPB => ?_⟩
    have : IsIso snd := MorphismProperty.of_isPullback hPB inferInstance
    let e := (asIso snd).schemeIsoToHomeo
    exact e.symm.surjective.connectedSpace e.symm.continuous
  exact ⟨⟩

/-- Smoothness of `𝔾_{m,ℤ} = Spec ℤ[T, T⁻¹]` over `Spec ℤ`, proved by identifying `ℤ[T, T⁻¹]`
with the localization of `ℤ[T]` away from `T`. -/
private lemma smooth_splitTorusZ1 :
    Smooth ((Spec ↧(MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 → ℤ)))).asOver
      (Spec ↧(ULift.{0} ℤ))).hom := by
  let R := ULift.{0} ℤ
  let A := MonoidAlgebra R (Multiplicative (Fin 1 → ℤ))
  let x : A := MonoidAlgebra.of R (Multiplicative (Fin 1 → ℤ)) (Multiplicative.ofAdd (fun _ => (1 : ℤ)))
  let xInv : A := MonoidAlgebra.of R (Multiplicative (Fin 1 → ℤ)) (Multiplicative.ofAdd (fun _ => (-1 : ℤ)))
  have hx_mul : x * xInv = 1 := by
    simp only [x, xInv, ← map_mul]
    have h0 : Multiplicative.ofAdd (fun _ : Fin 1 => (1 : ℤ)) *
        Multiplicative.ofAdd (fun _ : Fin 1 => (-1 : ℤ)) = 1 := by
      rw [← ofAdd_add]
      have : (fun _ : Fin 1 => (1 : ℤ)) + (fun _ : Fin 1 => (-1 : ℤ)) = 0 := by ext i; simp
      rw [this]
      rfl
    rw [h0, map_one]
  have hx_unit : IsUnit x := ⟨⟨x, xInv, hx_mul, mul_comm x xInv ▸ hx_mul⟩, rfl⟩
  let φ : Polynomial R →+* A := Polynomial.eval₂RingHom (algebraMap R A) x
  let hAlg : Algebra (Polynomial R) A := φ.toAlgebra
  have hAlgEq : @algebraMap (Polynomial R) A _ _ hAlg = φ := rfl
  have hφ_X : φ Polynomial.X = x := by simp [φ]
  have hφ_C : ∀ r : R, φ (Polynomial.C r) = algebraMap R A r := fun r => by simp [φ]
  have hxpow : ∀ n : ℕ, x ^ n =
      MonoidAlgebra.of R (Multiplicative (Fin 1 → ℤ)) (Multiplicative.ofAdd (fun _ : Fin 1 => (n : ℤ))) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      have h0 : (fun _ : Fin 1 => ((0 : ℕ) : ℤ)) = 0 := rfl
      rw [h0]
      exact (map_one (MonoidAlgebra.of R (Multiplicative (Fin 1 → ℤ)))).symm
    | succ j ih =>
      rw [pow_succ, ih]
      change MonoidAlgebra.of R _ _ * MonoidAlgebra.of R _ _ = _
      rw [← map_mul, ← ofAdd_add]
      exact congrArg (MonoidAlgebra.of R _)
        (congrArg Multiplicative.ofAdd (funext fun _ => by simp [Nat.cast_add]))
  have hLoc : IsLocalization.Away (Polynomial.X : Polynomial R) A := by
    refine
      { map_units := ?_
        surj := ?_
        exists_of_eq := ?_ }
    · rintro ⟨s, ⟨n, rfl⟩⟩
      rw [map_pow, hAlgEq, hφ_X]
      exact hx_unit.pow n
    · intro a
      suffices ∃ (n : ℕ) (p : Polynomial R), a * x ^ n = φ p by
        rcases this with ⟨n, p, hp⟩
        refine ⟨(p, ⟨Polynomial.X ^ n, ⟨n, rfl⟩⟩), ?_⟩
        change a * φ (Polynomial.X ^ n) = φ p
        rw [map_pow, hφ_X]
        exact hp
      induction a using MonoidAlgebra.induction_on with
      | of m =>
        let k : ℤ := Multiplicative.toAdd m 0
        have hm_eq : m = Multiplicative.ofAdd (fun _ : Fin 1 => k) := by
          apply Multiplicative.toAdd.injective
          ext i; fin_cases i; rfl
        by_cases hk : 0 ≤ k
        · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
          refine ⟨0, Polynomial.X ^ n, ?_⟩
          rw [pow_zero, _root_.mul_one, map_pow, hφ_X, hm_eq, hn, hxpow n]
        · have hk' : 0 ≤ -k := by omega
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk'
          refine ⟨n, 1, ?_⟩
          rw [map_one, hm_eq, hxpow n, ← map_mul, ← ofAdd_add]
          have h0 : (fun _ : Fin 1 => k) + (fun _ : Fin 1 => (n : ℤ)) = 0 := by
            funext i; simp only [Pi.add_apply, Pi.zero_apply]; omega
          rw [h0]
          exact map_one _
      | add f g hf hg =>
        rcases hf with ⟨n₁, p₁, hp₁⟩
        rcases hg with ⟨n₂, p₂, hp₂⟩
        refine ⟨n₁ + n₂, p₁ * Polynomial.X ^ n₂ + p₂ * Polynomial.X ^ n₁, ?_⟩
        simp only [map_add, map_mul, map_pow, hφ_X, pow_add]
        calc (f + g) * (x ^ n₁ * x ^ n₂) = (f * x ^ n₁) * x ^ n₂ + (g * x ^ n₂) * x ^ n₁ := by ring
          _ = φ p₁ * x ^ n₂ + φ p₂ * x ^ n₁ := by rw [hp₁, hp₂]
      | smul r f hf =>
        rcases hf with ⟨n, p, hp⟩
        refine ⟨n, Polynomial.C r * p, ?_⟩
        rw [map_mul, hφ_C, ← hp, Algebra.smul_def, _root_.mul_assoc]
    · intro p₁ p₂ hp
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, _root_.one_mul]
      -- Embed `A →+* LaurentPolynomial R` sending `of m ↦ T (toAdd m 0)` so `ψ ∘ φ = Polynomial.toLaurent`
      let ψ : A →ₐ[R] LaurentPolynomial R :=
        MonoidAlgebra.lift R (LaurentPolynomial R) (Multiplicative (Fin 1 → ℤ))
          { toFun := fun m => LaurentPolynomial.T (Multiplicative.toAdd m 0)
            map_one' := by
              change LaurentPolynomial.T 0 = 1
              exact LaurentPolynomial.T_zero
            map_mul' := fun m₁ m₂ => by
              change LaurentPolynomial.T (Multiplicative.toAdd m₁ 0 + Multiplicative.toAdd m₂ 0) =
                LaurentPolynomial.T (Multiplicative.toAdd m₁ 0) * LaurentPolynomial.T (Multiplicative.toAdd m₂ 0)
              exact LaurentPolynomial.T_add _ _ }
      have hψ_comp : ψ.toRingHom.comp φ = Polynomial.toLaurent (R := R) := by
        apply Polynomial.ringHom_ext
        · intro r
          change ψ (φ (Polynomial.C r)) = Polynomial.toLaurent (Polynomial.C r)
          rw [hφ_C, AlgHom.commutes]
          simp
        · change ψ (φ Polynomial.X) = Polynomial.toLaurent Polynomial.X
          rw [hφ_X, Polynomial.toLaurent_X]
          change ψ (MonoidAlgebra.of R _ (Multiplicative.ofAdd (fun _ => (1 : ℤ)))) =
            LaurentPolynomial.T 1
          rw [MonoidAlgebra.lift_of]
          rfl
      have hp' : φ p₁ = φ p₂ := by simpa [hAlgEq] using hp
      have hL : Polynomial.toLaurent p₁ = Polynomial.toLaurent p₂ := by
        have h1 := RingHom.congr_fun hψ_comp p₁
        have h2 := RingHom.congr_fun hψ_comp p₂
        change ψ (φ p₁) = Polynomial.toLaurent p₁ at h1
        change ψ (φ p₂) = Polynomial.toLaurent p₂ at h2
        rw [← h1, ← h2, hp']
      exact Polynomial.toLaurent_injective hL
  have hSmPoly : (Polynomial.C : R →+* Polynomial R).Smooth := by
    have eMv : MvPolynomial (Fin 1) R ≃ₐ[R] Polynomial R := MvPolynomial.uniqueAlgEquiv R (Fin 1)
    have _ : Algebra.IsStandardSmooth R (MvPolynomial (Fin 1) R) :=
      (Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin (R := R) (n := 1)).isStandardSmooth
    have _ : Algebra.IsStandardSmooth R (Polynomial R) :=
      Algebra.IsStandardSmooth.of_algEquiv eMv
    have _ : Algebra.Smooth R (Polynomial R) := inferInstance
    exact RingHom.smooth_algebraMap.mpr inferInstance
  have hSmLoc : φ.Smooth := by
    have _ : Algebra.IsStandardSmooth (Polynomial R) A :=
      Algebra.IsStandardSmooth.localization_away (Polynomial.X : Polynomial R)
    have _ : Algebra.Smooth (Polynomial R) A := inferInstance
    rw [← hAlgEq]
    exact (@RingHom.smooth_algebraMap (Polynomial R) A _ _ hAlg).mpr inferInstance
  have hComp : φ.comp Polynomial.C = algebraMap R A := by
    ext r; simp [φ]
  have hSmR : (algebraMap R A).Smooth := by
    rw [← hComp]
    exact RingHom.Smooth.comp hSmPoly hSmLoc
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap R A)))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact hSmR

/-- `𝔾_{m,𝒰} = splitTorusOver 𝒰 1` is an algebraic torus over `𝒰` (split by `id : 𝒰 ⟶ 𝒰`). -/
instance instIsTorusOverGm (𝒰 : Scheme.{0}) :
    IsTorusOver (multiplicativeGroupScheme 𝒰).X := by
  have hAffZ : IsAffineHom (splitTorusℤ.{0} 1).X.hom := by
    change IsAffineHom (Spec.map _)
    infer_instance
  have hPB := IsPullback.of_hasPullback (splitTorusℤ.{0} 1).X.hom (specULiftZIsTerminal.from 𝒰)
  have hAff : IsAffineHom (multiplicativeGroupScheme 𝒰).X.hom :=
    MorphismProperty.of_isPullback hPB hAffZ
  have hSm : Smooth (multiplicativeGroupScheme 𝒰).X.hom :=
    MorphismProperty.of_isPullback hPB smooth_splitTorusZ1
  refine { exists_etale_splitting := ?_ }
  refine ⟨𝒰, 𝟙 𝒰, 1, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let G := multiplicativeGroupScheme 𝒰
  let G' := (Over.pullback (𝟙 𝒰)).mapCommGrp.obj G
  let α := Over.pullbackId (X := 𝒰)
  have _ : NatTrans.IsMonoidal α.hom := inferInstance
  let e : G'.X ≅ G.X := α.app G.X
  have hone : η[G'.X] ≫ e.hom = η[G.X] := by
    calc η[G'.X] ≫ α.hom.app G.X
        = (Functor.LaxMonoidal.ε (Over.pullback (𝟙 𝒰)) ≫ (Over.pullback (𝟙 𝒰)).map η[G.X]) ≫
            α.hom.app G.X := rfl
      _ = Functor.LaxMonoidal.ε (Over.pullback (𝟙 𝒰)) ≫ α.hom.app (𝟙_ (Over 𝒰)) ≫ (𝟭 (Over 𝒰)).map η[G.X] := by
            rw [Category.assoc, α.hom.naturality]
      _ = Functor.LaxMonoidal.ε (𝟭 (Over 𝒰)) ≫ η[G.X] := by
            rw [← Category.assoc, NatTrans.IsMonoidal.unit]; rfl
      _ = η[G.X] := by simp
  have hmul : μ[G'.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[G.X] := by
    change (Functor.LaxMonoidal.μ (Over.pullback (𝟙 𝒰)) G.X G.X ≫
      (Over.pullback (𝟙 𝒰)).map μ[G.X]) ≫ α.hom.app G.X =
      (α.hom.app G.X ⊗ₘ α.hom.app G.X) ≫ μ[G.X]
    rw [Category.assoc, α.hom.naturality, ← Category.assoc, NatTrans.IsMonoidal.tensor]
    simp
  exact CommGrp.mkIso (G := G') (H := G) e hone hmul

/-- Concrete example of `SemiabelianSchemeExtension exampleSurfaceQ.𝒰`:
the rank-1 multiplicative torus `1 → 𝔾_{m,𝒰} → 𝔾_{m,𝒰} → 0_𝒰 → 1`. -/
noncomputable def exampleSemiabelian : SemiabelianSchemeExtension exampleSurfaceQ.𝒰 where
  T := (multiplicativeGroupScheme exampleSurfaceQ.𝒰).X
  S := (multiplicativeGroupScheme exampleSurfaceQ.𝒰).X
  A := 𝟙_ (Over exampleSurfaceQ.𝒰)
  i := 𝟙 _
  q := toUnit _
  smoothQ := by
    change Smooth (multiplicativeGroupScheme exampleSurfaceQ.𝒰).X.hom
    infer_instance
  surjQ := by
    change Surjective (multiplicativeGroupScheme exampleSurfaceQ.𝒰).X.hom
    have hsec : η[(multiplicativeGroupScheme exampleSurfaceQ.𝒰).X].left ≫
        (multiplicativeGroupScheme exampleSurfaceQ.𝒰).X.hom = 𝟙 exampleSurfaceQ.𝒰 := by
      simp
    exact ⟨fun u => ⟨η[(multiplicativeGroupScheme exampleSurfaceQ.𝒰).X].left u, by
      have h := congrArg (fun f : exampleSurfaceQ.𝒰 ⟶ exampleSurfaceQ.𝒰 => f.base u) hsec
      exact h⟩⟩
  hKer := by
    have hη : η[𝟙_ (Over exampleSurfaceQ.𝒰)] = 𝟙 (𝟙_ (Over exampleSurfaceQ.𝒰)) :=
      Subsingleton.elim _ _
    rw [hη]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-! ## 4. Concrete Étale Cohomology `H¹(𝒰_et, 𝔾_{m,𝒰})` and `H¹(C, S_C)` -/

/-- Concrete synthesized `AddCommGroup` on `H¹(𝒰_et, S)` for `S = 𝔾_{m,𝒰}`. -/
noncomputable example :
    AddCommGroup (groupSchemeEtaleH1 exampleSurfaceQ.𝒰 exampleSemiabelian.S) :=
  inferInstance

/-- Concrete synthesized `AddCommGroup` on `H¹(C, S_C)` for the finite étale cover `C = 𝒰 ⟶ 𝒰`. -/
noncomputable example :
    AddCommGroup (groupSchemeEtaleH1Over (𝟙 exampleSurfaceQ.𝒰) exampleSemiabelian.S) :=
  inferInstance

/-! ## 5. Concrete Relative Étale Coordinate DVR `Spec R → 𝒰` at `(T, X)` & Valuative Extension -/

/-- Concrete example of `RelativeEtaleCoordinateDVR` on `𝒰 = 𝔸¹_B ⟶ B = 𝔸¹_ℚ` at the origin
`y = (T, X) ∈ 𝒰_s` (`s = (T) ∈ B`), with relative étale coordinate `t = X` and local ring
`R = Localization.AtPrime p_y.asIdeal ≃ ℚ[T]_{(T)}` proved to be a DVR in Lean. -/
noncomputable def exampleRelativeEtaleDVR :
    let eB : exampleCurveQ.B ≅ Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ) :=
      AffineSpace.SpecIso (ULift.{0} (Fin 1)) ↧ℚ
    let eQ : MvPolynomial (ULift.{0} (Fin 1)) ℚ ≃+* Polynomial ℚ :=
      (MvPolynomial.uniqueAlgEquiv ℚ (ULift.{0} (Fin 1))).toRingEquiv
    let sSpec : PrimeSpectrum (MvPolynomial (ULift.{0} (Fin 1)) ℚ) :=
      PrimeSpectrum.comap eQ.toRingHom
        ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
    let s₀ : exampleCurveQ.B := eB.inv sSpec
    let zeroSec : exampleCurveQ.B ⟶ exampleSurfaceQ.𝒰 :=
      AffineSpace.homOfVector (𝟙 exampleCurveQ.B) (fun _ => (0 : Γ(exampleCurveQ.B, ⊤)))
    let y₀ : exampleSurfaceQ.𝒰 := zeroSec s₀
    have hy₀ : exampleSurfaceQ.toB y₀ = s₀ := by
      change (zeroSec ≫ exampleSurfaceQ.toB) s₀ = s₀
      have hsec : zeroSec ≫ exampleSurfaceQ.toB = 𝟙 exampleCurveQ.B := by
        simp [zeroSec, exampleSurfaceQ]
      rw [hsec]
      rfl
    RelativeEtaleCoordinateDVR exampleSurfaceQ s₀ y₀ hy₀ := by
  intro eB eQ sSpec s₀ zeroSec y₀ hy₀
  have _ : IsAffine exampleCurveQ.B := by
    change IsAffine 𝔸(ULift.{0} (Fin 1); Spec ↧ℚ)
    infer_instance
  have _ : IsAffine exampleSurfaceQ.𝒰 := by
    change IsAffine 𝔸(ULift.{0} (Fin 1); exampleCurveQ.B)
    infer_instance
  let hV : IsAffineOpen (⊤ : exampleCurveQ.B.Opens) := isAffineOpen_top exampleCurveQ.B
  let hW : IsAffineOpen (⊤ : exampleSurfaceQ.𝒰.Opens) := isAffineOpen_top exampleSurfaceQ.𝒰
  have hWV : (⊤ : exampleSurfaceQ.𝒰.Opens) ≤ exampleSurfaceQ.toB ⁻¹ᵁ ⊤ := le_top
  let tCoord : Γ(exampleSurfaceQ.𝒰, ⊤) := AffineSpace.coord exampleCurveQ.B (ULift.up 0)
  -- Ring isomorphism Polynomial Γ(B, ⊤) ≃+* Γ(𝒰, ⊤) sending X ↦ tCoord
  let isoAff : exampleSurfaceQ.𝒰 ≅ Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) Γ(exampleCurveQ.B, ⊤)) :=
    AffineSpace.isoOfIsAffine (ULift.{0} (Fin 1)) exampleCurveQ.B
  let eMv : MvPolynomial (ULift.{0} (Fin 1)) Γ(exampleCurveQ.B, ⊤) ≃+* Γ(exampleSurfaceQ.𝒰, ⊤) :=
    ((Scheme.ΓSpecIso _).symm.trans (Scheme.Γ.mapIso isoAff.op)).commRingCatIsoToRingEquiv
  let ePoly : Polynomial Γ(exampleCurveQ.B, ⊤) ≃+* Γ(exampleSurfaceQ.𝒰, ⊤) :=
    (MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).symm.toRingEquiv.trans eMv
  have heMv_eq : ((Scheme.ΓSpecIso ↧(MvPolynomial (ULift.{0} (Fin 1)) ↑Γ(exampleCurveQ.B, ⊤))).inv ≫
      (AffineSpace.isoOfIsAffine (ULift.{0} (Fin 1)) exampleCurveQ.B).hom.appTop) =
      CommRingCat.ofHom (MvPolynomial.eval₂Hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop (𝔸(ULift.{0} (Fin 1); exampleCurveQ.B) ↘ exampleCurveQ.B)))
        (AffineSpace.coord exampleCurveQ.B)) := by
    rw [AffineSpace.isoOfIsAffine_hom_appTop, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hePoly_C : ∀ r : Γ(exampleCurveQ.B, ⊤), ePoly (Polynomial.C r) = exampleSurfaceQ.toB.appTop r := by
    intro r
    have h1 : (MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).symm (Polynomial.C r) =
        MvPolynomial.C r := by
      apply (MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).injective
      simp
    change eMv ((MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).symm (Polynomial.C r)) = _
    rw [h1]
    have h2 := congrArg (fun f : CommRingCat.of (MvPolynomial (ULift.{0} (Fin 1)) ↑Γ(exampleCurveQ.B, ⊤)) ⟶
        Γ(𝔸(ULift.{0} (Fin 1); exampleCurveQ.B), ⊤) => f.hom (MvPolynomial.C r)) heMv_eq
    exact h2.trans (by
      change (MvPolynomial.eval₂Hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop (𝔸(ULift.{0} (Fin 1); exampleCurveQ.B) ↘ exampleCurveQ.B)))
        (AffineSpace.coord exampleCurveQ.B)) (MvPolynomial.C r) = _
      rw [MvPolynomial.eval₂Hom_C]
      rfl)
  have hePoly_X : ePoly Polynomial.X = tCoord := by
    have h1 : (MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).symm Polynomial.X =
        MvPolynomial.X (ULift.up 0) := by
      apply (MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).injective
      simp
    change eMv ((MvPolynomial.uniqueAlgEquiv Γ(exampleCurveQ.B, ⊤) (ULift.{0} (Fin 1))).symm Polynomial.X) = _
    rw [h1]
    have h2 := congrArg (fun f : CommRingCat.of (MvPolynomial (ULift.{0} (Fin 1)) ↑Γ(exampleCurveQ.B, ⊤)) ⟶
        Γ(𝔸(ULift.{0} (Fin 1); exampleCurveQ.B), ⊤) => f.hom (MvPolynomial.X (ULift.up 0))) heMv_eq
    exact h2.trans (by
      change (MvPolynomial.eval₂Hom
        (CommRingCat.Hom.hom (Scheme.Hom.appTop (𝔸(ULift.{0} (Fin 1); exampleCurveQ.B) ↘ exampleCurveQ.B)))
        (AffineSpace.coord exampleCurveQ.B)) (MvPolynomial.X (ULift.up 0)) = _
      rw [MvPolynomial.eval₂Hom_X'])
  have happLE : exampleSurfaceQ.toB.appLE ⊤ ⊤ hWV = exampleSurfaceQ.toB.appTop :=
    (congrArg (exampleSurfaceQ.toB.app ⊤ ≫ ·) (exampleSurfaceQ.𝒰.presheaf.map_id (op ⊤))).trans
      (Category.comp_id _)
  have hEvalEq : Polynomial.eval₂RingHom (exampleSurfaceQ.toB.appLE ⊤ ⊤ hWV).hom tCoord = ePoly.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [happLE]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (hePoly_C r).symm
    · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact hePoly_X.symm
  have ht_etale : (Polynomial.eval₂RingHom (exampleSurfaceQ.toB.appLE ⊤ ⊤ hWV).hom tCoord).Etale := by
    rw [hEvalEq]
    exact RingHom.Etale.of_bijective ePoly.bijective
  -- Zero locus Γ(𝒰, ⊤) / (tCoord) ≃+* Γ(B, ⊤) via zeroSec.appTop
  have hzero_t : zeroSec.appTop tCoord = 0 := by
    exact AffineSpace.homOfVector_appTop_coord (𝟙 exampleCurveQ.B)
      (fun _ : ULift.{0} (Fin 1) => (0 : Γ(exampleCurveQ.B, ⊤))) (ULift.up 0)
  have hzero_sec : zeroSec ≫ exampleSurfaceQ.toB = 𝟙 exampleCurveQ.B := by
    simp [zeroSec, exampleSurfaceQ]
  have hzero_apply : ∀ b : Γ(exampleCurveQ.B, ⊤), zeroSec.appTop (exampleSurfaceQ.toB.appTop b) = b := by
    intro b
    have hcomp : exampleSurfaceQ.toB.appTop ≫ zeroSec.appTop = 𝟙 Γ(exampleCurveQ.B, ⊤) := by
      rw [← Scheme.Hom.comp_appTop, hzero_sec]
      exact Scheme.Hom.id_appTop
    have h := congrArg (fun f : Γ(exampleCurveQ.B, ⊤) ⟶ Γ(exampleCurveQ.B, ⊤) => f b) hcomp
    exact h
  have hzero_surj : Function.Surjective zeroSec.appTop.hom :=
    fun b => ⟨exampleSurfaceQ.toB.appTop b, hzero_apply b⟩
  have hzero_ker : RingHom.ker zeroSec.appTop.hom = Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤)) := by
    apply le_antisymm
    · intro a ha
      obtain ⟨p, rfl⟩ := ePoly.surjective a
      have hp_eval : zeroSec.appTop (ePoly p) = p.coeff 0 := by
        clear ha
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
        | monomial n r =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hePoly_C, hePoly_X,
            map_mul, map_pow, hzero_apply, Polynomial.coeff_C_mul_X_pow]
          cases n with
          | zero => simp
          | succ m => simp [hzero_t]
      have hp0 : p.coeff 0 = 0 := by rw [← hp_eval]; exact ha
      rcases Polynomial.X_dvd_iff.mpr hp0 with ⟨q, rfl⟩
      rw [map_mul, hePoly_X]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · rw [Ideal.span_le]
      intro a ha
      rcases Set.mem_singleton_iff.mp ha with rfl
      exact hzero_t
  let eQuotB : (Γ(exampleSurfaceQ.𝒰, ⊤) ⧸ Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))) ≃+*
      Γ(exampleCurveQ.B, ⊤) :=
    (Ideal.quotEquivOfEq hzero_ker.symm).trans
      (RingHom.quotientKerEquivOfSurjective hzero_surj)
  let eBQ : Γ(exampleCurveQ.B, ⊤) ≃+* Polynomial ℚ :=
    (((Scheme.Γ.mapIso eB.symm.op).trans (Scheme.ΓSpecIso _)).commRingCatIsoToRingEquiv).trans eQ
  let eQuotQ : (Γ(exampleSurfaceQ.𝒰, ⊤) ⧸ Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))) ≃+*
      Polynomial ℚ :=
    eQuotB.trans eBQ
  let pQ : PrimeSpectrum (Polynomial ℚ) :=
    ⟨Ideal.span {Polynomial.X}, (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  let p_y : PrimeSpectrum (Γ(exampleSurfaceQ.𝒰, ⊤) ⧸ Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))) :=
    PrimeSpectrum.comap eQuotQ.toRingHom pQ
  -- Local ring at p_y is isomorphic to Localization.AtPrime (Ideal.span {X}) of the PID ℚ[X], hence a DVR
  have _ : IsDomain (Γ(exampleSurfaceQ.𝒰, ⊤) ⧸ Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))) :=
    eQuotQ.toMulEquiv.isDomain (Polynomial ℚ)
  have _ : IsDomain (Localization.AtPrime p_y.asIdeal) :=
    IsLocalization.isDomain_localization (Ideal.primeCompl_le_nonZeroDivisors p_y.asIdeal)
  have _ : IsDiscreteValuationRing (Localization.AtPrime p_y.asIdeal) := by
    have _ : pQ.asIdeal.IsPrime := pQ.isPrime
    have hpQ_ne : pQ.asIdeal ≠ ⊥ := by
      intro h
      have : (Polynomial.X : Polynomial ℚ) ∈ (⊥ : Ideal (Polynomial ℚ)) :=
        h ▸ Ideal.subset_span rfl
      exact Polynomial.X_ne_zero (Ideal.mem_bot.mp this)
    have _ : IsDiscreteValuationRing (Localization.AtPrime pQ.asIdeal) :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (Polynomial ℚ) hpQ_ne
        (Localization.AtPrime pQ.asIdeal)
    let eLoc : Localization.AtPrime p_y.asIdeal ≃+* Localization.AtPrime pQ.asIdeal :=
      IsLocalization.ringEquivOfRingEquiv (M := p_y.asIdeal.primeCompl) (T := pQ.asIdeal.primeCompl)
        (Localization.AtPrime p_y.asIdeal) (Localization.AtPrime pQ.asIdeal) eQuotQ (by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact hx
          · intro hy
            refine ⟨eQuotQ.symm y, ?_, eQuotQ.apply_symm_apply y⟩
            simpa [p_y, PrimeSpectrum.comap, Ideal.primeCompl] using hy)
    exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing eLoc.symm
  have ht_vanish : exampleSurfaceQ.𝒰.evaluation ⊤ y₀ trivial tCoord = 0 := by
    have h0 : zeroSec.residueFieldMap s₀ (exampleSurfaceQ.𝒰.evaluation ⊤ y₀ trivial tCoord) = 0 := by
      change zeroSec.residueFieldMap s₀ (exampleSurfaceQ.𝒰.Γevaluation (zeroSec s₀) tCoord) = 0
      rw [Scheme.Γevaluation_naturality_apply, hzero_t, map_zero]
    exact (RingHom.injective (zeroSec.residueFieldMap s₀).hom) (by simpa using h0)
  have hp_y_map :
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))))) ≫
        hW.fromSpec) p_y = y₀ := by
    have hfac : eQuotB.toRingHom.comp
        (Ideal.Quotient.mk (Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤)))) =
        zeroSec.appTop.hom := by
      ext a
      rfl
    have hW_iso : hW.fromSpec = exampleSurfaceQ.𝒰.isoSpec.inv := IsAffineOpen.fromSpec_top
    have hSpec_eq :
        Spec.map (CommRingCat.ofHom eQuotB.toRingHom) ≫
          Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))))) ≫
          hW.fromSpec =
        exampleCurveQ.B.isoSpec.inv ≫ zeroSec := by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hfac, hW_iso]
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (Scheme.toSpecΓ_naturality zeroSec).symm
    let pB : PrimeSpectrum Γ(exampleCurveQ.B, ⊤) := PrimeSpectrum.comap eBQ.toRingHom pQ
    have hpy_eq : Spec.map (CommRingCat.ofHom eQuotB.toRingHom) pB = p_y := rfl
    rw [← hpy_eq]
    have hpt := congrArg (fun f : Spec ↧Γ(exampleCurveQ.B, ⊤) ⟶ exampleSurfaceQ.𝒰 => f.base pB) hSpec_eq
    change ((Spec.map (CommRingCat.ofHom eQuotB.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({tCoord} : Set Γ(exampleSurfaceQ.𝒰, ⊤))))) ≫
        hW.fromSpec).base pB) = zeroSec.base s₀
    rw [hpt]
    change zeroSec.base (exampleCurveQ.B.isoSpec.inv.base pB) = zeroSec.base s₀
    congr 1
    -- Show `exampleCurveQ.B.isoSpec.inv pB = s₀ = eB.inv sSpec` via `eB.hom`
    let isoRing : Γ(exampleCurveQ.B, ⊤) ≅ ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ) :=
      Scheme.Γ.mapIso eB.symm.op ≪≫ Scheme.ΓSpecIso ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)
    have hB_eq : exampleCurveQ.B.isoSpec.inv ≫ eB.hom = Spec.map isoRing.inv := by
      rw [Iso.inv_comp_eq]
      have hnat := Scheme.toSpecΓ_naturality eB.hom
      have h1 : exampleCurveQ.B.isoSpec.hom ≫ Spec.map eB.hom.appTop =
          eB.hom ≫ (Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)).toSpecΓ := by
        simpa [Scheme.isoSpec] using hnat.symm
      have hspec : (Spec ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)).toSpecΓ ≫
          Spec.map (Scheme.ΓSpecIso ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)).inv = 𝟙 _ :=
        toSpecΓ_SpecMap_ΓSpecIso_inv _
      have hiso_inv : Spec.map isoRing.inv =
          Spec.map eB.hom.appTop ≫
            Spec.map (Scheme.ΓSpecIso ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)).inv := by
        change Spec.map ((Scheme.ΓSpecIso ↧(MvPolynomial (ULift.{0} (Fin 1)) ℚ)).inv ≫ eB.hom.appTop) = _
        exact Spec.map_comp _ _
      rw [hiso_inv, ← Category.assoc, h1, Category.assoc, hspec, Category.comp_id]
    have hB_inv : exampleCurveQ.B.isoSpec.inv = Spec.map isoRing.inv ≫ eB.inv := by
      rw [← hB_eq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [hB_inv]
    change eB.inv.base ((Spec.map isoRing.inv).base pB) = eB.inv.base sSpec
    congr 1
    apply PrimeSpectrum.ext
    ext f
    change (isoRing.inv.hom f) ∈ pB.asIdeal ↔ f ∈ sSpec.asIdeal
    change eBQ (isoRing.inv.hom f) ∈ pQ.asIdeal ↔ eQ f ∈ pQ.asIdeal
    have hcancel : eBQ (isoRing.inv.hom f) = eQ f := by
      change eQ (isoRing.hom.hom (isoRing.inv.hom f)) = eQ f
      have h := congrArg (fun g : CommRingCat.of (MvPolynomial (ULift.{0} (Fin 1)) ℚ) ⟶
          CommRingCat.of (MvPolynomial (ULift.{0} (Fin 1)) ℚ) => g.hom f) isoRing.inv_hom_id
      simp
    rw [hcancel]
  exact
    { V := ⊤
      hV := hV
      hsV := trivial
      W := ⊤
      hW := hW
      hyW := trivial
      hWV := hWV
      t := tCoord
      ht_vanish := ht_vanish
      ht_etale := ht_etale
      p_y := p_y
      hp_y_map := hp_y_map }

/-- Concrete application of the proved valuative criterion `valuative_extend_over_dvr` on
`exampleRelativeEtaleDVR` for the finite étale cover `𝟙 : 𝒰 ⟶ 𝒰`. -/
noncomputable example :
    ∃! ptR : Spec ↧exampleRelativeEtaleDVR.R ⟶ exampleSurfaceQ.𝒰,
      Spec.map (CommRingCat.ofHom (algebraMap exampleRelativeEtaleDVR.R (FractionRing exampleRelativeEtaleDVR.R))) ≫ ptR =
        exampleRelativeEtaleDVR.specFracToU ∧
      ptR ≫ 𝟙 exampleSurfaceQ.𝒰 = exampleRelativeEtaleDVR.specToU :=
  valuative_extend_over_dvr exampleRelativeEtaleDVR (𝟙 exampleSurfaceQ.𝒰)
    exampleRelativeEtaleDVR.specFracToU
    (Category.comp_id _)

/-! ## 6. Rank-0 Semiabelian Scheme, Concrete `SurfaceSpreadData`, and Étale `H¹` Vanishing -/

/-- The rank-0 trivial torus `0_𝒰 = 𝟙_ (Over 𝒰)` satisfies `IsTorusOver` (split by `id` with `r = 0`). -/
instance instIsTorusOverTrivial (𝒰 : Scheme.{0}) : IsTorusOver (𝟙_ (Over 𝒰)) := by
  have hHomIso : IsIso (𝟙_ (Over 𝒰)).hom := inferInstanceAs (IsIso (𝟙 𝒰))
  refine { exists_etale_splitting := ?_ }
  refine ⟨𝒰, 𝟙 𝒰, 0, inferInstance, inferInstance, inferInstance, ⟨?_⟩⟩
  let G := (Over.pullback (𝟙 𝒰)).mapCommGrp.obj (CommGrp.mk (𝟙_ (Over 𝒰)))
  let H := splitTorusOver 𝒰 0
  have hG_iso : IsIso G.X.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (𝟙_ (Over 𝒰)).hom (𝟙 𝒰)) hHomIso
  have hR0_bij : Function.Bijective
      (algebraMap (ULift.{0} ℤ) (MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 0 → ℤ)))) := by
    let inv : MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 0 → ℤ)) →ₐ[ULift.{0} ℤ] ULift.{0} ℤ :=
      MonoidAlgebra.lift (ULift.{0} ℤ) (ULift.{0} ℤ) (Multiplicative (Fin 0 → ℤ)) 1
    have hLeft : Function.LeftInverse inv (algebraMap _ _) := fun z => inv.commutes z
    have hRight : Function.RightInverse inv (algebraMap _ _) := fun f => by
      induction f using MonoidAlgebra.induction_on with
      | of m =>
        have hm : m = 1 := by
          apply Multiplicative.toAdd.injective
          ext i
          exact Fin.elim0 i
        subst hm
        rw [MonoidAlgebra.lift_of, MonoidHom.one_apply, map_one]
        exact (map_one (MonoidAlgebra.of (ULift.{0} ℤ) (Multiplicative (Fin 0 → ℤ)))).symm
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | smul r a ha => rw [map_smul, Algebra.smul_def, map_mul, ha, ← Algebra.smul_def]; rfl
    exact ⟨hLeft.injective, hRight.surjective⟩
  have hR0_iso : IsIso (CommRingCat.ofHom
      (algebraMap (ULift.{0} ℤ) (MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 0 → ℤ))))) :=
    (RingEquiv.ofBijective _ hR0_bij).toCommRingCatIso.isIso_hom
  have hZ0_iso : IsIso (splitTorusℤ.{0} 0).X.hom := by
    change IsIso (Spec.map (CommRingCat.ofHom _))
    infer_instance
  have hH_iso : IsIso H.X.hom :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (splitTorusℤ.{0} 0).X.hom (specULiftZIsTerminal.from 𝒰)) hZ0_iso
  have hSub : ∀ (Y : Over 𝒰), Subsingleton (Y ⟶ H.X) := fun Y =>
    ⟨fun f₁ f₂ => by
      ext
      exact (cancel_mono H.X.hom).mp (f₁.w.trans f₂.w.symm)⟩
  let e : G.X ≅ H.X := Over.isoMk (asIso G.X.hom ≪≫ (asIso H.X.hom).symm) (by simp)
  exact CommGrp.mkIso (G := G) (H := H) e (Subsingleton.elim _ _) (Subsingleton.elim _ _)

/-- Rank-0 semiabelian scheme `1 → 0_𝒰 → 0_𝒰 → 0_𝒰 → 1` over `exampleSurfaceQ.𝒰`. -/
noncomputable def exampleSemiabelianTrivial : SemiabelianSchemeExtension exampleSurfaceQ.𝒰 where
  T := 𝟙_ (Over exampleSurfaceQ.𝒰)
  S := 𝟙_ (Over exampleSurfaceQ.𝒰)
  A := 𝟙_ (Over exampleSurfaceQ.𝒰)
  i := 𝟙 _
  q := 𝟙 _
  hKer := by
    have hη : η[𝟙_ (Over exampleSurfaceQ.𝒰)] = 𝟙 (𝟙_ (Over exampleSurfaceQ.𝒰)) :=
      Subsingleton.elim _ _
    have hto : toUnit (𝟙_ (Over exampleSurfaceQ.𝒰)) = 𝟙 (𝟙_ (Over exampleSurfaceQ.𝒰)) :=
      Subsingleton.elim _ _
    rw [hη, hto]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- First étale cohomology of the trivial group scheme `𝟙_ (Over X)` pulled back along any
morphism `f : C ⟶ X` is a subsingleton. -/
theorem subsingleton_groupSchemeEtaleH1Over_unit {X C : Scheme.{0}} (f : C ⟶ X) :
    Subsingleton (groupSchemeEtaleH1Over f (𝟙_ (Over X))) := by
  let G := (pullBackCommGrp f (𝟙_ (Over X))).X
  have hHomIso : IsIso (𝟙_ (Over X)).hom := inferInstanceAs (IsIso (𝟙 X))
  have hG_iso : IsIso G.hom :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (𝟙_ (Over X)).hom f) hHomIso
  have hSubHom : ∀ (U : (C.Etale)ᵒᵖ), Subsingleton (Over.mk U.unop.hom ⟶ G) := fun U =>
    ⟨fun g₁ g₂ => by
      ext
      exact (cancel_mono G.hom).mp (g₁.w.trans g₂.w.symm)⟩
  have hPresheafZero : Limits.IsZero (groupSchemeEtalePresheaf C G) := by
    rw [Limits.IsZero.iff_id_eq_zero]
    ext U x
    exact (hSubHom U).elim _ _
  have hSheafZero : Limits.IsZero (groupSchemeEtaleSheaf C G) :=
    Functor.map_isZero (presheafToSheaf C.smallEtaleTopology AddCommGrpCat.{0}) hPresheafZero
  exact Sheaf.subsingleton_H_of_isZero hSheafZero 1

/-- Concrete nontrivial rank-1 witness for `SurfaceSpreadData` (`1 → 𝔾_{m,𝒰} → 𝔾_{m,𝒰} → 0_𝒰 → 1`). -/
noncomputable def exampleSurfaceSpreadDataGm : DiscreteSelmer.SurfaceSpreadData.{0} where
  k₀ := ℚ
  surf := exampleSurfaceQ
  ext := exampleSemiabelian
  𝒞 := exampleSurfaceQ.𝒰
  cMap := 𝟙 exampleSurfaceQ.𝒰
  zCover := 0

/-- Concrete rank-0 witness for `SurfaceSpreadData` over `exampleSurfaceQ` (used to witness
`VerticalDVRSchemeData` and the `dimU = 1` branch of `FiniteChoicesData`). -/
noncomputable abbrev exampleSurfaceSpreadData : DiscreteSelmer.SurfaceSpreadData.{0} where
  k₀ := ℚ
  surf := exampleSurfaceQ
  ext := exampleSemiabelianTrivial
  𝒞 := exampleSurfaceQ.𝒰
  cMap := 𝟙 exampleSurfaceQ.𝒰
  zCover := 0

end DiscreteSelmer.Witnesses.SurfaceExamples
