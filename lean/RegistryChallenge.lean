/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Norm.Transitivity
/-! Registry Challenge File (Version 1): pure Mathlib imports, 23 open statements for Comparator. -/
@[expose] public section
namespace DiscreteSelmer.SurfaceSpreading
open CategoryTheory Limits Opposite AlgebraicGeometry MonObj CartesianMonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj
universe u
section QuasiProjective
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable def projectiveSpaceℤ (N : ℕ) : Scheme.{u} := Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ))
noncomputable def projectiveSpaceOver (B : Scheme.{u}) (N : ℕ) : Scheme.{u} := pullback (terminal.from B) (terminal.from (projectiveSpaceℤ.{u} N))
noncomputable def projectiveSpaceOverProj (B : Scheme.{u}) (N : ℕ) : projectiveSpaceOver B N ⟶ B := pullback.fst (terminal.from B) (terminal.from (projectiveSpaceℤ.{u} N))
def IsQuasiProjectiveOver (B : Scheme.{u}) {X : Scheme.{u}} (f : X ⟶ B) : Prop := ∃ (N : ℕ) (j : X ⟶ projectiveSpaceOver B N), IsImmersion j ∧ QuasiCompact j ∧ j ≫ projectiveSpaceOverProj B N = f
end QuasiProjective
structure SmoothCurveOver (k₀ : Type u) [Field k₀] where
  B : Scheme.{u}
  toBase : B ⟶ Spec ↧k₀
  [isIntegral : IsIntegral B]
  [smoothDimOne : SmoothOfRelativeDimension 1 toBase]
  [geomIntegral : GeometricallyIntegral toBase]
  [isSeparated : IsSeparated toBase]
  [quasiCompact : QuasiCompact toBase]
attribute [instance] SmoothCurveOver.isIntegral SmoothCurveOver.smoothDimOne SmoothCurveOver.geomIntegral SmoothCurveOver.isSeparated SmoothCurveOver.quasiCompact
structure SmoothQuasiProjectiveSurfaceOverCurve (k₀ : Type u) [Field k₀] where
  base : SmoothCurveOver k₀
  𝒰 : Scheme.{u}
  toB : 𝒰 ⟶ base.B
  [isIntegral : IsIntegral 𝒰]
  [smoothDimOne : SmoothOfRelativeDimension 1 toB]
  [geomIntegral : GeometricallyIntegral toB]
  [isSeparated : IsSeparated toB]
  [quasiCompact : QuasiCompact toB]
  hQuasiProj : IsQuasiProjectiveOver base.B toB
attribute [instance] SmoothQuasiProjectiveSurfaceOverCurve.isIntegral SmoothQuasiProjectiveSurfaceOverCurve.smoothDimOne SmoothQuasiProjectiveSurfaceOverCurve.geomIntegral SmoothQuasiProjectiveSurfaceOverCurve.isSeparated SmoothQuasiProjectiveSurfaceOverCurve.quasiCompact
noncomputable def SmoothQuasiProjectiveSurfaceOverCurve.verticalFiber {k₀ : Type u} [Field k₀] (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) (s : S.base.B) : Scheme.{u} := S.toB.fiber s
noncomputable def SmoothQuasiProjectiveSurfaceOverCurve.genericCurve {k₀ : Type u} [Field k₀] (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) : Scheme.{u} := S.toB.fiber (genericPoint S.base.B)
class IsAbelianScheme {𝒰 : Scheme.{u}} (A : Over 𝒰) [GrpObj A] : Prop extends IsCommMonObj A, Smooth A.hom, IsProper A.hom, GeometricallyConnected A.hom
noncomputable def splitTorusℤ (r : ℕ) : CommGrp (Over (Spec ↧(ULift.{u} ℤ))) := CommGrp.mk ((Spec ↧(MonoidAlgebra (ULift.{u} ℤ) (Multiplicative (Fin r → ℤ)))).asOver (Spec ↧(ULift.{u} ℤ)))
noncomputable def splitTorusOver (𝒰 : Scheme.{u}) (r : ℕ) : CommGrp (Over 𝒰) := (Over.pullback (specULiftZIsTerminal.from 𝒰)).mapCommGrp.obj (splitTorusℤ.{u} r)
noncomputable abbrev multiplicativeGroupScheme (𝒰 : Scheme.{u}) : CommGrp (Over 𝒰) := splitTorusOver 𝒰 1
class IsTorusOver {𝒰 : Scheme.{u}} (T : Over 𝒰) [GrpObj T] : Prop extends IsCommMonObj T, IsAffineHom T.hom, Smooth T.hom where
  exists_etale_splitting : ∃ (𝒱 : Scheme.{u}) (π : 𝒱 ⟶ 𝒰) (r : ℕ), IsFinite π ∧ Etale π ∧ Surjective π ∧ Nonempty (((Over.pullback π).mapCommGrp.obj (CommGrp.mk T)) ≅ splitTorusOver 𝒱 r)
structure SemiabelianSchemeExtension (𝒰 : Scheme.{u}) where
  T : Over 𝒰
  S : Over 𝒰
  A : Over 𝒰
  [grpT : GrpObj T]
  [grpS : GrpObj S]
  [grpA : GrpObj A]
  [commS : IsCommMonObj S]
  [isTorus : IsTorusOver T]
  [isAbelian : IsAbelianScheme A]
  [smoothS : Smooth S.hom]
  i : T ⟶ S
  q : S ⟶ A
  [homI : IsMonHom i]
  [homQ : IsMonHom q]
  [smoothQ : Smooth q.left]
  [surjQ : Surjective q.left]
  hKer : IsPullback i (toUnit T) q (η[A])
attribute [instance] SemiabelianSchemeExtension.grpT SemiabelianSchemeExtension.grpS SemiabelianSchemeExtension.grpA SemiabelianSchemeExtension.commS SemiabelianSchemeExtension.isTorus SemiabelianSchemeExtension.isAbelian SemiabelianSchemeExtension.smoothS SemiabelianSchemeExtension.homI SemiabelianSchemeExtension.homQ SemiabelianSchemeExtension.smoothQ SemiabelianSchemeExtension.surjQ
noncomputable def groupSchemeEtalePresheaf (X : Scheme.{u}) (G : Over X) [GrpObj G] [IsCommMonObj G] : (X.Etale)ᵒᵖ ⥤ AddCommGrpCat.{u} := { obj := fun U => letI : CommGroup (Over.mk U.unop.hom ⟶ G) := Hom.commGroup; AddCommGrpCat.of (Additive (Over.mk U.unop.hom ⟶ G)), map := fun {U V} φ => letI : CommGroup (Over.mk U.unop.hom ⟶ G) := Hom.commGroup; letI : CommGroup (Over.mk V.unop.hom ⟶ G) := Hom.commGroup; let f : Over.mk V.unop.hom ⟶ Over.mk U.unop.hom := Over.homMk φ.unop.left (by simp); AddCommGrpCat.ofHom { toFun := fun g => Additive.ofMul (f ≫ Additive.toMul g), map_zero' := congrArg Additive.ofMul (((yonedaGrpObj G).map f.op).hom.map_one), map_add' := fun g₁ g₂ => congrArg Additive.ofMul (((yonedaGrpObj G).map f.op).hom.map_mul (Additive.toMul g₁) (Additive.toMul g₂)) }, map_id := fun U => by apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro g; exact congrArg Additive.ofMul (by ext; exact Category.id_comp _), map_comp := fun {U V W} φ ψ => by apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro g; exact congrArg Additive.ofMul (by ext; exact Category.assoc _ _ _) }
noncomputable def groupSchemeEtaleSheaf (X : Scheme.{u}) (G : Over X) [GrpObj G] [IsCommMonObj G] : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} := (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (groupSchemeEtalePresheaf X G)
noncomputable def groupSchemeEtaleCohomology (X : Scheme.{u}) (G : Over X) [GrpObj G] [IsCommMonObj G] (n : ℕ) : Type u := Sheaf.H (groupSchemeEtaleSheaf X G) n
noncomputable instance instAddCommGroupEtaleCohomology (X : Scheme.{u}) (G : Over X) [GrpObj G] [IsCommMonObj G] (n : ℕ) : AddCommGroup (groupSchemeEtaleCohomology X G n) := inferInstanceAs (AddCommGroup (Sheaf.H (groupSchemeEtaleSheaf X G) n))
noncomputable abbrev groupSchemeEtaleH1 (X : Scheme.{u}) (G : Over X) [GrpObj G] [IsCommMonObj G] : Type u := groupSchemeEtaleCohomology X G 1
noncomputable def pullBackCommGrp {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X) [GrpObj G] [IsCommMonObj G] : CommGrp (Over C) := (Over.pullback f).mapCommGrp.obj (CommGrp.mk G)
noncomputable def groupSchemeEtaleH1Over {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X) [GrpObj G] [IsCommMonObj G] : Type u := groupSchemeEtaleCohomology C (pullBackCommGrp f G).X 1
noncomputable instance instAddCommGroupEtaleH1Over {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X) [GrpObj G] [IsCommMonObj G] : AddCommGroup (groupSchemeEtaleH1Over f G) := instAddCommGroupEtaleCohomology C (pullBackCommGrp f G).X 1
structure RelativeEtaleCoordinateDVR {k₀ : Type u} [Field k₀] (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) (s : S.base.B) (y : S.𝒰) (hy : S.toB y = s) where
  V : S.base.B.Opens
  hV : IsAffineOpen V
  hsV : s ∈ V
  W : S.𝒰.Opens
  hW : IsAffineOpen W
  hyW : y ∈ W
  hWV : W ≤ S.toB ⁻¹ᵁ V
  t : Γ(S.𝒰, W)
  ht_vanish : S.𝒰.evaluation W y hyW t = 0
  ht_etale : (Polynomial.eval₂RingHom (S.toB.appLE V W hWV).hom t).Etale
  p_y : PrimeSpectrum (Γ(S.𝒰, W) ⧸ Ideal.span ({t} : Set Γ(S.𝒰, W)))
  hp_y_map : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({t} : Set Γ(S.𝒰, W))))) ≫ hW.fromSpec) p_y = y
  [isDomainR : IsDomain (Localization.AtPrime p_y.asIdeal)]
  [isDVRR : IsDiscreteValuationRing (Localization.AtPrime p_y.asIdeal)]
attribute [instance] RelativeEtaleCoordinateDVR.isDomainR RelativeEtaleCoordinateDVR.isDVRR
abbrev RelativeEtaleCoordinateDVR.R {k₀ : Type u} [Field k₀] {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s} (D : RelativeEtaleCoordinateDVR S s y hy) : Type u := Localization.AtPrime D.p_y.asIdeal
noncomputable def RelativeEtaleCoordinateDVR.specToU {k₀ : Type u} [Field k₀] {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s} (D : RelativeEtaleCoordinateDVR S s y hy) : Spec ↧D.R ⟶ S.𝒰 := Spec.map (CommRingCat.ofHom (algebraMap _ D.R)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({D.t} : Set Γ(S.𝒰, D.W))))) ≫ D.hW.fromSpec
noncomputable def RelativeEtaleCoordinateDVR.specFracToU {k₀ : Type u} [Field k₀] {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s} (D : RelativeEtaleCoordinateDVR S s y hy) : Spec ↧(FractionRing D.R) ⟶ S.𝒰 := Spec.map (CommRingCat.ofHom (algebraMap D.R (FractionRing D.R))) ≫ D.specToU
theorem valuative_extend_over_dvr {k₀ : Type u} [Field k₀] {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s} (D : RelativeEtaleCoordinateDVR S s y hy) {𝒞 : Scheme.{u}} (cMap : 𝒞 ⟶ S.𝒰) [IsFinite cMap] (ptJ : Spec ↧(FractionRing D.R) ⟶ 𝒞) (hcomm : ptJ ≫ cMap = D.specFracToU) : ∃! ptR : Spec ↧D.R ⟶ 𝒞, Spec.map (CommRingCat.ofHom (algebraMap D.R (FractionRing D.R))) ≫ ptR = ptJ ∧ ptR ≫ cMap = D.specToU := by have hProper : IsProper cMap := inferInstance; have hVC : ValuativeCriterion cMap := ((congrFun (congrFun (congrFun IsProper.eq_valuativeCriterion 𝒞) S.𝒰) cMap).mp hProper).1.1.1; let sq : ValuativeCommSq cMap := { R := D.R, K := FractionRing D.R, i₁ := ptJ, i₂ := D.specToU, commSq := ⟨hcomm⟩ }; obtain ⟨⟨ptR, h1, h2⟩⟩ := (ValuativeCriterion.existence hVC) sq; refine ⟨ptR, ⟨h1, h2⟩, fun ptR' ⟨h1', h2'⟩ => ?_⟩; have hSub := (ValuativeCriterion.uniqueness hVC) sq; exact congrArg (fun l => l.l) (hSub.elim ⟨ptR', h1', h2'⟩ ⟨ptR, h1, h2⟩)
end DiscreteSelmer.SurfaceSpreading
namespace DiscreteSelmer
universe u
noncomputable def normUnitsHom (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] : Lˣ →* Kˣ := Units.map (Algebra.norm K)
noncomputable def normSubgroup (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] : Subgroup Kˣ := (normUnitsHom K L).range
abbrev NormQuotient (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] := Kˣ ⧸ normSubgroup K L
structure LocalPlaceData (K L : Type u) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] where
  Kv : Type u
  [instFieldKv : Field Kv]
  [instAlgKKv : Algebra K Kv]
  Iw : Type u
  [instFintypeIw : Fintype Iw]
  [instNonemptyIw : Nonempty Iw]
  Lw : Iw → Type u
  [instFieldLw : ∀ i, Field (Lw i)]
  [instAlgKvLw : ∀ i, Algebra Kv (Lw i)]
  [instAlgLLw : ∀ i, Algebra L (Lw i)]
  [instFinDimLw : ∀ i, FiniteDimensional Kv (Lw i)]
  norm_compat : ∀ x : Lˣ, algebraMap K Kv (Algebra.norm K (x : L)) = ∏ i : Iw, Algebra.norm Kv (algebraMap L (Lw i) (x : L))
attribute [instance] LocalPlaceData.instFieldKv LocalPlaceData.instAlgKKv LocalPlaceData.instFintypeIw LocalPlaceData.instNonemptyIw LocalPlaceData.instFieldLw LocalPlaceData.instAlgKvLw LocalPlaceData.instAlgLLw LocalPlaceData.instFinDimLw
noncomputable def productNormHom {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (P : LocalPlaceData K L) : (∀ i : P.Iw, (P.Lw i)ˣ) →* P.Kvˣ := { toFun u := ∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (u i), map_one' := by change (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (1 : (P.Lw i)ˣ)) = 1; exact Finset.prod_eq_one fun i _ => map_one (normUnitsHom P.Kv (P.Lw i)), map_mul' u v := by change (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (u i * v i)) = (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (u i)) * (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (v i)); rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => map_mul (normUnitsHom P.Kv (P.Lw i)) (u i) (v i) }
noncomputable def productNormSubgroup {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (P : LocalPlaceData K L) : Subgroup P.Kvˣ := (productNormHom P).range
noncomputable def localNormPreimage {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (P : LocalPlaceData K L) : Subgroup Kˣ := (productNormSubgroup P).comap (Units.map (algebraMap K P.Kv).toMonoidHom)
theorem normSubgroup_le_localNormPreimage {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] (P : LocalPlaceData K L) : normSubgroup K L ≤ localNormPreimage P := by rintro _ ⟨x, rfl⟩; refine ⟨fun i => Units.map (algebraMap L (P.Lw i)).toMonoidHom x, ?_⟩; apply Units.ext; have hval : ((productNormHom P (fun i => Units.map (algebraMap L (P.Lw i)).toMonoidHom x)) : P.Kv) = ∏ i : P.Iw, Algebra.norm P.Kv (algebraMap L (P.Lw i) (x : L)) := (by change ((Units.coeHom P.Kv) (∏ i : P.Iw, normUnitsHom P.Kv (P.Lw i) (Units.map (algebraMap L (P.Lw i)).toMonoidHom x))) = _; rw [map_prod]; rfl); rw [hval]; exact (P.norm_compat x).symm
noncomputable def torusLocalizationHom {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {V : Type u} (places : V → LocalPlaceData K L) : NormQuotient K L →* (∀ v : V, (places v).Kvˣ ⧸ productNormSubgroup (places v)) := MonoidHom.pi fun v : V => QuotientGroup.lift (normSubgroup K L) ((QuotientGroup.mk' (productNormSubgroup (places v))).comp (Units.map (algebraMap K (places v).Kv).toMonoidHom)) (fun _ hx => (QuotientGroup.eq_one_iff _).2 (normSubgroup_le_localNormPreimage (places v) hx))
noncomputable def shaSubgroup {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {V : Type u} (places : V → LocalPlaceData K L) : Subgroup (NormQuotient K L) := (torusLocalizationHom places).ker
abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)
structure NumberFieldNormInputs (E E' : Type u) [Field E] [Field E'] [NumberField E] [NumberField E'] [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E'] (m : ℕ) where
  hm : 0 < m
  B : Type u
  [instCommGroupB : CommGroup B]
  galIso : (E' ≃ₐ[E] E') ≃* B
  hexp : ∀ σ : B, σ ^ m = 1
  Places : Type u
  localNorm : Places → Subgroup Eˣ
  global_le_local : ∀ v : Places, normSubgroup E E' ≤ localNorm v
  decompGroup : Places → Subgroup B
  localReciprocity : ∀ v : Places, Eˣ →* decompGroup v
  localReciprocity_ker_le : ∀ v : Places, (localReciprocity v).ker ≤ localNorm v
  [knot_finite : Finite ((iInf localNorm : Subgroup Eˣ) ⧸ (normSubgroup E E').subgroupOf (iInf localNorm : Subgroup Eˣ))]
  tateDualEmbed : (Additive ((iInf localNorm : Subgroup Eˣ) ⧸ (normSubgroup E E').subgroupOf (iInf localNorm : Subgroup Eˣ)) →+ QModZ) →+ AlternatingMap ℤ (Additive B) QModZ (Fin 2)
  tateDualEmbed_inj : Function.Injective tateDualEmbed
attribute [instance] NumberFieldNormInputs.instCommGroupB NumberFieldNormInputs.knot_finite
structure LocalCurvePlaceData (m : ℕ) where
  Rv : Type u
  [instCommRingRv : CommRing Rv]
  [instIsDomainRv : IsDomain Rv]
  [instDVRRv : IsDiscreteValuationRing Rv]
  [instCompleteRv : IsAdicComplete (IsLocalRing.maximalIdeal Rv) Rv]
  Kv : Type u
  [instFieldKv : Field Kv]
  [instAlgRvKv : Algebra Rv Kv]
  [instFracRvKv : IsFractionRing Rv Kv]
  Lw : Type u
  [instFieldLw : Field Lw]
  [instAlgKvLw : Algebra Kv Lw]
  [instFinDimLw : FiniteDimensional Kv Lw]
  [instGaloisLw : IsGalois Kv Lw]
  Ow : Type u
  [instCommRingOw : CommRing Ow]
  [instIsDomainOw : IsDomain Ow]
  [instDVROw : IsDiscreteValuationRing Ow]
  [instAlgRvOw : Algebra Rv Ow]
  [instAlgOwLw : Algebra Ow Lw]
  [instLocalHom : IsLocalHom (algebraMap Rv Ow)]
  [instNumFieldE : NumberField (IsLocalRing.ResidueField Rv)]
  [instNumFieldE' : NumberField (IsLocalRing.ResidueField Ow)]
  [instAlgEE' : Algebra (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Ow)]
  [instFinDimEE' : FiniteDimensional (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Ow)]
  [instGaloisEE' : IsGalois (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Ow)]
  alg_compat : ∀ r : Rv, algebraMap Kv Lw (algebraMap Rv Kv r) = algebraMap Ow Lw (algebraMap Rv Ow r)
  e_v : ℕ
  he_v_pos : 0 < e_v
  hm_pos : 0 < m
  hcomm_loc : IsMulCommutative (Lw ≃ₐ[Kv] Lw)
  hexp_loc : ∀ σ : Lw ≃ₐ[Kv] Lw, σ ^ m = 1
  inertiaGen : Lw ≃ₐ[Kv] Lw
  inertiaGen_order : orderOf inertiaGen = e_v
  unitNorm : Owˣ →* Rvˣ
  unitNorm_compat : ∀ u : Owˣ, Units.map (algebraMap Rv Kv).toMonoidHom (unitNorm u) = normUnitsHom Kv Lw (Units.map (algebraMap Ow Lw).toMonoidHom u)
  unitNorm_residue : ∀ u : Owˣ, IsLocalRing.residue Rv (unitNorm u : Rv) = (Algebra.norm (IsLocalRing.ResidueField Rv) (IsLocalRing.residue Ow (u : Ow))) ^ e_v
  residueInputs : NumberFieldNormInputs (IsLocalRing.ResidueField Rv) (IsLocalRing.ResidueField Ow) m
attribute [instance] LocalCurvePlaceData.instCommRingRv LocalCurvePlaceData.instIsDomainRv LocalCurvePlaceData.instDVRRv LocalCurvePlaceData.instCompleteRv LocalCurvePlaceData.instFieldKv LocalCurvePlaceData.instAlgRvKv LocalCurvePlaceData.instFracRvKv LocalCurvePlaceData.instFieldLw LocalCurvePlaceData.instAlgKvLw LocalCurvePlaceData.instFinDimLw LocalCurvePlaceData.instGaloisLw LocalCurvePlaceData.instCommRingOw LocalCurvePlaceData.instIsDomainOw LocalCurvePlaceData.instDVROw LocalCurvePlaceData.instAlgRvOw LocalCurvePlaceData.instAlgOwLw LocalCurvePlaceData.instLocalHom LocalCurvePlaceData.instNumFieldE LocalCurvePlaceData.instNumFieldE' LocalCurvePlaceData.instAlgEE' LocalCurvePlaceData.instFinDimEE' LocalCurvePlaceData.instGaloisEE'
structure VerticalSpreadingData (K L : Type u) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] where
  badPrimes : Finset ℕ
  Rp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → Type u
  [instCommRingRp : ∀ p hp hnot, CommRing (Rp p hp hnot)]
  [instIsDomainRp : ∀ p hp hnot, IsDomain (Rp p hp hnot)]
  [instDVRRp : ∀ p hp hnot, IsDiscreteValuationRing (Rp p hp hnot)]
  [instAlgRpK : ∀ p hp hnot, Algebra (Rp p hp hnot) K]
  [instFracRpK : ∀ p hp hnot, IsFractionRing (Rp p hp hnot) K]
  Sp : ∀ p : ℕ, p.Prime → p ∉ badPrimes → Type u
  [instCommRingSp : ∀ p hp hnot, CommRing (Sp p hp hnot)]
  [instIsDomainSp : ∀ p hp hnot, IsDomain (Sp p hp hnot)]
  [instDVRSp : ∀ p hp hnot, IsDiscreteValuationRing (Sp p hp hnot)]
  [instAlgSpL : ∀ p hp hnot, Algebra (Sp p hp hnot) L]
  [instFracSpL : ∀ p hp hnot, IsFractionRing (Sp p hp hnot) L]
  [instAlgRpSp : ∀ p hp hnot, Algebra (Rp p hp hnot) (Sp p hp hnot)]
  [instAlgRpL : ∀ p hp hnot, Algebra (Rp p hp hnot) L]
  [instTowerRpSpL : ∀ p hp hnot, IsScalarTower (Rp p hp hnot) (Sp p hp hnot) L]
  [instTowerRpKL : ∀ p hp hnot, IsScalarTower (Rp p hp hnot) K L]
  hSp_integral : ∀ p hp hnot, Algebra.IsIntegral (Rp p hp hnot) (Sp p hp hnot)
  hp_unif_down : ∀ p hp hnot, Irreducible (p : Rp p hp hnot)
  hp_unif_up : ∀ p hp hnot, Irreducible (p : Sp p hp hnot)
  hq_unit : ∀ p hp hnot (q : ℕ), q.Prime → q ≠ p → IsUnit (q : Rp p hp hnot)
attribute [instance] VerticalSpreadingData.instCommRingRp VerticalSpreadingData.instIsDomainRp VerticalSpreadingData.instDVRRp VerticalSpreadingData.instAlgRpK VerticalSpreadingData.instFracRpK VerticalSpreadingData.instCommRingSp VerticalSpreadingData.instIsDomainSp VerticalSpreadingData.instDVRSp VerticalSpreadingData.instAlgSpL VerticalSpreadingData.instFracSpL VerticalSpreadingData.instAlgRpSp VerticalSpreadingData.instAlgRpL VerticalSpreadingData.instTowerRpSpL VerticalSpreadingData.instTowerRpKL
def kummerSemidirectAction {Γ : Type u} [Group Γ] (m : ℕ) (χ : Γ →* (ZMod m)ˣ) : Γ →* MulAut (Multiplicative (Fin 4 × Γ → ZMod m)) where
  toFun τ :=
    { toFun := fun f => Multiplicative.ofAdd fun p => ((χ τ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ⁻¹ * p.2)
      invFun := fun f => Multiplicative.ofAdd fun p => ((χ τ⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ * p.2)
      left_inv := fun f => by apply Multiplicative.toAdd.injective; funext p; change ((χ τ⁻¹ : (ZMod m)ˣ) : ZMod m) * (((χ τ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ⁻¹ * (τ * p.2))) = Multiplicative.toAdd f p; rw [← mul_assoc, inv_mul_cancel_left]; have h1 : ((χ τ⁻¹ : (ZMod m)ˣ) : ZMod m) * ((χ τ : (ZMod m)ˣ) : ZMod m) = 1 := (by rw [map_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]); rw [h1, one_mul]
      right_inv := fun f => by apply Multiplicative.toAdd.injective; funext p; change ((χ τ : (ZMod m)ˣ) : ZMod m) * (((χ τ⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ * (τ⁻¹ * p.2))) = Multiplicative.toAdd f p; rw [← mul_assoc, mul_inv_cancel_left]; have h1 : ((χ τ : (ZMod m)ˣ) : ZMod m) * ((χ τ⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := (by rw [map_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]); rw [h1, one_mul]
      map_mul' := fun f g => by apply Multiplicative.toAdd.injective; funext p; change ((χ τ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd f (p.1, τ⁻¹ * p.2) + Multiplicative.toAdd g (p.1, τ⁻¹ * p.2)) = ((χ τ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ⁻¹ * p.2) + ((χ τ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd g (p.1, τ⁻¹ * p.2); exact mul_add _ _ _ }
  map_one' := by apply MulEquiv.ext; intro f; apply Multiplicative.toAdd.injective; funext p; change ((χ 1 : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, 1⁻¹ * p.2) = Multiplicative.toAdd f p; rw [map_one, Units.val_one, one_mul, inv_one, one_mul]
  map_mul' τ₁ τ₂ := by apply MulEquiv.ext; intro f; apply Multiplicative.toAdd.injective; funext p; change ((χ (τ₁ * τ₂) : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, (τ₁ * τ₂)⁻¹ * p.2) = ((χ τ₁ : (ZMod m)ˣ) : ZMod m) * (((χ τ₂ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd f (p.1, τ₂⁻¹ * (τ₁⁻¹ * p.2))); rw [map_mul, Units.val_mul, mul_inv_rev, mul_assoc, mul_assoc]
def kummerQuotientMap {Γ : Type u} [Group Γ] [Fintype Γ] (m : ℕ) (χ : Γ →* (ZMod m)ˣ) : SemidirectProduct (Multiplicative (Fin 4 × Γ → ZMod m)) Γ (kummerSemidirectAction m χ) →* Multiplicative (Fin 4 → ZMod m) where
  toFun x := Multiplicative.ofAdd fun i => ∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd x.left (i, σ)
  map_one' := by apply Multiplicative.toAdd.injective; funext i; change (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (0 : ZMod m)) = 0; exact Finset.sum_eq_zero fun _ _ => mul_zero _
  map_mul' x y := by apply Multiplicative.toAdd.injective; funext i; change (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd x.left (i, σ) + ((χ x.right : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, x.right⁻¹ * σ))) = (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd x.left (i, σ)) + (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, σ)); have hsplit : (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd x.left (i, σ) + ((χ x.right : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, x.right⁻¹ * σ))) = (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd x.left (i, σ)) + (∑ σ : Γ, (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (((χ x.right : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, x.right⁻¹ * σ))) := (by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ => mul_add _ _ _); rw [hsplit]; congr 1; refine Fintype.sum_equiv (Equiv.mulLeft x.right⁻¹) _ _ fun σ => ?_; change (((χ σ)⁻¹ : (ZMod m)ˣ) : ZMod m) * (((χ x.right : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, x.right⁻¹ * σ)) = (((χ (x.right⁻¹ * σ))⁻¹ : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd y.left (i, x.right⁻¹ * σ); rw [← mul_assoc]; congr 1; rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul]
noncomputable def ratFuncXSubCUnit {Ω : Type u} [Field Ω] (c : Ω) : (RatFunc Ω)ˣ := Units.mk0 (algebraMap (Polynomial Ω) (RatFunc Ω) (Polynomial.X - Polynomial.C c)) (fun h0 => Polynomial.X_sub_C_ne_zero c ((RatFunc.algebraMap_injective Ω) (h0.trans (map_zero _).symm)))
structure AbelianPlaceFactor (K L : Type u) [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] (m : ℕ) (P : LocalPlaceData K L) where
  factorPlace : LocalCurvePlaceData.{u} m
  factorIndex : P.Iw
  factorIsoKv : factorPlace.Kv ≃+* P.Kv
  factorIsoLw : factorPlace.Lw ≃+* P.Lw factorIndex
  factorIso_compat : ∀ x : factorPlace.Kv, factorIsoLw (algebraMap factorPlace.Kv factorPlace.Lw x) = algebraMap P.Kv (P.Lw factorIndex) (factorIsoKv x)
  primeUnitInRv : ∀ p : ℕ, p.Prime → factorPlace.Rvˣ
  primeUnitInRv_compat : ∀ (p : ℕ) (hp : p.Prime), factorIsoKv (algebraMap factorPlace.Rv factorPlace.Kv (primeUnitInRv p hp : _)) = algebraMap K P.Kv (p : K)
def IsRegularOverBase (k : Type u) [Field k] (L₀ : Type u) [Field L₀] [Algebra (RatFunc k) L₀] : Prop :=
  ∀ (x : L₀) (P : Polynomial k), P ≠ 0 → P.eval₂ ((algebraMap (RatFunc k) L₀).comp ((algebraMap (Polynomial k) (RatFunc k)).comp Polynomial.C)) x = 0 → ∃ c : k, algebraMap (RatFunc k) L₀ (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c)) = x
structure CurvePullbackData {k K : Type u} [Field k] [Field K] [CharZero K] (m : ℕ) (Places : Type u) (L₀ : Type u) [Field L₀] [Algebra (RatFunc k) L₀] where
  L : Type u
  [instFieldL : Field L]
  [instAlgKL : Algebra K L]
  [instFinDimKL : FiniteDimensional K L]
  [instGaloisKL : IsGalois K L]
  placeData : Places → LocalPlaceData K L
  tMap : RatFunc k →+* K
  pullbackEmb : L₀ →+* L
  pullbackEmb_compat : ∀ x : RatFunc k, pullbackEmb (algebraMap (RatFunc k) L₀ x) = algebraMap K L (tMap x)
  galEquiv : Nonempty ((L ≃ₐ[K] L) ≃* (L₀ ≃ₐ[RatFunc k] L₀))
  placeFactors : Nonempty (∀ v : Places, AbelianPlaceFactor K L m (placeData v))
  verticalData : Nonempty (VerticalSpreadingData K L)
attribute [instance] CurvePullbackData.instFieldL CurvePullbackData.instAlgKL CurvePullbackData.instFinDimKL CurvePullbackData.instGaloisKL
structure NumberFieldCurveData (m : ℕ) where
  hm : 1 < m
  k : Type u
  [instFieldk : Field k]
  [instNumFieldk : NumberField k]
  K : Type u
  [instFieldK : Field K]
  [instCharZeroK : CharZero K]
  [instAlgkK : Algebra k K]
  F : Type u
  [instFieldF : Field F]
  [instAlgkF : Algebra k F]
  [instFinDimkF : FiniteDimensional k F]
  [instGaloiskF : IsGalois k F]
  χ : (F ≃ₐ[k] F) →* (ZMod m)ˣ
  kummerOverLine : ∀ (a : Fin 4 → F), Function.Injective (fun p : Fin 4 × (F ≃ₐ[k] F) => p.2 (a p.1)) → (∀ (e : Fin 4 × (F ≃ₐ[k] F) → ℕ) (g : (RatFunc F)ˣ), (∏ p : Fin 4 × (F ≃ₐ[k] F), (ratFuncXSubCUnit (p.2 (a p.1))) ^ (e p)) = g ^ m → ∀ p, m ∣ e p) → Σ' (M : Type u) (_ : Field M) (_ : Algebra (RatFunc k) M) (_ : Algebra (RatFunc F) M) (_ : FiniteDimensional (RatFunc k) M) (_ : IsGalois (RatFunc k) M) (rad : Fin 4 × (F ≃ₐ[k] F) → M), (∀ p, rad p ^ m = algebraMap (RatFunc F) M (ratFuncXSubCUnit (p.2 (a p.1)) : RatFunc F)) ∧ Algebra.adjoin (RatFunc F) (Set.range rad) = ⊤ ∧ (∀ c : k, algebraMap (RatFunc F) M (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C (algebraMap k F c))) = algebraMap (RatFunc k) M (algebraMap (Polynomial k) (RatFunc k) (Polynomial.C c))) ∧ IsRegularOverBase F M ∧
      ∃ eM : (M ≃ₐ[RatFunc k] M) ≃* SemidirectProduct (Multiplicative (Fin 4 × (F ≃ₐ[k] F) → ZMod m)) (F ≃ₐ[k] F) (kummerSemidirectAction m χ), ∀ (g : M ≃ₐ[RatFunc k] M) (c : F), g (algebraMap (RatFunc F) M (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C c))) = algebraMap (RatFunc F) M (algebraMap (Polynomial F) (RatFunc F) (Polynomial.C ((eM g).right c)))
  Places : Type u
  [instNonemptyPlaces : Nonempty Places]
  pullbackCover : ∀ (L₀ : Type u) [Field L₀] [Algebra (RatFunc k) L₀] [FiniteDimensional (RatFunc k) L₀] [IsGalois (RatFunc k) L₀], Nonempty ((L₀ ≃ₐ[RatFunc k] L₀) ≃* Multiplicative (Fin 4 → ZMod m)) → IsRegularOverBase k L₀ → CurvePullbackData.{u} (k := k) (K := K) m Places L₀
attribute [instance] NumberFieldCurveData.instFieldk NumberFieldCurveData.instNumFieldk NumberFieldCurveData.instFieldK NumberFieldCurveData.instCharZeroK NumberFieldCurveData.instAlgkK NumberFieldCurveData.instFieldF NumberFieldCurveData.instAlgkF NumberFieldCurveData.instFinDimkF NumberFieldCurveData.instGaloiskF NumberFieldCurveData.instNonemptyPlaces
structure BranchLocalDVRData (L : Type) [Field L] [Algebra (RatFunc ℚ) L] [FiniteDimensional (RatFunc ℚ) L] (r₀ r₁ r₂ : L) (P : LocalPlaceData (RatFunc ℚ) L) where
  i₀ : P.Iw
  Rv : Type
  [instCommRingRv : CommRing Rv]
  [instIsDomainRv : IsDomain Rv]
  [instDVRRv : IsDiscreteValuationRing Rv]
  [instCompleteRv : IsAdicComplete (IsLocalRing.maximalIdeal Rv) Rv]
  [instCharZeroRes : CharZero (IsLocalRing.ResidueField Rv)]
  [instAlgRvKv : Algebra Rv P.Kv]
  alg_compat_loc : ∀ x : RatFunc ℚ, algebraMap L (P.Lw i₀) (algebraMap (RatFunc ℚ) L x) = algebraMap P.Kv (P.Lw i₀) (algebraMap (RatFunc ℚ) P.Kv x)
  hgen_loc : Algebra.adjoin P.Kv ({algebraMap L (P.Lw i₀) r₀, algebraMap L (P.Lw i₀) r₁, algebraMap L (P.Lw i₀) r₂} : Set (P.Lw i₀)) = ⊤
  kind : Fin 4
  hkind0 : kind = 0 → ∃ u : Rvˣ, algebraMap Rv P.Kv (u : Rv) = algebraMap (RatFunc ℚ) P.Kv (((ratFuncXSubCUnit (25 : ℚ) : RatFunc ℚ) / (ratFuncXSubCUnit (9 : ℚ) : RatFunc ℚ))) ∧ IsLocalRing.residue Rv (u : Rv) = ((-25 : ℚ) / (-9 : ℚ) : IsLocalRing.ResidueField Rv)
  hkind1 : kind = 1 → ∃ u : Rvˣ, algebraMap Rv P.Kv (u : Rv) = algebraMap (RatFunc ℚ) P.Kv (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ) ∧ IsLocalRing.residue Rv (u : Rv) = ((9 : ℚ) : IsLocalRing.ResidueField Rv)
  hkind2 : kind = 2 → ∃ u : Rvˣ, algebraMap Rv P.Kv (u : Rv) = algebraMap (RatFunc ℚ) P.Kv (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ) ∧ IsLocalRing.residue Rv (u : Rv) = ((25 : ℚ) : IsLocalRing.ResidueField Rv)
  hkind3 : kind = 3 → ∃ u : Rvˣ, algebraMap Rv P.Kv (u : Rv) = algebraMap (RatFunc ℚ) P.Kv (((ratFuncXSubCUnit (9 : ℚ) : RatFunc ℚ) / (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ))) ∧ IsLocalRing.residue Rv (u : Rv) = 1
attribute [instance] BranchLocalDVRData.instCommRingRv BranchLocalDVRData.instIsDomainRv BranchLocalDVRData.instDVRRv BranchLocalDVRData.instCompleteRv BranchLocalDVRData.instCharZeroRes BranchLocalDVRData.instAlgRvKv
structure QSevenDimTorusData where
  L : Type
  [instFieldL : Field L]
  [instAlgQL : Algebra (RatFunc ℚ) L]
  [instFinDimQL : FiniteDimensional (RatFunc ℚ) L]
  r₀ : L
  r₁ : L
  r₂ : L
  hr₀ : r₀ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (0 : ℚ) : RatFunc ℚ)
  hr₁ : r₁ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (9 : ℚ) : RatFunc ℚ)
  hr₂ : r₂ ^ 2 = algebraMap (RatFunc ℚ) L (ratFuncXSubCUnit (25 : ℚ) : RatFunc ℚ)
  hgen : Algebra.adjoin (RatFunc ℚ) ({r₀, r₁, r₂} : Set L) = ⊤
  Places : Type
  [instNonemptyPlaces : Nonempty Places]
  placeData : Places → LocalPlaceData (RatFunc ℚ) L
  branchPlaces : Set Places
  branchDVR : ∀ v ∈ branchPlaces, BranchLocalDVRData L r₀ r₁ r₂ (placeData v)
  unramFactor : ∀ v ∉ branchPlaces, AbelianPlaceFactor (RatFunc ℚ) L 2 (placeData v)
  unram_ev_one : ∀ v (hv : v ∉ branchPlaces), (unramFactor v hv).factorPlace.e_v = 1
  verticalData : VerticalSpreadingData (RatFunc ℚ) L
attribute [instance] QSevenDimTorusData.instFieldL QSevenDimTorusData.instAlgQL QSevenDimTorusData.instFinDimQL QSevenDimTorusData.instNonemptyPlaces
structure EverywhereGoodReductionData (m : ℕ) where
  hm : 1 < m
  K : Type u
  [instFieldK : Field K]
  [instCharZeroK : CharZero K]
  Div : Type u
  [instAddDiv : AddCommGroup Div]
  hDiv_torsFree : ∀ (n : ℕ) (x : Div), 0 < n → n • x = 0 → x = 0
  divMap : Additive Kˣ →+ Div
  D : Fin 3 → Div
  f : Fin 3 → Kˣ
  hdiv_f : ∀ i : Fin 3, divMap (Additive.ofMul (f i)) = m • D i
  hD_indep : ∀ (a : Fin 3 → ℕ) (g : Kˣ), (∑ i : Fin 3, a i • D i) = divMap (Additive.ofMul g) → ∀ i : Fin 3, m ∣ a i
  L : Type u
  [instFieldL : Field L]
  [instAlgKL : Algebra K L]
  [instFinDimKL : FiniteDimensional K L]
  r : Fin 3 → L
  hr : ∀ i : Fin 3, r i ^ m = algebraMap K L (f i : K)
  hgen : Algebra.adjoin K (Set.range r) = ⊤
  kummerDeg : (∀ (a : Fin 3 → ℕ) (g : Kˣ), (∏ i : Fin 3, (f i) ^ (a i)) = g ^ m → ∀ i : Fin 3, m ∣ a i) → Module.finrank K L = m ^ 3
  Places : Type u
  [instNonemptyPlaces : Nonempty Places]
  placeData : Places → LocalPlaceData K L
  placeFactor : ∀ v : Places, AbelianPlaceFactor K L m (placeData v)
  ordAt : Places → Div →+ ℤ
  unram_of_dvd_ord : ∀ v : Places, (∀ i : Fin 3, (m : ℤ) ∣ ordAt v (divMap (Additive.ofMul (f i)))) → (placeFactor v).factorPlace.e_v = 1
  verticalData : VerticalSpreadingData K L
attribute [instance] EverywhereGoodReductionData.instFieldK EverywhereGoodReductionData.instCharZeroK EverywhereGoodReductionData.instAddDiv EverywhereGoodReductionData.instFieldL EverywhereGoodReductionData.instAlgKL EverywhereGoodReductionData.instFinDimKL EverywhereGoodReductionData.instNonemptyPlaces
structure AbelianGeomBrauerData where
  H1_Ubar_A_Gk : Type u
  [instAdd1 : AddCommGroup H1_Ubar_A_Gk]
  H1_U'bar_A_Gk : Type u
  [instAdd2 : AddCommGroup H1_U'bar_A_Gk]
  H1_U'bar_A : Type u
  [instAdd2full : AddCommGroup H1_U'bar_A]
  invariantsIncl : H1_U'bar_A_Gk →+ H1_U'bar_A
  invariantsIncl_inj : Function.Injective invariantsIncl
  H1_U'bar_P_Gk : Type u
  [instAdd3 : AddCommGroup H1_U'bar_P_Gk]
  H2_Ybar_Gm_Gk : Type u
  [instAdd4 : AddCommGroup H2_Ybar_Gm_Gk]
  H1_U'bar_A2 : Type u
  [instAdd5 : AddCommGroup H1_U'bar_A2]
  shrink : H1_Ubar_A_Gk →+ H1_U'bar_A_Gk
  shrink_inj : Function.Injective shrink
  bidual : H1_U'bar_A_Gk →+ H1_U'bar_P_Gk
  oneSubInv : H1_U'bar_P_Gk →+ H1_U'bar_A_Gk
  oneSubInv_bidual : ∀ x, oneSubInv (bidual x) = 2 • x
  lerayLift : H1_U'bar_P_Gk →+ H2_Ybar_Gm_Gk
  lerayLift_inj : Function.Injective lerayLift
  kummer2 : H1_U'bar_A2 →+ H1_U'bar_A
  kummer2_surj_two_tors : ∀ x : H1_U'bar_A, 2 • x = 0 → ∃ y : H1_U'bar_A2, kummer2 y = x
  hH1_torsion : ∀ x : H1_U'bar_A_Gk, ∃ n : ℕ, 0 < n ∧ n • x = 0
  [hA2_finite : Finite H1_U'bar_A2]
  [hBr_finite : Finite { b : H2_Ybar_Gm_Gk // ∃ n : ℕ, 0 < n ∧ n • b = 0 }]
attribute [instance] AbelianGeomBrauerData.instAdd1 AbelianGeomBrauerData.instAdd2 AbelianGeomBrauerData.instAdd2full AbelianGeomBrauerData.instAdd3 AbelianGeomBrauerData.instAdd4 AbelianGeomBrauerData.instAdd5 AbelianGeomBrauerData.hA2_finite AbelianGeomBrauerData.hBr_finite
structure FiniteLevelKummerData (H1_U_A H1_kc_Ac Ac_kc : Type u) [AddCommGroup H1_U_A] [AddCommGroup H1_kc_Ac] [AddCommGroup Ac_kc] (sp_c : H1_U_A →+ H1_kc_Ac) (n : ℕ) where
  H1_U_F : Type u
  [instAddUF : AddCommGroup H1_U_F]
  H1_kc_Fc : Type u
  [instAddkcFc : AddCommGroup H1_kc_Fc]
  H1_Ubar_F : Type u
  [instAddUbarF : AddCommGroup H1_Ubar_F]
  H1_k_FUbar : Type u
  [instAddkF : AddCommGroup H1_k_FUbar]
  H1_k'_FUbar : Type u
  [instAddk'F : AddCommGroup H1_k'_FUbar]
  H1_k'_Fc : Type u
  [instAddk'Fc : AddCommGroup H1_k'_Fc]
  H1_Gal_FUbar : Type u
  [instAddGalF : AddCommGroup H1_Gal_FUbar]
  sp_F : H1_U_F →+ H1_kc_Fc
  hs_infl_F : H1_k_FUbar →+ H1_U_F
  hs_res_F : H1_U_F →+ H1_Ubar_F
  hs_exact_F : ∀ x, hs_res_F x = 0 → ∃ y, hs_infl_F y = x
  [hUbarF_finite : Finite H1_Ubar_F]
  infl_Gal : H1_Gal_FUbar →+ H1_k_FUbar
  res_k' : H1_k_FUbar →+ H1_k'_FUbar
  infl_res_exact : ∀ y, res_k' y = 0 → ∃ z, infl_Gal z = y
  [hGalF_finite : Finite H1_Gal_FUbar]
  res_kc_k' : H1_kc_Fc →+ H1_k'_Fc
  eval_k' : H1_k'_FUbar →+ H1_k'_Fc
  eval_k'_inj : Function.Injective eval_k'
  eval_compat : ∀ y, res_kc_k' (sp_F (hs_infl_F y)) = eval_k' (res_k' y)
  kummer_U : H1_U_F →+ H1_U_A
  kummer_U_surj_ntors : ∀ x : H1_U_A, n • x = 0 → ∃ y : H1_U_F, kummer_U y = x
  kummer_c_pts : Ac_kc →+ H1_kc_Fc
  kummer_c : H1_kc_Fc →+ H1_kc_Ac
  kummer_c_exact : ∀ z : H1_kc_Fc, kummer_c z = 0 → ∃ P : Ac_kc, kummer_c_pts P = z
  kummer_c_pts_kill_n : ∀ P : Ac_kc, kummer_c_pts (n • P) = 0
  kummer_compat : ∀ y : H1_U_F, kummer_c (sp_F y) = sp_c (kummer_U y)
attribute [instance] FiniteLevelKummerData.instAddUF FiniteLevelKummerData.instAddkcFc FiniteLevelKummerData.instAddUbarF FiniteLevelKummerData.instAddkF FiniteLevelKummerData.instAddk'F FiniteLevelKummerData.instAddk'Fc FiniteLevelKummerData.instAddGalF FiniteLevelKummerData.hUbarF_finite FiniteLevelKummerData.hGalF_finite
structure AbelianPointSpecData where
  geom : AbelianGeomBrauerData.{u}
  H1_U_A : Type u
  [instAddUA : AddCommGroup H1_U_A]
  H1_kc_Ac : Type u
  [instAddkcAc : AddCommGroup H1_kc_Ac]
  sp_c : H1_U_A →+ H1_kc_Ac
  H1_k_M : Type u
  [instAddkM : AddCommGroup H1_k_M]
  hs_infl : H1_k_M →+ H1_U_A
  hs_res : H1_U_A →+ geom.H1_Ubar_A_Gk
  hs_exact : ∀ x, hs_res x = 0 → ∃ y, hs_infl y = x
  H1_k_B : Type u
  [instAddkB : AddCommGroup H1_k_B]
  H1_kc_B : Type u
  [instAddkcB : AddCommGroup H1_kc_B]
  H1_k_L : Type u
  [instAddkL : AddCommGroup H1_k_L]
  H1_k'_L : Type u
  [instAddk'L : AddCommGroup H1_k'_L]
  L : Type u
  [instAddL : AddCommGroup L]
  [hL_fg : AddGroup.FG L]
  tau_star : H1_k_B →+ H1_k_M
  to_L : H1_k_M →+ H1_k_L
  trace_exact : ∀ y, to_L y = 0 → ∃ b, tau_star b = y
  d_L : ℕ
  hd_L : 0 < d_L
  res_L : H1_k_L →+ H1_k'_L
  cores_L : H1_k'_L →+ H1_k_L
  cores_res_L : ∀ z, cores_L (res_L z) = d_L • z
  Gal_k'_idx : Type u
  eval_L : H1_k'_L →+ (Gal_k'_idx → L)
  eval_L_inj : Function.Injective eval_L
  eval_L_tors : ∀ (z : H1_k'_L) (g : Gal_k'_idx), ∃ k : ℕ, 0 < k ∧ k • eval_L z g = 0
  r : ℕ
  hr : 0 < r
  deg_c : ℕ
  hdeg_c : 0 < deg_c
  res_B : H1_k_B →+ H1_kc_B
  cores_B : H1_kc_B →+ H1_k_B
  cores_res_B : ∀ b, cores_B (res_B b) = deg_c • b
  tau_c_star : H1_kc_B →+ H1_kc_Ac
  h_c_star : H1_kc_Ac →+ H1_kc_B
  poincare_comp : ∀ b, h_c_star (tau_c_star b) = r • b
  sp_tau_compat : ∀ b, sp_c (hs_infl (tau_star b)) = tau_c_star (res_B b)
  Ac_kc : Type u
  [instAddAc : AddCommGroup Ac_kc]
  [hAc_fg : AddGroup.FG Ac_kc]
  kummerLevel : ∀ n : ℕ, 0 < n → FiniteLevelKummerData.{u} H1_U_A H1_kc_Ac Ac_kc sp_c n
attribute [instance] AbelianPointSpecData.instAddUA AbelianPointSpecData.instAddkcAc AbelianPointSpecData.instAddkM AbelianPointSpecData.instAddkB AbelianPointSpecData.instAddkcB AbelianPointSpecData.instAddkL AbelianPointSpecData.instAddk'L AbelianPointSpecData.instAddL AbelianPointSpecData.hL_fg AbelianPointSpecData.instAddAc AbelianPointSpecData.hAc_fg
structure AbelianExtendData where
  H1_K_A : Type u
  [instAddKA : AddCommGroup H1_K_A]
  H1_U_A : Type u
  [instAddUA : AddCommGroup H1_U_A]
  toGeneric : H1_U_A →+ H1_K_A
  toGeneric_inj : Function.Injective toGeneric
  hKA_torsion : ∀ x : H1_K_A, ∃ n : ℕ, 0 < n ∧ n • x = 0
  Divisors : Type u
  H1_Kv_A : Divisors → Type u
  [instAddKvA : ∀ v, AddCommGroup (H1_Kv_A v)]
  H1_Rv_A : Divisors → Type u
  [instAddRvA : ∀ v, AddCommGroup (H1_Rv_A v)]
  loc : ∀ v : Divisors, H1_K_A →+ H1_Kv_A v
  intToLoc : ∀ v : Divisors, H1_Rv_A v →+ H1_Kv_A v
  intToLoc_inj : ∀ v : Divisors, Function.Injective (intToLoc v)
  H1_K_An : ℕ → Type u
  [instAddKAn : ∀ n, AddCommGroup (H1_K_An n)]
  H1_U_An : ℕ → Type u
  [instAddUAn : ∀ n, AddCommGroup (H1_U_An n)]
  H1_Kv_An : ℕ → Divisors → Type u
  [instAddKvAn : ∀ n v, AddCommGroup (H1_Kv_An n v)]
  H1_Rv_An : ℕ → Divisors → Type u
  [instAddRvAn : ∀ n v, AddCommGroup (H1_Rv_An n v)]
  kummer_K : ∀ n, 0 < n → H1_K_An n →+ H1_K_A
  kummer_K_surj : ∀ (n : ℕ) (hn : 0 < n) (x : H1_K_A), n • x = 0 → ∃ y : H1_K_An n, kummer_K n hn y = x
  kummer_U : ∀ n, 0 < n → H1_U_An n →+ H1_U_A
  toGeneric_n : ∀ n, 0 < n → H1_U_An n →+ H1_K_An n
  kummer_generic_compat : ∀ n hn y, toGeneric (kummer_U n hn y) = kummer_K n hn (toGeneric_n n hn y)
  loc_n : ∀ n v, H1_K_An n →+ H1_Kv_An n v
  intToLoc_n : ∀ n v, H1_Rv_An n v →+ H1_Kv_An n v
  kummer_Kv : ∀ n, 0 < n → ∀ v, H1_Kv_An n v →+ H1_Kv_A v
  kummer_Rv : ∀ n, 0 < n → ∀ v, H1_Rv_An n v →+ H1_Rv_A v
  kummer_Rv_surj : ∀ (n : ℕ) (hn : 0 < n) (v : Divisors) (z : H1_Rv_A v), n • z = 0 → ∃ w : H1_Rv_An n v, kummer_Rv n hn v w = z
  kummer_loc_compat : ∀ n hn v y, kummer_Kv n hn v (loc_n n v y) = loc v (kummer_K n hn y)
  kummer_int_compat : ∀ n hn v w, kummer_Kv n hn v (intToLoc_n n v w) = intToLoc v (kummer_Rv n hn v w)
  proper_kummer_diff : ∀ (n : ℕ) (hn : 0 < n) (v : Divisors) (d : H1_Kv_An n v), kummer_Kv n hn v d = 0 → ∃ w : H1_Rv_An n v, intToLoc_n n v w = d
  purity_extend : ∀ (n : ℕ) (hn : 0 < n) (y : H1_K_An n), (∀ v : Divisors, ∃ w : H1_Rv_An n v, intToLoc_n n v w = loc_n n v y) → ∃ u : H1_U_An n, toGeneric_n n hn u = y
  toRv : ∀ v : Divisors, H1_U_A →+ H1_Rv_A v
  toRv_compat : ∀ (v : Divisors) (u : H1_U_A), intToLoc v (toRv v u) = loc v (toGeneric u)
  H1_kv_Av : Divisors → Type u
  [instAddkvAv : ∀ v, AddCommGroup (H1_kv_Av v)]
  resToKv : ∀ v : Divisors, H1_Rv_A v →+ H1_kv_Av v
  H1_smooth_locus : Divisors → Type u
  [instAddSm : ∀ v, AddCommGroup (H1_smooth_locus v)]
  restrictSmooth : ∀ v : Divisors, H1_U_A →+ H1_smooth_locus v
  smoothToGeneric : ∀ v : Divisors, H1_smooth_locus v →+ H1_kv_Av v
  smoothToGeneric_inj : ∀ v : Divisors, Function.Injective (smoothToGeneric v)
  restrictSmooth_compat : ∀ (v : Divisors) (u : H1_U_A), smoothToGeneric v (restrictSmooth v u) = resToKv v (toRv v u)
attribute [instance] AbelianExtendData.instAddKA AbelianExtendData.instAddUA AbelianExtendData.instAddKvA AbelianExtendData.instAddRvA AbelianExtendData.instAddKAn AbelianExtendData.instAddUAn AbelianExtendData.instAddKvAn AbelianExtendData.instAddRvAn AbelianExtendData.instAddkvAv AbelianExtendData.instAddSm
def AbelianExtendData.IsIntegral (D : AbelianExtendData.{u}) (x : D.H1_K_A) : Prop := ∀ v : D.Divisors, ∃ z : D.H1_Rv_A v, D.intToLoc v z = D.loc v x
abbrev SigmaNat (PSet : Set ℕ) :=
  { n : ℕ // 0 < n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ PSet }
def nsmulSubgroup (M : Type u) [AddCommGroup M] (n : ℕ) : AddSubgroup M := { carrier := { x : M | ∃ y : M, n • y = x }, zero_mem' := ⟨0, smul_zero n⟩, add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ => ⟨y₁ + y₂, (smul_add n y₁ y₂).trans (congrArg₂ (· + ·) h₁ h₂)⟩, neg_mem' := fun ⟨y, hy⟩ => ⟨-y, (smul_neg n y).trans (congrArg Neg.neg hy)⟩ }
def torsionSubgroup (H : Type u) [AddCommGroup H] (n : ℕ) : AddSubgroup H := { carrier := { x : H | n • x = 0 }, zero_mem' := smul_zero n, add_mem' := fun h₁ h₂ => (smul_add n _ _).trans ((congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)), neg_mem' := fun h => (smul_neg n _).trans ((congrArg Neg.neg h).trans neg_zero) }
def modTransition (M : Type u) [AddCommGroup M] {m n : ℕ} (hmn : m ∣ n) : (M ⧸ nsmulSubgroup M n) →+ (M ⧸ nsmulSubgroup M m) :=
  QuotientAddGroup.map (nsmulSubgroup M n) (nsmulSubgroup M m) (AddMonoidHom.id M)
    (fun _ ⟨y, hy⟩ => ⟨(n / m) • y, by rw [← mul_nsmul', Nat.mul_div_cancel' hmn]; exact hy⟩)
def torsionTransition (H : Type u) [AddCommGroup H] {m n : ℕ} (hmn : m ∣ n) : torsionSubgroup H n →+ torsionSubgroup H m := { toFun := fun x => ⟨(n / m) • x.1, by change m • ((n / m) • x.1) = 0; rw [← mul_nsmul', Nat.mul_div_cancel' hmn]; exact x.2⟩, map_zero' := Subtype.ext (smul_zero _), map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1) }
def SigmaCompletion (PSet : Set ℕ) (M : Type u) [AddCommGroup M] : AddSubgroup (∀ n : SigmaNat PSet, M ⧸ nsmulSubgroup M n.1) := { carrier := { f | ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1), modTransition M hmn (f n) = f m }, zero_mem' := fun _ _ hmn => map_zero (modTransition M hmn), add_mem' := fun hf hg m n hmn => (map_add (modTransition M hmn) _ _).trans (congrArg₂ (· + ·) (hf m n hmn) (hg m n hmn)), neg_mem' := fun hf m n hmn => (map_neg (modTransition M hmn) _).trans (congrArg Neg.neg (hf m n hmn)) }
def sigmaCompletionMap (PSet : Set ℕ) {M N : Type u} [AddCommGroup M] [AddCommGroup N] (φ : M →+ N) : SigmaCompletion PSet M →+ SigmaCompletion PSet N := { toFun := fun f => ⟨fun n => QuotientAddGroup.map (nsmulSubgroup M n.1) (nsmulSubgroup N n.1) φ (fun _ ⟨y, hy⟩ => ⟨φ y, (map_nsmul φ n.1 y).symm.trans (congrArg φ hy)⟩) (f.1 n), fun m n hmn => by have hcomp := f.2 m n hmn; have hcomm : ∀ q : M ⧸ nsmulSubgroup M n.1, modTransition N hmn (QuotientAddGroup.map (nsmulSubgroup M n.1) (nsmulSubgroup N n.1) φ (fun _ ⟨y, hy⟩ => ⟨φ y, (map_nsmul φ n.1 y).symm.trans (congrArg φ hy)⟩) q) = QuotientAddGroup.map (nsmulSubgroup M m.1) (nsmulSubgroup N m.1) φ (fun _ ⟨y, hy⟩ => ⟨φ y, (map_nsmul φ m.1 y).symm.trans (congrArg φ hy)⟩) (modTransition M hmn q) := fun q => QuotientAddGroup.induction_on q fun _ => rfl; rw [hcomm (f.1 n), hcomp]⟩, map_zero' := Subtype.ext (funext fun _ => map_zero _), map_add' := fun f g => Subtype.ext (funext fun n => map_add _ (f.1 n) (g.1 n)) }
def TateModuleOfTorsion (PSet : Set ℕ) (H : Type u) [AddCommGroup H] : AddSubgroup (∀ n : SigmaNat PSet, torsionSubgroup H n.1) := { carrier := { f | ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1), torsionTransition H hmn (f n) = f m }, zero_mem' := fun _ _ hmn => map_zero (torsionTransition H hmn), add_mem' := fun hf hg m n hmn => (map_add (torsionTransition H hmn) _ _).trans (congrArg₂ (· + ·) (hf m n hmn) (hg m n hmn)), neg_mem' := fun hf m n hmn => (map_neg (torsionTransition H hmn) _).trans (congrArg Neg.neg (hf m n hmn)) }
def tateModuleMap (PSet : Set ℕ) {H₁ H₂ : Type u} [AddCommGroup H₁] [AddCommGroup H₂] (φ : H₁ →+ H₂) : TateModuleOfTorsion PSet H₁ →+ TateModuleOfTorsion PSet H₂ := { toFun := fun f => ⟨fun n => ⟨φ (f.1 n).1, (map_nsmul φ n.1 _).symm.trans ((congrArg φ (f.1 n).2).trans (map_zero φ))⟩, fun m n hmn => Subtype.ext (by change (n.1 / m.1) • φ (f.1 n).1 = φ (f.1 m).1; rw [← map_nsmul]; exact congrArg φ (congrArg Subtype.val (f.2 m n hmn)))⟩, map_zero' := Subtype.ext (funext fun _ => Subtype.ext (map_zero φ)), map_add' := fun f g => Subtype.ext (funext fun n => Subtype.ext (map_add φ _ _)) }
structure CohomologyInverseSystem (PSet : Set ℕ) where
  G : ℕ → Type u
  [instAdd : ∀ n, AddCommGroup (G n)]
  trans : ∀ {m n : ℕ}, m ∣ n → G n →+ G m
  trans_self : ∀ (n : ℕ) (x : G n), trans (dvd_refl n) x = x
  trans_comp : ∀ {k m n : ℕ} (hkm : k ∣ m) (hmn : m ∣ n) (x : G n), trans hkm (trans hmn x) = trans (dvd_trans hkm hmn) x
attribute [instance] CohomologyInverseSystem.instAdd
def CohomologyInverseSystem.Lim {PSet : Set ℕ} (S : CohomologyInverseSystem.{u} PSet) : AddSubgroup (∀ n : SigmaNat PSet, S.G n.1) := { carrier := { f | ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1), S.trans hmn (f n) = f m }, zero_mem' := fun _ _ hmn => map_zero (S.trans hmn), add_mem' := fun hf hg m n hmn => (map_add (S.trans hmn) _ _).trans (congrArg₂ (· + ·) (hf m n hmn) (hg m n hmn)), neg_mem' := fun hf m n hmn => (map_neg (S.trans hmn) _).trans (congrArg Neg.neg (hf m n hmn)) }
structure TateSpecializationData (PSet : Set ℕ) where
  pointData : AbelianPointSpecData.{u}
  A_K : Type u
  [instAddAK : AddCommGroup A_K]
  [hAK_fg : AddGroup.FG A_K]
  sp_pts : A_K →+ pointData.Ac_kc
  sysU : CohomologyInverseSystem.{u} PSet
  sysc : CohomologyInverseSystem.{u} PSet
  sp_sys : ∀ n : ℕ, sysU.G n →+ sysc.G n
  sp_sys_compat : ∀ {m n : ℕ} (hmn : m ∣ n) (x : sysU.G n), sysc.trans hmn (sp_sys n x) = sp_sys m (sysU.trans hmn x)
  kumU_in : ∀ n : SigmaNat PSet, (A_K ⧸ nsmulSubgroup A_K n.1) →+ sysU.G n.1
  kumU_out : ∀ n : SigmaNat PSet, sysU.G n.1 →+ torsionSubgroup pointData.H1_U_A n.1
  kumU_in_inj : ∀ n : SigmaNat PSet, Function.Injective (kumU_in n)
  kumU_exact : ∀ (n : SigmaNat PSet) (x : sysU.G n.1), kumU_out n x = 0 ↔ ∃ a, kumU_in n a = x
  kumU_in_compat : ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1) (a : A_K ⧸ nsmulSubgroup A_K n.1), sysU.trans hmn (kumU_in n a) = kumU_in m (modTransition A_K hmn a)
  kumU_out_compat : ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1) (x : sysU.G n.1), torsionTransition pointData.H1_U_A hmn (kumU_out n x) = kumU_out m (sysU.trans hmn x)
  kumc_in : ∀ n : SigmaNat PSet, (pointData.Ac_kc ⧸ nsmulSubgroup pointData.Ac_kc n.1) →+ sysc.G n.1
  kumc_out : ∀ n : SigmaNat PSet, sysc.G n.1 →+ torsionSubgroup pointData.H1_kc_Ac n.1
  kumc_in_inj : ∀ n : SigmaNat PSet, Function.Injective (kumc_in n)
  kumc_exact : ∀ (n : SigmaNat PSet) (x : sysc.G n.1), kumc_out n x = 0 ↔ ∃ a, kumc_in n a = x
  kumc_in_compat : ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1) (a : pointData.Ac_kc ⧸ nsmulSubgroup pointData.Ac_kc n.1), sysc.trans hmn (kumc_in n a) = kumc_in m (modTransition pointData.Ac_kc hmn a)
  kumc_out_compat : ∀ (m n : SigmaNat PSet) (hmn : m.1 ∣ n.1) (x : sysc.G n.1), torsionTransition pointData.H1_kc_Ac hmn (kumc_out n x) = kumc_out m (sysc.trans hmn x)
  sp_kum_in_compat : ∀ (n : SigmaNat PSet) (a : A_K), sp_sys n.1 (kumU_in n (QuotientAddGroup.mk a)) = kumc_in n (QuotientAddGroup.mk (sp_pts a))
  sp_kum_out_compat : ∀ (n : SigmaNat PSet) (x : sysU.G n.1), (kumc_out n (sp_sys n.1 x)).1 = pointData.sp_c (kumU_out n x).1
attribute [instance] TateSpecializationData.instAddAK TateSpecializationData.hAK_fg
def TateSpecializationData.spLim {PSet : Set ℕ} (D : TateSpecializationData.{u} PSet) : D.sysU.Lim →+ D.sysc.Lim := { toFun f := ⟨fun n => D.sp_sys n.1 (f.1 n), fun m n hmn => (D.sp_sys_compat hmn (f.1 n)).trans (congrArg (D.sp_sys m.1) (f.2 m n hmn))⟩, map_zero' := Subtype.ext (funext fun n => map_zero (D.sp_sys n.1)), map_add' f g := Subtype.ext (funext fun n => map_add (D.sp_sys n.1) (f.1 n) (g.1 n)) }
structure TateHilbertDensityData where
  A_K : Type u
  [instAddAK : AddCommGroup A_K]
  [hAK_fg : AddGroup.FG A_K]
  ClosedPoint : Type u
  ZariskiOpen : Type u
  memOpen : ClosedPoint → ZariskiOpen → Prop
  tateAt : ClosedPoint → ∀ (PSet : Set ℕ), TateSpecializationData.{u} PSet
  A_K_eq : ∀ (c : ClosedPoint) (PSet : Set ℕ), A_K ≃+ (tateAt c PSet).A_K
  Ac_kc : ClosedPoint → Type u
  [instAddAc : ∀ c, AddCommGroup (Ac_kc c)]
  Ac_kc_eq : ∀ (c : ClosedPoint) (PSet : Set ℕ), Ac_kc c ≃+ (tateAt c PSet).pointData.Ac_kc
  sp_pts : ∀ c : ClosedPoint, A_K →+ Ac_kc c
  sp_pts_compat : ∀ (c : ClosedPoint) (PSet : Set ℕ) (x : A_K), Ac_kc_eq c PSet (sp_pts c x) = (tateAt c PSet).sp_pts (A_K_eq c PSet x)
  h_tors_inj : ∀ (c : ClosedPoint) (x : A_K), (∃ m : ℕ, 0 < m ∧ m • x = 0) → sp_pts c x = 0 → x = 0
  hilbert_irred_point : ∀ (ℓ : ℕ), ℓ.Prime → ∀ (V : ZariskiOpen), ∃ c : ClosedPoint, memOpen c V ∧ (∃ ι : { y : Ac_kc c // ℓ • y = 0 } → { x : A_K // ℓ • x = 0 }, Function.Injective ι) ∧ ∃ (H1Q H1c : Type u) (_ : AddCommGroup H1Q) (_ : AddCommGroup H1c) (kumQ : (A_K ⧸ nsmulSubgroup A_K ℓ) →+ H1Q) (infl : H1Q →+ H1c) (kumc : (Ac_kc c ⧸ nsmulSubgroup (Ac_kc c) ℓ) →+ H1c), Function.Injective kumQ ∧ Function.Injective infl ∧ ∀ x : A_K, infl (kumQ (QuotientAddGroup.mk x)) = kumc (QuotientAddGroup.mk (sp_pts c x))
attribute [instance] TateHilbertDensityData.instAddAK TateHilbertDensityData.hAK_fg TateHilbertDensityData.instAddAc
structure DiscreteSelmerData where
  Sha_U_A : Type u
  [instAddSha : AddCommGroup Sha_U_A]
  extData : AbelianExtendData.{u}
  ptData : AbelianPointSpecData.{u}
  hUA : extData.H1_U_A ≃+ ptData.H1_U_A
  div0 : extData.Divisors
  pointOnDiv0 : ∀ u : extData.H1_U_A,
    extData.restrictSmooth div0 u = 0 → ptData.sp_c (hUA u) = 0
  shaEmbed : Sha_U_A →+ extData.H1_K_A
  shaEmbed_inj : Function.Injective shaEmbed
  shaEmbed_loc_zero : ∀ s : Sha_U_A, ∀ v : extData.Divisors, extData.loc v (shaEmbed s) = 0
  DiscreteSelmerGroup : Type u
  [instAddDS : AddCommGroup DiscreteSelmerGroup]
  kummerImage : AddSubgroup DiscreteSelmerGroup
  st_prop_3_7 : (∀ ℓ : ℕ, ℓ.Prime → Subsingleton (TateModuleOfTorsion {ℓ} Sha_U_A)) → kummerImage = ⊤
attribute [instance] DiscreteSelmerData.instAddSha DiscreteSelmerData.instAddDS
def Cocycle1 (F A : Type u) [Group F] [AddCommGroup A] [DistribMulAction F A] : AddSubgroup (F → A) := { carrier := { c : F → A | ∀ g h : F, c (g * h) = c g + g • c h }, zero_mem' := fun g _ => (zero_add (0 : A)).symm.trans (congrArg (0 + ·) (smul_zero g).symm), add_mem' := fun {c d} hc hd g h => by change c (g * h) + d (g * h) = (c g + d g) + g • (c h + d h); rw [hc g h, hd g h, smul_add, add_add_add_comm], neg_mem' := fun {c} hc g h => by change -(c (g * h)) = -c g + g • (-c h); rw [hc g h, smul_neg, neg_add] }
def Coboundary1 (F A : Type u) [Group F] [AddCommGroup A] [DistribMulAction F A] : AddSubgroup (Cocycle1 F A) := { carrier := { c : Cocycle1 F A | ∃ a : A, ∀ g : F, c.1 g = g • a - a }, zero_mem' := ⟨0, fun g => by change (0 : A) = g • (0 : A) - 0; rw [smul_zero, sub_zero]⟩, add_mem' := fun {c d} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, fun g => by change c.1 g + d.1 g = g • (a + b) - (a + b); rw [ha g, hb g, smul_add, sub_add_sub_comm]⟩, neg_mem' := fun {c} ⟨a, ha⟩ => ⟨-a, fun g => by change -(c.1 g) = g • (-a) - (-a); rw [ha g, smul_neg, neg_sub, sub_neg_eq_add, sub_eq_add_neg, add_comm]⟩ }
abbrev GroupH1 (F A : Type u) [Group F] [AddCommGroup A] [DistribMulAction F A] := Cocycle1 F A ⧸ Coboundary1 F A
def Invariants0 (F A : Type u) [Group F] [AddCommGroup A] [DistribMulAction F A] : AddSubgroup A := { carrier := { a : A | ∀ g : F, g • a = a }, zero_mem' := fun g => smul_zero g, add_mem' := fun ha hb g => (smul_add g _ _).trans (congrArg₂ (· + ·) (ha g) (hb g)), neg_mem' := fun ha g => (smul_neg g _).trans (congrArg Neg.neg (ha g)) }
def invariants0Map {F A B : Type u} [Group F] [AddCommGroup A] [AddCommGroup B] [DistribMulAction F A] [DistribMulAction F B] (φ : A →+ B) (hφ : ∀ (g : F) (a : A), φ (g • a) = g • φ a) : Invariants0 F A →+ Invariants0 F B := { toFun x := ⟨φ x.1, fun g => (hφ g x.1).symm.trans (congrArg φ (x.2 g))⟩, map_zero' := Subtype.ext (map_zero φ), map_add' x y := Subtype.ext (map_add φ x.1 y.1) }
def cocycle1Map {F A B : Type u} [Group F] [AddCommGroup A] [AddCommGroup B] [DistribMulAction F A] [DistribMulAction F B] (φ : A →+ B) (hφ : ∀ (g : F) (a : A), φ (g • a) = g • φ a) : Cocycle1 F A →+ Cocycle1 F B := { toFun c := ⟨fun g => φ (c.1 g), fun g h => by change φ (c.1 (g * h)) = φ (c.1 g) + g • φ (c.1 h); rw [c.2 g h, map_add, hφ]⟩, map_zero' := Subtype.ext (funext fun _ => map_zero φ), map_add' c d := Subtype.ext (funext fun g => map_add φ (c.1 g) (d.1 g)) }
def groupH1Map {F A B : Type u} [Group F] [AddCommGroup A] [AddCommGroup B] [DistribMulAction F A] [DistribMulAction F B] (φ : A →+ B) (hφ : ∀ (g : F) (a : A), φ (g • a) = g • φ a) : GroupH1 F A →+ GroupH1 F B :=
  QuotientAddGroup.map (Coboundary1 F A) (Coboundary1 F B) (cocycle1Map φ hφ)
    (fun c ⟨a, ha⟩ => ⟨φ a, fun g => by change φ (c.1 g) = g • φ a - φ a; rw [ha g, map_sub, hφ]⟩)
def groupH1ResMap {F A B : Type u} [Group F] (H : Subgroup F) [AddCommGroup A] [AddCommGroup B] [DistribMulAction F A] [DistribMulAction H B] (φ : A →+ B) (hφ : ∀ (h : H) (a : A), φ ((h : F) • a) = h • φ a) : GroupH1 F A →+ GroupH1 H B := QuotientAddGroup.map (Coboundary1 F A) (Coboundary1 H B) { toFun := fun c => ⟨fun h => φ (c.1 (h : F)), fun h₁ h₂ => by change φ (c.1 ((h₁ : F) * (h₂ : F))) = φ (c.1 (h₁ : F)) + h₁ • φ (c.1 (h₂ : F)); rw [c.2, map_add, hφ]⟩, map_zero' := Subtype.ext (funext fun _ => map_zero φ), map_add' := fun c d => Subtype.ext (funext fun h => map_add φ (c.1 (h : F)) (d.1 (h : F))) } (fun c ⟨a, ha⟩ => ⟨φ a, fun h => by change φ (c.1 (h : F)) = h • φ a - φ a; rw [ha (h : F), map_sub, hφ]⟩)
noncomputable def finsuppDiagSmul {F VPrimes M : Type u} [Group F] [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M] (g : F) (f : VPrimes →₀ M) : VPrimes →₀ M := (f.equivMapDomain (MulAction.toPerm g)).mapRange (fun m => g • m) (smul_zero g)
@[instance_reducible]
noncomputable def finsuppDiagAction (F VPrimes M : Type u) [Group F] [MulAction F VPrimes] [AddCommGroup M] [DistribMulAction F M] : DistribMulAction F (VPrimes →₀ M) := { smul := finsuppDiagSmul, one_smul f := by ext Q; change (1 : F) • f ((MulAction.toPerm (1 : F)).symm Q) = f Q; simp, mul_smul g₁ g₂ f := by ext Q; change (g₁ * g₂) • f ((MulAction.toPerm (g₁ * g₂)).symm Q) = g₁ • (g₂ • f ((MulAction.toPerm g₂).symm ((MulAction.toPerm g₁).symm Q))); rw [mul_smul]; apply congrArg (g₁ • ·); apply congrArg (g₂ • ·); apply congrArg f; change (g₁ * g₂)⁻¹ • Q = g₂⁻¹ • (g₁⁻¹ • Q); rw [mul_inv_rev, mul_smul], smul_zero g := by ext Q; change g • (0 : M) = 0; exact smul_zero g, smul_add g f₁ f₂ := by ext Q; change g • (f₁ ((MulAction.toPerm g).symm Q) + f₂ ((MulAction.toPerm g).symm Q)) = g • f₁ ((MulAction.toPerm g).symm Q) + g • f₂ ((MulAction.toPerm g).symm Q); exact smul_add g _ _ }
structure TorusDivisorModuleData where
  F : Type u
  [instGroupF : Group F]
  [instFintypeF : Fintype F]
  M : Type u
  [instAddM : AddCommGroup M]
  [instActM : DistribMulAction F M]
  [hM_fg : AddGroup.FG M]
  VPrimes : Type u
  [instActVPrimes : MulAction F VPrimes]
  M_l : Type u
  [instAddMl : AddCommGroup M_l]
  [instActMl : DistribMulAction F M_l]
  M_E : Type u
  [instAddME : AddCommGroup M_E]
  [instActME : DistribMulAction F M_E]
  M_El : Type u
  [instAddMEl : AddCommGroup M_El]
  [instActMEl : DistribMulAction F M_El]
  [hMEl_fg : AddGroup.FG M_El]
  M_L : Type u
  [instAddML : AddCommGroup M_L]
  [instActML : DistribMulAction F M_L]
  M_P : Type u
  [instAddMP : AddCommGroup M_P]
  [instActMP : DistribMulAction F M_P]
  M_Pic : Type u
  [instAddMPic : AddCommGroup M_Pic]
  [instActMPic : DistribMulAction F M_Pic]
  [hMPic_fg : AddGroup.FG M_Pic]
  i_lE : M_l →+ M_E
  i_lE_eqv : ∀ (g : F) (a : M_l), i_lE (g • a) = g • i_lE a
  i_lE_inj : Function.Injective i_lE
  p_EEl : M_E →+ M_El
  p_EEl_eqv : ∀ (g : F) (a : M_E), p_EEl (g • a) = g • p_EEl a
  p_EEl_surj : Function.Surjective p_EEl
  exact_lEEl : ∀ x : M_E, p_EEl x = 0 ↔ ∃ y : M_l, i_lE y = x
  i_EL : M_E →+ M_L
  i_EL_eqv : ∀ (g : F) (a : M_E), i_EL (g • a) = g • i_EL a
  i_EL_inj : Function.Injective i_EL
  p_LP : M_L →+ M_P
  p_LP_eqv : ∀ (g : F) (a : M_L), p_LP (g • a) = g • p_LP a
  p_LP_surj : Function.Surjective p_LP
  exact_ELP : ∀ x : M_L, p_LP x = 0 ↔ ∃ y : M_E, i_EL y = x
  i_PDiv : M_P →+ (VPrimes →₀ M)
  i_PDiv_eqv : ∀ (g : F) (a : M_P), i_PDiv (g • a) = finsuppDiagSmul g (i_PDiv a)
  i_PDiv_inj : Function.Injective i_PDiv
  p_DivPic : (VPrimes →₀ M) →+ M_Pic
  p_DivPic_eqv : ∀ (g : F) (a : VPrimes →₀ M), p_DivPic (finsuppDiagSmul g a) = g • p_DivPic a
  p_DivPic_surj : Function.Surjective p_DivPic
  exact_PDivPic : ∀ x : VPrimes →₀ M, p_DivPic x = 0 ↔ ∃ y : M_P, i_PDiv y = x
  Div_H : Subgroup F → Type u
  [instAddDivH : ∀ H, AddCommGroup (Div_H H)]
  Pic_H : Subgroup F → Type u
  [instAddPicH : ∀ H, AddCommGroup (Pic_H H)]
  [hPicH_fg : ∀ H, AddGroup.FG (Pic_H H)]
  divH_to_Pic : ∀ H, Div_H H →+ Pic_H H
  pullback_H : ∀ H, Div_H H →+ (VPrimes →₀ ℤ)
  pullback_H_inv : ∀ (H : Subgroup F) (d : Div_H H) (h : H), (pullback_H H d).equivMapDomain (MulAction.toPerm (h : F)) = pullback_H H d
  pullback_single : ∀ Q : VPrimes, ∃ d : Div_H (MulAction.stabilizer F Q), pullback_H (MulAction.stabilizer F Q) d = Finsupp.single Q 1
  principalLift_H : ∀ (H : Subgroup F) (d : Div_H H), divH_to_Pic H d = 0 → ∀ m : Invariants0 H M, ∃ x : Invariants0 H M_L, i_PDiv (p_LP x.1) = (pullback_H H d).mapRange (fun k : ℤ => k • m.1) (zero_zsmul m.1)
  Divisors : Type u
  primeAbove : Divisors → VPrimes
  orbit_unique : ∀ Q : VPrimes, ∃! v : Divisors, ∃ g : F, g • primeAbove v = Q
  M_Rw : Divisors → Type u
  [instAddMRw : ∀ v, AddCommGroup (M_Rw v)]
  [instActMRw : ∀ v, DistribMulAction (MulAction.stabilizer F (primeAbove v)) (M_Rw v)]
  M_Lw : Divisors → Type u
  [instAddMLw : ∀ v, AddCommGroup (M_Lw v)]
  [instActMLw : ∀ v, DistribMulAction (MulAction.stabilizer F (primeAbove v)) (M_Lw v)]
  i_RwLw : ∀ v, M_Rw v →+ M_Lw v
  i_RwLw_eqv : ∀ v (h : MulAction.stabilizer F (primeAbove v)) a, i_RwLw v (h • a) = h • i_RwLw v a
  i_RwLw_inj : ∀ v, Function.Injective (i_RwLw v)
  val_Lw : ∀ v, M_Lw v →+ M
  val_Lw_eqv : ∀ v (h : MulAction.stabilizer F (primeAbove v)) a, val_Lw v (h • a) = (h : F) • val_Lw v a
  split_Lw : ∀ v, M →+ M_Lw v
  split_Lw_eqv : ∀ v (h : MulAction.stabilizer F (primeAbove v)) m, split_Lw v ((h : F) • m) = h • split_Lw v m
  val_split_Lw : ∀ v m, val_Lw v (split_Lw v m) = m
  exact_RwLwM : ∀ v x, val_Lw v x = 0 ↔ ∃ u, i_RwLw v u = x
  loc_ML : ∀ v, M_L →+ M_Lw v
  loc_ML_eqv : ∀ v (h : MulAction.stabilizer F (primeAbove v)) a, loc_ML v ((h : F) • a) = h • loc_ML v a
  val_loc_compat : ∀ v a, val_Lw v (loc_ML v a) = (i_PDiv (p_LP a)) (primeAbove v)
attribute [instance] TorusDivisorModuleData.instGroupF TorusDivisorModuleData.instFintypeF TorusDivisorModuleData.instAddM TorusDivisorModuleData.instActM TorusDivisorModuleData.hM_fg TorusDivisorModuleData.instActVPrimes TorusDivisorModuleData.instAddMl TorusDivisorModuleData.instActMl TorusDivisorModuleData.instAddME TorusDivisorModuleData.instActME TorusDivisorModuleData.instAddMEl TorusDivisorModuleData.instActMEl TorusDivisorModuleData.hMEl_fg TorusDivisorModuleData.instAddML TorusDivisorModuleData.instActML TorusDivisorModuleData.instAddMP TorusDivisorModuleData.instActMP TorusDivisorModuleData.instAddMPic TorusDivisorModuleData.instActMPic TorusDivisorModuleData.hMPic_fg TorusDivisorModuleData.instAddDivH TorusDivisorModuleData.instAddPicH TorusDivisorModuleData.hPicH_fg TorusDivisorModuleData.instAddMRw TorusDivisorModuleData.instActMRw TorusDivisorModuleData.instAddMLw TorusDivisorModuleData.instActMLw
abbrev TorusDivisorModuleData.H1_Kv_T (D : TorusDivisorModuleData.{u}) (v : D.Divisors) := GroupH1 (MulAction.stabilizer D.F (D.primeAbove v)) (D.M_Lw v)
abbrev TorusDivisorModuleData.H1_Rv_T (D : TorusDivisorModuleData.{u}) (v : D.Divisors) := GroupH1 (MulAction.stabilizer D.F (D.primeAbove v)) (D.M_Rw v)
def TorusDivisorModuleData.loc_T (D : TorusDivisorModuleData.{u}) (v : D.Divisors) : GroupH1 D.F D.M_L →+ D.H1_Kv_T v := groupH1ResMap (MulAction.stabilizer D.F (D.primeAbove v)) (D.loc_ML v) (D.loc_ML_eqv v)
def TorusDivisorModuleData.intToLoc_T (D : TorusDivisorModuleData.{u}) (v : D.Divisors) : D.H1_Rv_T v →+ D.H1_Kv_T v := groupH1Map (D.i_RwLw v) (D.i_RwLw_eqv v)
def TorusDivisorModuleData.integralSubgroup (D : TorusDivisorModuleData.{u}) : AddSubgroup (GroupH1 D.F D.M_L) := { carrier := { t | ∀ v : D.Divisors, ∃ z : D.H1_Rv_T v, D.intToLoc_T v z = D.loc_T v t }, zero_mem' := fun _v => ⟨0, (map_zero _).trans (map_zero _).symm⟩, add_mem' := fun ht₁ ht₂ v => let ⟨z₁, h₁⟩ := ht₁ v; let ⟨z₂, h₂⟩ := ht₂ v; ⟨z₁ + z₂, (map_add _ z₁ z₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)⟩, neg_mem' := fun ht v => let ⟨z, hz⟩ := ht v; ⟨-z, (map_neg _ z).trans ((congrArg Neg.neg hz).trans (map_neg _ _).symm)⟩ }
def TorusDivisorModuleData.constantsToGeneric (D : TorusDivisorModuleData.{u}) : GroupH1 D.F D.M_l →+ GroupH1 D.F D.M_L :=
  groupH1Map (D.i_EL.comp D.i_lE) fun g a => by change D.i_EL (D.i_lE (g • a)) = g • D.i_EL (D.i_lE a); rw [D.i_lE_eqv, D.i_EL_eqv]
structure SemiabelianHyperplaneData where
  dimU : ℕ
  hdimU : 2 ≤ dimU
  torusU : TorusDivisorModuleData.{u}
  torusD : TorusDivisorModuleData.{u}
  abelianExt : AbelianExtendData.{u}
  abelianPt : AbelianPointSpecData.{u}
  hUA_eq : abelianExt.H1_U_A ≃+ abelianPt.H1_U_A
  divEquiv : abelianExt.Divisors ≃ torusU.Divisors
  divD : abelianExt.Divisors
  pointOnD_vanish : ∀ u : abelianExt.H1_U_A, abelianExt.restrictSmooth divD u = 0 → abelianPt.sp_c (hUA_eq u) = 0
  hstab_D : MulAction.stabilizer torusU.F (torusU.primeAbove (divEquiv divD)) = ⊤
  hF_eq : torusD.F ≃* MulAction.stabilizer torusU.F (torusU.primeAbove (divEquiv divD))
  hMl_eq : torusU.M_l ≃+ torusD.M_l
  hMl_eq_eqv : ∀ (g : torusD.F) (a : torusU.M_l), hMl_eq (((hF_eq g : torusU.F)) • a) = g • hMl_eq a
  constToRwD : torusU.M_l →+ torusU.M_Rw (divEquiv divD)
  constToRwD_eqv : ∀ (h : MulAction.stabilizer torusU.F (torusU.primeAbove (divEquiv divD))) (a : torusU.M_l), constToRwD ((h : torusU.F) • a) = h • constToRwD a
  constToRwD_compat : ∀ a : torusU.M_l, torusU.i_RwLw (divEquiv divD) (constToRwD a) = torusU.loc_ML (divEquiv divD) (torusU.i_EL (torusU.i_lE a))
  redRwD : torusU.M_Rw (divEquiv divD) →+ torusD.M_L
  redRwD_eqv : ∀ (g : torusD.F) (u : torusU.M_Rw (divEquiv divD)), redRwD (hF_eq g • u) = g • redRwD u
  redRwD_const : ∀ a : torusU.M_l, redRwD (constToRwD a) = torusD.i_EL (torusD.i_lE (hMl_eq a))
  H1_K_S : Type u
  [instAddKS : AddCommGroup H1_K_S]
  H1_Kv_S : abelianExt.Divisors → Type u
  [instAddKvS : ∀ v, AddCommGroup (H1_Kv_S v)]
  H1_Rv_S : abelianExt.Divisors → Type u
  [instAddRvS : ∀ v, AddCommGroup (H1_Rv_S v)]
  loc_S : ∀ v, H1_K_S →+ H1_Kv_S v
  intToLoc_S : ∀ v, H1_Rv_S v →+ H1_Kv_S v
  T_to_S : GroupH1 torusU.F torusU.M_L →+ H1_K_S
  S_to_A : H1_K_S →+ abelianExt.H1_K_A
  exact_TSA : ∀ s, S_to_A s = 0 → ∃ t, T_to_S t = s
  T_to_S_Kv : ∀ v, torusU.H1_Kv_T (divEquiv v) →+ H1_Kv_S v
  T_to_S_Rv : ∀ v, torusU.H1_Rv_T (divEquiv v) →+ H1_Rv_S v
  S_to_A_Kv : ∀ v, H1_Kv_S v →+ abelianExt.H1_Kv_A v
  S_to_A_Rv : ∀ v, H1_Rv_S v →+ abelianExt.H1_Rv_A v
  T_to_S_loc_compat : ∀ v t, T_to_S_Kv v (torusU.loc_T (divEquiv v) t) = loc_S v (T_to_S t)
  T_to_S_int_compat : ∀ v z, T_to_S_Kv v (torusU.intToLoc_T (divEquiv v) z) = intToLoc_S v (T_to_S_Rv v z)
  S_to_A_loc_compat : ∀ v s, S_to_A_Kv v (loc_S v s) = abelianExt.loc v (S_to_A s)
  S_to_A_int_compat : ∀ v z, S_to_A_Kv v (intToLoc_S v z) = abelianExt.intToLoc v (S_to_A_Rv v z)
  exact_TSA_Rv : ∀ v (z : H1_Rv_S v), S_to_A_Rv v z = 0 → ∃ w : torusU.H1_Rv_T (divEquiv v), T_to_S_Rv v w = z
  proper_connect_int : ∀ v (d : torusU.H1_Kv_T (divEquiv v)), T_to_S_Kv v d = 0 → ∃ w : torusU.H1_Rv_T (divEquiv v), torusU.intToLoc_T (divEquiv v) w = d ∧ T_to_S_Rv v w = 0
  A_RD : Type u
  [instAddARD : AddCommGroup A_RD]
  A_D_kD : Type u
  [instAddADkD : AddCommGroup A_D_kD]
  [hADkD_fg : AddGroup.FG A_D_kD]
  red_AD : A_RD →+ A_D_kD
  red_AD_ker_div : ∀ x : A_RD, red_AD x = 0 → ∃ y : A_RD, Fintype.card torusU.F • y = x
  connect_AD : A_RD →+ torusU.H1_Kv_T (divEquiv divD)
  locD_T_in_connect : ∀ d : torusU.H1_Kv_T (divEquiv divD), T_to_S_Kv divD d = 0 → ∃ x : A_RD, connect_AD x = d
attribute [instance] SemiabelianHyperplaneData.instAddKS SemiabelianHyperplaneData.instAddKvS SemiabelianHyperplaneData.instAddRvS SemiabelianHyperplaneData.instAddARD SemiabelianHyperplaneData.instAddADkD SemiabelianHyperplaneData.hADkD_fg
def SemiabelianHyperplaneData.integralS (D : SemiabelianHyperplaneData.{u}) : AddSubgroup D.H1_K_S := { carrier := { s | ∀ v, ∃ z : D.H1_Rv_S v, D.intToLoc_S v z = D.loc_S v s }, zero_mem' := fun _ => ⟨0, (map_zero _).trans (map_zero _).symm⟩, add_mem' := fun hs₁ hs₂ v => let ⟨z₁, h₁⟩ := hs₁ v; let ⟨z₂, h₂⟩ := hs₂ v; ⟨z₁ + z₂, (map_add _ z₁ z₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add _ _ _).symm)⟩, neg_mem' := fun hs v => let ⟨z, hz⟩ := hs v; ⟨-z, (map_neg _ z).trans ((congrArg Neg.neg hz).trans (map_neg _ _).symm)⟩ }
structure SemiabelianGeneralHyperplaneData where
  dimU : ℕ
  hdimU : 2 ≤ dimU
  N : ℕ
  hN : 2 ≤ N
  H1_K_S : Type u
  [instAddKS : AddCommGroup H1_K_S]
  integralS : AddSubgroup H1_K_S
  Hyperplane : Type u
  generalHyperplanes : Set Hyperplane
  bertini_incidence_nonempty : (dimU + N - 1 < 2 * dimU + N - 2 ∧ ∀ (G C : Type u) [Group G] [MulAction G C] (c₁ c₂ : C), c₁ ≠ c₂ → Disjoint { p : C × C | p.1 = p.2 } { p : C × C | p.1 ≠ p.2 } ∧ ({ p : C × C | p.1 = p.2 }.Nonempty) ∧ ({ p : C × C | p.1 ≠ p.2 }.Nonempty) ∧ (∀ (g : G) (p : C × C), p.1 = p.2 → g • p.1 = g • p.2) ∧ (∀ (g : G) (p : C × C), p.1 ≠ p.2 → g • p.1 ≠ g • p.2)) → generalHyperplanes.Nonempty
  atHyperplane : ∀ H ∈ generalHyperplanes, SemiabelianHyperplaneData.{u}
  ambientEquiv : ∀ (H : Hyperplane) (hH : H ∈ generalHyperplanes), H1_K_S ≃+ (atHyperplane H hH).H1_K_S
  ambientIntegral : ∀ (H : Hyperplane) (hH : H ∈ generalHyperplanes) (s : H1_K_S), s ∈ integralS → ambientEquiv H hH s ∈ (atHyperplane H hH).integralS
attribute [instance] SemiabelianGeneralHyperplaneData.instAddKS
section SurfaceSpreadWiring
open CategoryTheory AlgebraicGeometry
structure SurfaceSpreadData where
  k₀ : Type u
  [instFieldK0 : Field k₀]
  surf : SurfaceSpreading.SmoothQuasiProjectiveSurfaceOverCurve.{u} k₀
  ext : SurfaceSpreading.SemiabelianSchemeExtension.{u} surf.𝒰
  𝒞 : AlgebraicGeometry.Scheme.{u}
  cMap : 𝒞 ⟶ surf.𝒰
  [instFiniteC : AlgebraicGeometry.IsFinite cMap]
  [instEtaleC : AlgebraicGeometry.Etale cMap]
  zCover : SurfaceSpreading.groupSchemeEtaleH1Over cMap ext.S
attribute [instance] SurfaceSpreadData.instFieldK0 SurfaceSpreadData.instFiniteC SurfaceSpreadData.instEtaleC
structure VerticalDVRSharedUnifData (surfaceTorus : SemiabelianHyperplaneData.{u}) (s : surfaceTorus.torusU.Divisors) (c : Cocycle1 surfaceTorus.torusU.F surfaceTorus.torusU.M_L) where
  M_Rhat : Type u
  [instAddMRhat : AddCommGroup M_Rhat]
  [instActMRhat : DistribMulAction (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) M_Rhat]
  M_Jhat : Type u
  [instAddMJhat : AddCommGroup M_Jhat]
  [instActMJhat : DistribMulAction (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) M_Jhat]
  i_RJ : M_Rhat →+ M_Jhat
  i_RJ_eqv : ∀ (h : MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) a, i_RJ (h • a) = h • i_RJ a
  i_RJ_inj : Function.Injective i_RJ
  val_J : M_Jhat →+ surfaceTorus.torusU.M
  val_J_eqv : ∀ (h : MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) a, val_J (h • a) = (h : surfaceTorus.torusU.F) • val_J a
  exact_RJM : ∀ x, val_J x = 0 ↔ ∃ u, i_RJ u = x
  eval_c : Cocycle1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) M_Jhat
  RegularUnitsNearY : Type u
  [instAddRegUnits : AddCommGroup RegularUnitsNearY]
  regToRw : RegularUnitsNearY →+ surfaceTorus.torusU.M_Rw s
  regToRhat : RegularUnitsNearY →+ M_Rhat
  unifSplit_Lw : surfaceTorus.torusU.M →+ surfaceTorus.torusU.M_Lw s
  val_unifSplit_Lw : ∀ m, surfaceTorus.torusU.val_Lw s (unifSplit_Lw m) = m
  unifSplit_J : surfaceTorus.torusU.M →+ M_Jhat
  val_unifSplit_J : ∀ m, val_J (unifSplit_J m) = m
  cocycle_shared_unif : ∀ h : MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s), ∃ (u : RegularUnitsNearY) (n : surfaceTorus.torusU.M), surfaceTorus.torusU.loc_ML s (c.1 (h : surfaceTorus.torusU.F)) = surfaceTorus.torusU.i_RwLw s (regToRw u) + unifSplit_Lw n ∧ eval_c.1 h = i_RJ (regToRhat u) + unifSplit_J n
attribute [instance] VerticalDVRSharedUnifData.instAddMRhat VerticalDVRSharedUnifData.instActMRhat VerticalDVRSharedUnifData.instAddMJhat VerticalDVRSharedUnifData.instActMJhat VerticalDVRSharedUnifData.instAddRegUnits
structure VerticalDVRSchemeData {Divisors : Type u} (C_Kv : Divisors → Type u) (surfaceTorus : SemiabelianHyperplaneData.{u}) (horizDivA : Divisors → surfaceTorus.abelianExt.Divisors) (eval_z_Rv : ∀ v : Divisors, C_Kv v → surfaceTorus.H1_Rv_S (horizDivA v)) (s : surfaceTorus.torusU.Divisors) (c : Cocycle1 surfaceTorus.torusU.F surfaceTorus.torusU.M_L) {k₀ : Type u} [Field k₀] {surf : SurfaceSpreading.SmoothQuasiProjectiveSurfaceOverCurve.{u} k₀} {𝒞 : AlgebraicGeometry.Scheme.{u}} (cMap : 𝒞 ⟶ surf.𝒰) [AlgebraicGeometry.IsFinite cMap] {sPt : surf.base.B} {y : surf.𝒰} {hy : surf.toB y = sPt} (dvr : SurfaceSpreading.RelativeEtaleCoordinateDVR surf sPt y hy) (vHit : Divisors) (U : VerticalDVRSharedUnifData surfaceTorus s c) (H1_R_S H1_J_S H1_R_A H1_J_A H1_C_S : Type u) [AddCommGroup H1_R_S] [AddCommGroup H1_J_S] [AddCommGroup H1_R_A] [AddCommGroup H1_J_A] [AddCommGroup H1_C_S] (zCover : H1_C_S) where
  intToLoc_RS : H1_R_S →+ H1_J_S
  intToLoc_RA : H1_R_A →+ H1_J_A
  intToLoc_RA_inj : Function.Injective intToLoc_RA
  T_to_S_J : GroupH1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) U.M_Jhat →+ H1_J_S
  T_to_S_R : GroupH1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) U.M_Rhat →+ H1_R_S
  S_to_A_J : H1_J_S →+ H1_J_A
  S_to_A_R : H1_R_S →+ H1_R_A
  T_to_S_RJ_compat : ∀ z, T_to_S_J (groupH1Map U.i_RJ U.i_RJ_eqv z) = intToLoc_RS (T_to_S_R z)
  S_to_A_RJ_compat : ∀ z, S_to_A_J (intToLoc_RS z) = intToLoc_RA (S_to_A_R z)
  S_to_A_T_zero_J : ∀ x, S_to_A_J (T_to_S_J x) = 0
  exact_TSA_R : ∀ z : H1_R_S, S_to_A_R z = 0 → ∃ w : GroupH1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) U.M_Rhat, T_to_S_R w = z
  proper_connect_R : ∀ d : GroupH1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) U.M_Jhat, T_to_S_J d = 0 → ∃ w : GroupH1 (MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)) U.M_Rhat, groupH1Map U.i_RJ U.i_RJ_eqv w = d
  redToJ_S : surfaceTorus.H1_Rv_S (horizDivA vHit) →+ H1_J_S
  redToJ_T_compat : ∀ b_Rv : surfaceTorus.torusU.H1_Rv_T (surfaceTorus.divEquiv (horizDivA vHit)), surfaceTorus.torusU.intToLoc_T (surfaceTorus.divEquiv (horizDivA vHit)) b_Rv = surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv (horizDivA vHit)) (QuotientAddGroup.mk c) → redToJ_S (surfaceTorus.T_to_S_Rv (horizDivA vHit) b_Rv) = T_to_S_J (QuotientAddGroup.mk U.eval_c)
  ptJOf : C_Kv vHit → (AlgebraicGeometry.Spec ↧(FractionRing dvr.R) ⟶ 𝒞)
  ptJOf_comm : ∀ cv : C_Kv vHit, ptJOf cv ≫ cMap = dvr.specFracToU
  pullbackR : ∀ (ptR : AlgebraicGeometry.Spec ↧dvr.R ⟶ 𝒞), ptR ≫ cMap = dvr.specToU → H1_C_S →+ H1_R_S
  pullbackJ : ∀ (ptJ : AlgebraicGeometry.Spec ↧(FractionRing dvr.R) ⟶ 𝒞), ptJ ≫ cMap = dvr.specFracToU → H1_C_S →+ H1_J_S
  pullback_compat : ∀ (ptR : AlgebraicGeometry.Spec ↧dvr.R ⟶ 𝒞) (hR : ptR ≫ cMap = dvr.specToU) (z : H1_C_S), intToLoc_RS (pullbackR ptR hR z) = pullbackJ (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap dvr.R (FractionRing dvr.R))) ≫ ptR) (by rw [CategoryTheory.Category.assoc, hR]; rfl) z
  redToJ_eval_compat : ∀ cv : C_Kv vHit, redToJ_S (eval_z_Rv vHit cv) = pullbackJ (ptJOf cv) (ptJOf_comm cv) zCover
structure FiniteChoicesData where
  dimU : ℕ
  trdeg_k : ℕ
  hdimU_pos : 0 < dimU
  htrdeg_ge_two : 2 ≤ trdeg_k + dimU
  H1_K_S : Type u
  [instAddKS : AddCommGroup H1_K_S]
  Divisors : Type u
  H1_Kv_S : Divisors → Type u
  [instAddKvS : ∀ v, AddCommGroup (H1_Kv_S v)]
  loc : ∀ v, H1_K_S →+ H1_Kv_S v
  C_Kv : Divisors → Type u
  [instFiniteCKv : ∀ v, Finite (C_Kv v)]
  eval_z : ∀ v, C_Kv v → H1_Kv_S v
  higherDim : 2 ≤ dimU → Σ' (HD : SemiabelianHyperplaneData.{u}) (e : H1_K_S ≃+ HD.H1_K_S) (vD : Divisors) (projD : H1_Kv_S vD →+ HD.H1_Kv_S HD.divD), (∀ a, (∀ v, ∃ c : C_Kv v, loc v a = eval_z v c) → e a ∈ HD.integralS) ∧ (∀ a, HD.loc_S HD.divD (e a) = projD (loc vD a))
  curveCase : dimU = 1 → Σ' (abelianExt : AbelianExtendData.{u}) (abelianPt : AbelianPointSpecData.{u}) (hUA : abelianExt.H1_U_A ≃+ abelianPt.H1_U_A) (v0 : Divisors) (S_to_A : H1_K_S →+ abelianExt.H1_K_A) (spA_vals : C_Kv v0 → abelianPt.H1_kc_Ac) (surfaceTorus : SemiabelianHyperplaneData.{u}) (spread : SurfaceSpreadData.{u}) (eS : H1_K_S ≃+ surfaceTorus.H1_K_S) (vH : Divisors) (T_to_S_vH : surfaceTorus.torusU.H1_Kv_T (surfaceTorus.divEquiv surfaceTorus.divD) →+ H1_Kv_S vH) (horizDivA : Divisors → surfaceTorus.abelianExt.Divisors) (loc_horiz_compat : ∀ v : Divisors, H1_Kv_S v →+ surfaceTorus.H1_Kv_S (horizDivA v)) (eval_z_Rv : ∀ v : Divisors, C_Kv v → surfaceTorus.H1_Rv_S (horizDivA v)) (VertPrimes : Type u) (_ : Nonempty VertPrimes) (vertDiv : VertPrimes → surfaceTorus.torusU.Divisors), (∀ a, (∀ v, ∃ c : C_Kv v, loc v a = eval_z v c) → abelianExt.IsIntegral (S_to_A a) ∧ ∀ u : abelianExt.H1_U_A, abelianExt.toGeneric u = S_to_A a → ∃ c : C_Kv v0, abelianPt.sp_c (hUA u) = spA_vals c) ∧ (∀ s : H1_K_S, S_to_A s = 0 → surfaceTorus.S_to_A (eS s) = 0) ∧ (∀ t, T_to_S_vH (surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD) t) = loc vH (eS.symm (surfaceTorus.T_to_S t))) ∧ (∀ d, T_to_S_vH d = 0 → ∃ x : surfaceTorus.A_RD, surfaceTorus.connect_AD x = d) ∧ (∀ w : surfaceTorus.torusU.Divisors, (∃ v : Divisors, surfaceTorus.divEquiv (horizDivA v) = w) ∨ (∃ s : VertPrimes, vertDiv s = w)) ∧ (∀ v a, loc_horiz_compat v (loc v a) = surfaceTorus.loc_S (horizDivA v) (eS a)) ∧ (∀ v (cv : C_Kv v), surfaceTorus.intToLoc_S (horizDivA v) (eval_z_Rv v cv) = loc_horiz_compat v (eval_z v cv)) ∧ (∀ a₁ a₂ (c : Cocycle1 surfaceTorus.torusU.F surfaceTorus.torusU.M_L), (∀ v, ∃ c₁ : C_Kv v, loc v a₁ = eval_z v c₁) → (∀ v, ∃ c₂ : C_Kv v, loc v a₂ = eval_z v c₂) → S_to_A a₁ = S_to_A a₂ → surfaceTorus.T_to_S (QuotientAddGroup.mk c) = eS (a₁ - a₂) → ∀ s : VertPrimes, Nonempty (Σ' (sPt : spread.surf.base.B) (y : spread.surf.𝒰) (hy : spread.surf.toB y = sPt) (dvr : SurfaceSpreading.RelativeEtaleCoordinateDVR spread.surf sPt y hy) (vHit : Divisors) (U : VerticalDVRSharedUnifData surfaceTorus (vertDiv s) c), VerticalDVRSchemeData C_Kv surfaceTorus horizDivA eval_z_Rv (vertDiv s) c spread.cMap dvr vHit U (SurfaceSpreading.groupSchemeEtaleH1Over dvr.specToU spread.ext.S) (SurfaceSpreading.groupSchemeEtaleH1Over dvr.specFracToU spread.ext.S) (SurfaceSpreading.groupSchemeEtaleH1Over dvr.specToU spread.ext.A) (SurfaceSpreading.groupSchemeEtaleH1Over dvr.specFracToU spread.ext.A) (SurfaceSpreading.groupSchemeEtaleH1Over spread.cMap spread.ext.S) spread.zCover))
end SurfaceSpreadWiring
attribute [instance] FiniteChoicesData.instAddKS FiniteChoicesData.instAddKvS FiniteChoicesData.instFiniteCKv
structure FiniteComponentShaInput (H1_K_C : Type u) (base_C : H1_K_C)
    {Divisors : Type u} (H1_Kv_C : Divisors → Type u) (base_Kv_C : ∀ v, H1_Kv_C v) (loc_C : ∀ v, H1_K_C → H1_Kv_C v) where
  splitGroup : H1_K_C → Type u
  [instGroup : ∀ γ, Group (splitGroup γ)]
  splitSet : H1_K_C → Type u
  [instAct : ∀ γ, MulAction (splitGroup γ) (splitSet γ)]
  decompSubgroup : ∀ γ, Subgroup (splitGroup γ)
  fibre_transitive : ∀ γ, (∀ v, loc_C v γ = base_Kv_C v) → ∀ g₁ g₂ : splitGroup γ, ∃ d : decompSubgroup γ, (d : splitGroup γ) * g₁ = g₂
  local_fixed_point : ∀ γ, (∀ v, loc_C v γ = base_Kv_C v) → ∃ s : splitSet γ, ∀ g : decompSubgroup γ, (g : splitGroup γ) • s = s
  global_point_trivial : ∀ γ, (∃ s : splitSet γ, ∀ g : splitGroup γ, g • s = s) → γ = base_C
attribute [instance] FiniteComponentShaInput.instGroup FiniteComponentShaInput.instAct
structure SolvableGroupData where
  dimX : ℕ
  trdeg_k : ℕ
  hdimX_pos : 0 < dimX
  htrdeg_ge_two : 2 ≤ trdeg_k + dimX
  H1_K_G : Type u
  base_G : H1_K_G
  Divisors : Type u
  [instNonemptyDivisors : Nonempty Divisors]
  H1_Kv_G : Divisors → Type u
  base_Kv : ∀ v, H1_Kv_G v
  loc_G : ∀ v, H1_K_G → H1_Kv_G v
  twistAt : ∀ α : H1_K_G, Σ' (choices : FiniteChoicesData.{u}) (H1_K_G0 : Type u) (H1_Kv_G0 : choices.Divisors → Type u) (H1_Kv_G_U : choices.Divisors → Type u) (base_Kv_G_U : ∀ v, H1_Kv_G_U v) (loc_G_U : ∀ v, H1_K_G → H1_Kv_G_U v) (loc_G0 : ∀ v, H1_K_G0 → H1_Kv_G0 v) (H1_K_C : Type u) (base_C : H1_K_C) (H1_Kv_C : choices.Divisors → Type u) (base_Kv_C : ∀ v, H1_Kv_C v) (loc_C : ∀ v, H1_K_C → H1_Kv_C v) (_compSha : FiniteComponentShaInput.{u} H1_K_C base_C H1_Kv_C base_Kv_C loc_C) (twist_equiv : H1_K_G ≃ H1_K_G) (to_C : H1_K_G → H1_K_C) (to_C_Kv : ∀ v, H1_Kv_G_U v → H1_Kv_C v)
       (G0_to_G : H1_K_G0 → H1_K_G) (G0_to_G_Kv : ∀ v, H1_Kv_G0 v → H1_Kv_G_U v) (connect_C_Kv : ∀ v, choices.C_Kv v → H1_Kv_G0 v) (G0_to_S : H1_K_G0 → choices.H1_K_S) (G0_to_S_Kv : ∀ v, H1_Kv_G0 v → choices.H1_Kv_S v) (H1_K_S_twist : H1_K_G0 → Type u) (base_S_twist : ∀ β, H1_K_S_twist β) (twist_S : ∀ β, choices.H1_K_S ≃ H1_K_S_twist β) (G0_to_S_twist : ∀ β, H1_K_G0 → H1_K_S_twist β) (U_twist : H1_K_G0 → Type u) (_hU_sub : ∀ β, Subsingleton (U_twist β)) (twist_G0 : H1_K_G0 → (H1_K_G0 ≃ H1_K_G0)) (U_to_G0 : ∀ β, U_twist β → H1_K_G0),
      (∀ x, (∀ v, loc_G v x = loc_G v α) → ∀ v, loc_G_U v (twist_equiv x) = base_Kv_G_U v) ∧ (∀ v, to_C_Kv v (base_Kv_G_U v) = base_Kv_C v) ∧ (∀ v x, to_C_Kv v (loc_G_U v x) = loc_C v (to_C x)) ∧ (∀ x, to_C x = base_C → ∃ y : H1_K_G0, G0_to_G y = x) ∧ (∀ v y, G0_to_G_Kv v (loc_G0 v y) = loc_G_U v (G0_to_G y)) ∧ (∀ v y, G0_to_G_Kv v y = base_Kv_G_U v → ∃ c : choices.C_Kv v, connect_C_Kv v c = y) ∧ (∀ v y, G0_to_S_Kv v (loc_G0 v y) = choices.loc v (G0_to_S y)) ∧ (∀ v c, G0_to_S_Kv v (connect_C_Kv v c) = choices.eval_z v c) ∧ (∀ β, twist_S β (G0_to_S β) = base_S_twist β) ∧
      (∀ β γ, G0_to_S_twist β (twist_G0 β γ) = twist_S β (G0_to_S γ)) ∧ (∀ β γ, G0_to_S_twist β γ = base_S_twist β → ∃ u : U_twist β, U_to_G0 β u = γ)
structure MainVarietyContext where
  trdeg_k : ℕ
  dimX : ℕ
  hdimX_pos : 0 < dimX
  SolvableGroup : Type u
  [instNonemptySolvGroup : Nonempty SolvableGroup]
  solvH1 : SolvableGroup → Type u
  solvDiv : Type u
  [instNonemptySolvDiv : Nonempty solvDiv]
  solvLocH1 : SolvableGroup → solvDiv → Type u
  solvLoc : ∀ (G : SolvableGroup) (v : solvDiv), solvH1 G → solvLocH1 G v
  solvBase : ∀ G : SolvableGroup, solvH1 G
  solvableDataOfTrdeg : 2 ≤ trdeg_k + dimX → ∀ G : SolvableGroup, Σ' (D : SolvableGroupData.{u}) (eH : solvH1 G ≃ D.H1_K_G) (eD : solvDiv ≃ D.Divisors) (eL : ∀ v, solvLocH1 G v ≃ D.H1_Kv_G (eD v)), ∀ v x, eL v (solvLoc G v x) = D.loc_G (eD v) (eH x)
  AbelianNormTorus : Type u
  [instNonemptyTorus : Nonempty AbelianNormTorus]
  torusAsSolvable : AbelianNormTorus → SolvableGroup
  [torusH1CommGroup : ∀ T : AbelianNormTorus, CommGroup (solvH1 (torusAsSolvable T))]
  [torusLocCommGroup : ∀ (T : AbelianNormTorus) (v : solvDiv), CommGroup (solvLocH1 (torusAsSolvable T) v)]
  torusBase_one : ∀ T : AbelianNormTorus, solvBase (torusAsSolvable T) = 1
  torusLoc_one : ∀ (T : AbelianNormTorus) (v : solvDiv), solvLoc (torusAsSolvable T) v 1 = 1
  torusLoc_mul : ∀ (T : AbelianNormTorus) (v : solvDiv) (x y : solvH1 (torusAsSolvable T)), solvLoc (torusAsSolvable T) v (x * y) = solvLoc (torusAsSolvable T) v x * solvLoc (torusAsSolvable T) v y
  curveCompletion : trdeg_k = 0 → dimX = 1 → ∀ (m : ℕ), 1 < m → Σ' (C : NumberFieldCurveData.{u} m) (placeEmbed : solvDiv → C.Places), ∀ (L₀ : Type u) [Field L₀] [Algebra (RatFunc C.k) L₀] [FiniteDimensional (RatFunc C.k) L₀] [IsGalois (RatFunc C.k) L₀] (hGal₀ : Nonempty ((L₀ ≃ₐ[RatFunc C.k] L₀) ≃* Multiplicative (Fin 4 → ZMod m))) (hReg₀ : IsRegularOverBase C.k L₀),
          let pb := C.pullbackCover L₀ hGal₀ hReg₀
          Σ' (T : AbelianNormTorus) (eH : NormQuotient C.K pb.L ≃* solvH1 (torusAsSolvable T)) (eLoc : ∀ v : solvDiv, ((pb.placeData (placeEmbed v)).Kvˣ ⧸ productNormSubgroup (pb.placeData (placeEmbed v))) ≃* solvLocH1 (torusAsSolvable T) v), ∀ (v : solvDiv) (x : NormQuotient C.K pb.L), solvLoc (torusAsSolvable T) v (eH x) = eLoc v (torusLocalizationHom pb.placeData x (placeEmbed v))
attribute [instance] SolvableGroupData.instNonemptyDivisors MainVarietyContext.instNonemptySolvGroup MainVarietyContext.instNonemptySolvDiv MainVarietyContext.instNonemptyTorus MainVarietyContext.torusH1CommGroup MainVarietyContext.torusLocCommGroup
def MainVarietyContext.torusShaSubgroup (X : MainVarietyContext.{u}) (T : X.AbelianNormTorus) : Subgroup (X.solvH1 (X.torusAsSolvable T)) := { carrier := { x | ∀ v, X.solvLoc (X.torusAsSolvable T) v x = X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }, one_mem' := fun v => by rw [X.torusBase_one T], mul_mem' := fun {a b} ha hb v => by rw [X.torusLoc_mul T v a b, ha v, hb v, X.torusBase_one T, X.torusLoc_one T v, mul_one], inv_mem' := fun {a} ha v => by have h1 : X.solvLoc (X.torusAsSolvable T) v a * X.solvLoc (X.torusAsSolvable T) v a⁻¹ = 1 := (by rw [← X.torusLoc_mul T v a a⁻¹, mul_inv_cancel, X.torusLoc_one T v]); rw [ha v, X.torusBase_one T, X.torusLoc_one T v, one_mul] at h1; rw [X.torusBase_one T, X.torusLoc_one T v]; exact h1 }
@[instance_reducible]
def MainVarietyContext.torusShaCommGroup (X : MainVarietyContext.{u}) (T : X.AbelianNormTorus) : CommGroup { x : X.solvH1 (X.torusAsSolvable T) // ∀ v, X.solvLoc (X.torusAsSolvable T) v x = X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) } := (X.torusShaSubgroup T).toCommGroup
attribute [instance] MainVarietyContext.torusShaCommGroup
def MainVarietyContext.CondI (X : MainVarietyContext.{u}) : Prop := 2 ≤ X.trdeg_k + X.dimX
def MainVarietyContext.CondII (X : MainVarietyContext.{u}) : Prop :=
  ∀ (G : X.SolvableGroup) (y : ∀ v : X.solvDiv, X.solvLocH1 G v),
    { x : X.solvH1 G | ∀ v, X.solvLoc G v x = y v }.Finite
def MainVarietyContext.CondIII (X : MainVarietyContext.{u}) : Prop :=
  ∀ T : X.AbelianNormTorus,
    { x : X.solvH1 (X.torusAsSolvable T) | ∀ v, X.solvLoc (X.torusAsSolvable T) v x = X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }.Finite
end DiscreteSelmer
namespace DiscreteSelmer.Paper
universe u
theorem lemma_2_1_norm_number {E E' : Type u} [Field E] [Field E'] [NumberField E] [NumberField E'] [Algebra E E'] [FiniteDimensional E E'] [IsGalois E E'] {m : ℕ} (D : NumberFieldNormInputs E E' m) (a : Eˣ) : a ^ (m ^ 2) ∈ normSubgroup E E' := by
  sorry
theorem hensel_principal_unit_root {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [CharZero (IsLocalRing.ResidueField R)] {d : ℕ} (hd : 0 < d) (q : Rˣ) (hq : IsLocalRing.residue R (q : R) = 1) : ∃ c : Rˣ, c ^ d = q := by
  sorry
theorem lemma_2_2_norm_local {m : ℕ} (D : LocalCurvePlaceData.{u} m) (a : D.Rvˣ) : (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 2 * D.e_v) ∈ normSubgroup D.Kv D.Lw ∧ (Units.map (algebraMap D.Rv D.Kv).toMonoidHom a) ^ (m ^ 3) ∈ normSubgroup D.Kv D.Lw := by
  sorry
theorem lemma_2_3_norm_vertical {K L : Type u} [Field K] [Field L] [CharZero K] [Algebra K L] [FiniteDimensional K L] (D : VerticalSpreadingData K L) (p : ℕ) (hp : p.Prime) (hnot : p ∉ D.badPrimes) : ∃ ν : Additive Kˣ →+ ℤ, Function.Surjective ν ∧ (∀ (x y : Kˣ) (hxy : (x : K) + (y : K) ≠ 0), min (ν (Additive.ofMul x)) (ν (Additive.ofMul y)) ≤ ν (Additive.ofMul (Units.mk0 ((x : K) + (y : K)) hxy))) ∧ (∀ q : ℚˣ, ν (Additive.ofMul (Units.map (Rat.castHom K).toMonoidHom q)) = padicValRat p (q : ℚ)) ∧ (∀ x ∈ normSubgroup K L, (Module.finrank K L : ℤ) ∣ ν (Additive.ofMul x)) := by
  sorry
theorem prop_2_4_kummer_quotient_surjective {Γ : Type u} [Group Γ] [Fintype Γ] (m : ℕ) (χ : Γ →* (ZMod m)ˣ) : Function.Surjective (fun f : Multiplicative (Fin 4 × Γ → ZMod m) => kummerQuotientMap m χ (SemidirectProduct.inl f)) := by
  sorry
theorem prop_2_4_linear_factors_indep {Ω : Type u} [Field Ω] {r m : ℕ} (hm : 1 < m) (c : Fin r → Ω) (hc : Function.Injective c) (e : Fin r → ℕ) (g : (RatFunc Ω)ˣ) (hrel : (∏ i : Fin r, (ratFuncXSubCUnit (c i)) ^ (e i)) = g ^ m) : ∀ i : Fin r, m ∣ e i := by
  sorry
theorem prop_2_4_norm_curve {m : ℕ} (C : NumberFieldCurveData.{u} m) : ∃ (L : Type u) (_ : Field L) (_ : Algebra C.K L) (_ : FiniteDimensional C.K L) (_ : IsGalois C.K L) (places : C.Places → LocalPlaceData C.K L), Nonempty ((L ≃ₐ[C.K] L) ≃* Multiplicative (Fin 4 → ZMod m)) ∧ ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup places), Function.Injective φ := by
  sorry
theorem example_2_q_t_branch_square_classes {Ω : Type u} [Field Ω] [CharZero Ω] (e : Fin 3 → ℕ) (g : (RatFunc Ω)ˣ) (hrel : (ratFuncXSubCUnit (0 : Ω)) ^ (e 0) * (ratFuncXSubCUnit (9 : Ω)) ^ (e 1) * (ratFuncXSubCUnit (25 : Ω)) ^ (e 2) = g ^ 2) : (∀ i : Fin 3, 2 ∣ e i) ∧ ((-25 : ℚ) / (-9 : ℚ) = (5 / 3 : ℚ) ^ 2) ∧ ((9 : ℚ) = 3 ^ 2) ∧ ((25 : ℚ) = 5 ^ 2) ∧ ((25 - 9 : ℚ) = 4 ^ 2) := by
  sorry
theorem example_2_q_t_seven_dim_torus (D : QSevenDimTorusData) : ∃ φ : (DirectSum ℕ (fun _ => ZMod 2)) →+ Additive (shaSubgroup D.placeData), Function.Injective φ := by
  sorry
theorem example_2_everywhere_good_reduction {m : ℕ} (D : EverywhereGoodReductionData.{u} m) : ∃ φ : (DirectSum ℕ (fun _ => ZMod m)) →+ Additive (shaSubgroup D.placeData), Function.Injective φ := by
  sorry
theorem lemma_3_2_ab_geom (D : AbelianGeomBrauerData.{u}) : Finite D.H1_Ubar_A_Gk := by
  sorry
theorem theorem_3_1_ab_point (D : AbelianPointSpecData.{u}) : Finite D.sp_c.ker := by
  sorry
theorem lemma_3_3_ab_extend (D : AbelianExtendData.{u}) (x : D.H1_K_A) (hx : D.IsIntegral x) : (∃! u : D.H1_U_A, D.toGeneric u = x) ∧ (∀ (u : D.H1_U_A), D.toGeneric u = x → ∀ v : D.Divisors, D.loc v x = 0 → D.restrictSmooth v u = 0) := by
  sorry
theorem theorem_1_2_mainab (extData : AbelianExtendData.{u}) (ptData : AbelianPointSpecData.{u}) (hUA : extData.H1_U_A ≃+ ptData.H1_U_A) (v0 : extData.Divisors) (pointOnDiv0 : ∀ u : extData.H1_U_A, extData.restrictSmooth v0 u = 0 → ptData.sp_c (hUA u) = 0) : Finite { x : extData.H1_K_A // ∀ v : extData.Divisors, extData.loc v x = 0 } ∧ Finite ptData.sp_c.ker := by
  sorry
theorem corollary_3_4_ab_tate_kernel {PSet : Set ℕ} (hPSet : PSet.Nonempty) (hPrimes : ∀ p ∈ PSet, p.Prime) (D : TateSpecializationData.{u} PSet) : Nonempty (D.spLim.ker ≃+ SigmaCompletion PSet D.sp_pts.ker) := by
  sorry
theorem corollary_3_4_ab_tate_injective (D : TateHilbertDensityData.{u}) : ∀ V : D.ZariskiOpen, ∃ c : D.ClosedPoint, D.memOpen c V ∧ ∀ (PSet : Set ℕ), PSet.Nonempty → (∀ p ∈ PSet, p.Prime) → Function.Injective (D.tateAt c PSet).spLim := by
  sorry
theorem discrete_selmer_conjecture (D : DiscreteSelmerData.{u}) : (∀ ℓ : ℕ, ℓ.Prime → Subsingleton (TateModuleOfTorsion {ℓ} D.Sha_U_A)) ∧ D.kummerImage = ⊤ := by
  sorry
theorem lemma_4_1_hi_constants (D : TorusDivisorModuleData.{u}) : Finite D.constantsToGeneric.ker ∧ D.constantsToGeneric.range ≤ D.integralSubgroup ∧ Finite (D.integralSubgroup ⧸ (D.constantsToGeneric.range.addSubgroupOf D.integralSubgroup)) := by
  sorry
theorem prop_4_2_incidence_dimension_and_pairing {d N : ℕ} (hd : 2 ≤ d) (hN : 2 ≤ N) {G C : Type u} [Group G] [MulAction G C] (c₁ c₂ : C) (hne : c₁ ≠ c₂) : d + N - 1 < 2 * d + N - 2 ∧ Disjoint { p : C × C | p.1 = p.2 } { p : C × C | p.1 ≠ p.2 } ∧ ({ p : C × C | p.1 = p.2 }.Nonempty) ∧ ({ p : C × C | p.1 ≠ p.2 }.Nonempty) ∧ (∀ (g : G) (p : C × C), p.1 = p.2 → g • p.1 = g • p.2) ∧ (∀ (g : G) (p : C × C), p.1 ≠ p.2 → g • p.1 ≠ g • p.2) := by
  sorry
theorem prop_4_2_hi_special (D : SemiabelianGeneralHyperplaneData.{u}) : D.generalHyperplanes.Nonempty ∧ ∀ (H : D.Hyperplane) (hH : H ∈ D.generalHyperplanes) (y : (D.atHyperplane H hH).H1_Kv_S (D.atHyperplane H hH).divD), { s : D.H1_K_S | s ∈ D.integralS ∧ (D.atHyperplane H hH).loc_S (D.atHyperplane H hH).divD (D.ambientEquiv H hH s) = y }.Finite := by
  sorry
theorem prop_4_3_hi_choices (D : FiniteChoicesData.{u}) : { a : D.H1_K_S | ∀ v : D.Divisors, ∃ c : D.C_Kv v, D.loc v a = D.eval_z v c }.Finite := by
  sorry
theorem theorem_4_4_hi_solvable (D : SolvableGroupData.{u}) (y : ∀ v : D.Divisors, D.H1_Kv_G v) : { x : D.H1_K_G | ∀ v : D.Divisors, D.loc_G v x = y v }.Finite := by
  sorry
theorem theorem_1_1_main (X : MainVarietyContext.{u}) : (X.CondI ↔ X.CondII) ∧ (X.CondII ↔ X.CondIII) ∧ (¬ X.CondI → ∀ m : ℕ, 1 < m → ∃ (T : X.AbelianNormTorus) (f : DirectSum ℕ (fun _ => ZMod m) →+ Additive { x : X.solvH1 (X.torusAsSolvable T) // ∀ v, X.solvLoc (X.torusAsSolvable T) v x = X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }), Function.Injective f) := by
  sorry
end DiscreteSelmer.Paper
