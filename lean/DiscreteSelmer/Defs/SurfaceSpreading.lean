/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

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
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# Scheme-Level Objects for Surface Spreading and Vertical DVR Setup (Proposition 4.3)

Genuine scheme-theoretic definitions in Mathlib `v4.35.0` for the four objects appearing
in the curve branch (`dim U = 1`, `trdeg_ℚ k ≥ 1`) of Proposition 4.3 (`hi:choices`):

1. **Smooth quasi-projective surface `𝒰 → B` over a smooth geometrically integral curve `B / k₀`**
   with geometrically integral curve fibres (`IsQuasiProjectiveOver`, `SmoothCurveOver`,
   `SmoothQuasiProjectiveSurfaceOverCurve`);
2. **Semiabelian scheme `1 → T → S → A → 1` over `𝒰`** (`IsAbelianScheme`,
   `multiplicativeGroupScheme`, `splitTorusOver`, `IsTorusOver`, `SemiabelianSchemeExtension`);
3. **Étale cohomology `H¹(X_et, G)` (and `H¹(C, S_C)`)** of a commutative group scheme `G / X`
   via Mathlib's small étale site `X.smallEtaleTopology` and `CategoryTheory.Sheaf.H`
   (`groupSchemeEtalePresheaf`, `groupSchemeEtaleSheaf`, `groupSchemeEtaleCohomology`,
   `groupSchemeEtaleH1`);
4. **Relative étale coordinate DVR `Spec R → 𝒰` at a closed point `y ∈ 𝒰_s`**
   (`RelativeEtaleCoordinateDVR`), together with the proved valuative-criterion extension of
   `Frac(R)`-points of any finite cover `𝒞 → 𝒰` to `R`-points (`valuative_extend_over_dvr`).
-/

namespace DiscreteSelmer.SurfaceSpreading

open CategoryTheory Limits Opposite AlgebraicGeometry MonObj CartesianMonoidalCategory
open scoped MonoidalCategory CategoryTheory.MonObj

universe u

/-! ## 1. Projective Space, Quasi-Projective Morphisms, Curves, and Spread Surfaces -/

section QuasiProjective

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective `N`-space `ℙ^N_ℤ = Proj ℤ[X₀, …, X_N]` in universe `u`. -/
noncomputable def projectiveSpaceℤ (N : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) (ULift.{u} ℤ))

/-- Projective `N`-space `ℙ^N_B := B × ℙ^N_ℤ` over an arbitrary base scheme `B`. -/
noncomputable def projectiveSpaceOver (B : Scheme.{u}) (N : ℕ) : Scheme.{u} :=
  pullback (terminal.from B) (terminal.from (projectiveSpaceℤ.{u} N))

/-- Structure projection `ℙ^N_B ⟶ B`. -/
noncomputable def projectiveSpaceOverProj (B : Scheme.{u}) (N : ℕ) :
    projectiveSpaceOver B N ⟶ B :=
  pullback.fst (terminal.from B) (terminal.from (projectiveSpaceℤ.{u} N))

/-- A morphism `f : X ⟶ B` is **quasi-projective** (Stacks Tag 01VV / EGA II) if it factors as a
quasi-compact locally closed immersion `ι : X ⟶ ℙ^N_B` followed by the projection `ℙ^N_B ⟶ B`. -/
def IsQuasiProjectiveOver (B : Scheme.{u}) {X : Scheme.{u}} (f : X ⟶ B) : Prop :=
  ∃ (N : ℕ) (j : X ⟶ projectiveSpaceOver B N),
    IsImmersion j ∧ QuasiCompact j ∧ j ≫ projectiveSpaceOverProj B N = f

end QuasiProjective

/-- A smooth geometrically integral curve `B` over a field `k₀`. -/
structure SmoothCurveOver (k₀ : Type u) [Field k₀] where
  B : Scheme.{u}
  toBase : B ⟶ Spec ↧k₀
  [isIntegral : IsIntegral B]
  [smoothDimOne : SmoothOfRelativeDimension 1 toBase]
  [geomIntegral : GeometricallyIntegral toBase]
  [isSeparated : IsSeparated toBase]
  [quasiCompact : QuasiCompact toBase]

attribute [instance] SmoothCurveOver.isIntegral SmoothCurveOver.smoothDimOne
  SmoothCurveOver.geomIntegral SmoothCurveOver.isSeparated SmoothCurveOver.quasiCompact

/-- A smooth quasi-projective surface `𝒰 → B` over a smooth geometrically integral curve `B / k₀`
with smooth geometrically integral curve fibres (the spread surface of Proposition 4.3). -/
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

attribute [instance] SmoothQuasiProjectiveSurfaceOverCurve.isIntegral
  SmoothQuasiProjectiveSurfaceOverCurve.smoothDimOne
  SmoothQuasiProjectiveSurfaceOverCurve.geomIntegral
  SmoothQuasiProjectiveSurfaceOverCurve.isSeparated
  SmoothQuasiProjectiveSurfaceOverCurve.quasiCompact

/-- The vertical fibre `𝒰_s := 𝒰 ×_B Spec k(s)` over a point `s : B`. -/
noncomputable def SmoothQuasiProjectiveSurfaceOverCurve.verticalFiber {k₀ : Type u} [Field k₀]
    (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) (s : S.base.B) : Scheme.{u} :=
  S.toB.fiber s

/-- The generic curve fibre `U := 𝒰 ×_B Spec k(B)` over `k = k₀(B)`. -/
noncomputable def SmoothQuasiProjectiveSurfaceOverCurve.genericCurve {k₀ : Type u} [Field k₀]
    (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) : Scheme.{u} :=
  S.toB.fiber (genericPoint S.base.B)

/-! ## 2. Semiabelian Schemes `1 → T → S → A → 1` over a Base Scheme `𝒰` -/

/-- An **abelian scheme** over `𝒰`: a commutative group scheme over `𝒰` that is smooth, proper,
and has geometrically connected fibres (Faltings–Chai / Milne). -/
class IsAbelianScheme {𝒰 : Scheme.{u}} (A : Over 𝒰) [GrpObj A] : Prop extends
    IsCommMonObj A, Smooth A.hom, IsProper A.hom, GeometricallyConnected A.hom

/-- The split rank-`r` torus `𝔾_{m,ℤ}^r = Spec ℤ[X₁^{±1}, …, X_r^{±1}]` over `Spec (ULift ℤ)`,
realized via the cocommutative group Hopf algebra `MonoidAlgebra (ULift ℤ) (Multiplicative (Fin r → ℤ))`. -/
noncomputable def splitTorusℤ (r : ℕ) : CommGrp (Over (Spec ↧(ULift.{u} ℤ))) :=
  CommGrp.mk
    ((Spec ↧(MonoidAlgebra (ULift.{u} ℤ) (Multiplicative (Fin r → ℤ)))).asOver
      (Spec ↧(ULift.{u} ℤ)))

/-- The split rank-`r` algebraic torus `𝔾_{m,𝒰}^r = 𝔾_{m,ℤ}^r ×_{Spec ℤ} 𝒰` over `𝒰`. -/
noncomputable def splitTorusOver (𝒰 : Scheme.{u}) (r : ℕ) : CommGrp (Over 𝒰) :=
  (Over.pullback (specULiftZIsTerminal.from 𝒰)).mapCommGrp.obj (splitTorusℤ.{u} r)

/-- The multiplicative group scheme `𝔾_{m,𝒰} = 𝔾_{m,𝒰}^1` over any scheme `𝒰`. -/
noncomputable abbrev multiplicativeGroupScheme (𝒰 : Scheme.{u}) : CommGrp (Over 𝒰) :=
  splitTorusOver 𝒰 1

/-- An **algebraic torus** over `𝒰` (constant-rank isotrivial torus, matching SGA 3 Exp. IX Def. 1.3
over an integral smooth base `𝒰`; over a disconnected base SGA 3 allows locally constant rank):
a smooth affine commutative group scheme over `𝒰` that becomes isomorphic to a split torus
`𝔾_{m,𝒱}^r` after base change along a surjective finite étale cover `π : 𝒱 ⟶ 𝒰`. -/
class IsTorusOver {𝒰 : Scheme.{u}} (T : Over 𝒰) [GrpObj T] : Prop extends
    IsCommMonObj T, IsAffineHom T.hom, Smooth T.hom where
  exists_etale_splitting :
    ∃ (𝒱 : Scheme.{u}) (π : 𝒱 ⟶ 𝒰) (r : ℕ),
      IsFinite π ∧ Etale π ∧ Surjective π ∧
        Nonempty (((Over.pullback π).mapCommGrp.obj (CommGrp.mk T)) ≅ splitTorusOver 𝒱 r)

/-- A **semiabelian scheme extension** `1 → T → S → A → 1` over a scheme `𝒰`: a short exact
sequence of commutative group schemes over `𝒰` with `T` an algebraic torus, `A` an abelian scheme,
`S` smooth, `q : S ⟶ A` smooth and surjective, and `T = ker(q)` as a pullback in `Over 𝒰`. -/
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

attribute [instance] SemiabelianSchemeExtension.grpT SemiabelianSchemeExtension.grpS
  SemiabelianSchemeExtension.grpA SemiabelianSchemeExtension.commS
  SemiabelianSchemeExtension.isTorus SemiabelianSchemeExtension.isAbelian
  SemiabelianSchemeExtension.smoothS SemiabelianSchemeExtension.homI
  SemiabelianSchemeExtension.homQ SemiabelianSchemeExtension.smoothQ
  SemiabelianSchemeExtension.surjQ

/-! ## 3. Étale Cohomology `H^n(X_et, G)` of a Commutative Group Scheme `G / X` -/

/-- The representable presheaf of abelian groups `U ↦ Hom_{Over X}(U, G)` on the small étale site
`X.Etale` of a scheme `X`, for any commutative group scheme `G` over `X`. -/
noncomputable def groupSchemeEtalePresheaf (X : Scheme.{u}) (G : Over X)
    [GrpObj G] [IsCommMonObj G] : (X.Etale)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U :=
    letI : CommGroup (Over.mk U.unop.hom ⟶ G) := Hom.commGroup
    AddCommGrpCat.of (Additive (Over.mk U.unop.hom ⟶ G))
  map {U V} φ :=
    letI : CommGroup (Over.mk U.unop.hom ⟶ G) := Hom.commGroup
    letI : CommGroup (Over.mk V.unop.hom ⟶ G) := Hom.commGroup
    let f : Over.mk V.unop.hom ⟶ Over.mk U.unop.hom := Over.homMk φ.unop.left (by simp)
    AddCommGrpCat.ofHom
      { toFun := fun g => Additive.ofMul (f ≫ Additive.toMul g)
        map_zero' := congrArg Additive.ofMul (((yonedaGrpObj G).map f.op).hom.map_one)
        map_add' := fun g₁ g₂ =>
          congrArg Additive.ofMul (((yonedaGrpObj G).map f.op).hom.map_mul (Additive.toMul g₁) (Additive.toMul g₂)) }
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro g
    exact congrArg Additive.ofMul (by ext; exact Category.id_comp _)
  map_comp {U V W} φ ψ := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro g
    exact congrArg Additive.ofMul (by ext; exact Category.assoc _ _ _)

/-- The sheaf of abelian groups on `X.smallEtaleTopology` associated to a commutative group scheme
`G` over `X` (by faithfully flat descent, `groupSchemeEtalePresheaf X G` is already a sheaf). -/
noncomputable def groupSchemeEtaleSheaf (X : Scheme.{u}) (G : Over X)
    [GrpObj G] [IsCommMonObj G] : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  (presheafToSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj (groupSchemeEtalePresheaf X G)

/-- Étale cohomology `H^n(X_et, G)` of a commutative group scheme `G` over `X`, defined as
`CategoryTheory.Sheaf.H (groupSchemeEtaleSheaf X G) n` on `X.smallEtaleTopology`. -/
noncomputable def groupSchemeEtaleCohomology (X : Scheme.{u}) (G : Over X)
    [GrpObj G] [IsCommMonObj G] (n : ℕ) : Type u :=
  Sheaf.H (groupSchemeEtaleSheaf X G) n

noncomputable instance instAddCommGroupEtaleCohomology (X : Scheme.{u}) (G : Over X)
    [GrpObj G] [IsCommMonObj G] (n : ℕ) :
    AddCommGroup (groupSchemeEtaleCohomology X G n) :=
  inferInstanceAs (AddCommGroup (Sheaf.H (groupSchemeEtaleSheaf X G) n))

/-- First étale cohomology `H¹(X_et, G)` of a commutative group scheme `G` over `X`. -/
noncomputable abbrev groupSchemeEtaleH1 (X : Scheme.{u}) (G : Over X)
    [GrpObj G] [IsCommMonObj G] : Type u :=
  groupSchemeEtaleCohomology X G 1

/-- Base-changed group scheme `G_C := G ×_X C` over a scheme morphism `f : C ⟶ X`. -/
noncomputable def pullBackCommGrp {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X)
    [GrpObj G] [IsCommMonObj G] : CommGrp (Over C) :=
  (Over.pullback f).mapCommGrp.obj (CommGrp.mk G)

/-- Étale cohomology `H¹(C, G_C)` for a morphism `f : C ⟶ X` (in particular a finite étale cover
`C → 𝒰` with `G = S`). -/
noncomputable def groupSchemeEtaleH1Over {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X)
    [GrpObj G] [IsCommMonObj G] : Type u :=
  groupSchemeEtaleCohomology C (pullBackCommGrp f G).X 1

noncomputable instance instAddCommGroupEtaleH1Over {X C : Scheme.{u}} (f : C ⟶ X) (G : Over X)
    [GrpObj G] [IsCommMonObj G] :
    AddCommGroup (groupSchemeEtaleH1Over f G) :=
  instAddCommGroupEtaleCohomology C (pullBackCommGrp f G).X 1

/-! ## 4. Relative Étale Coordinate DVR `Spec R → 𝒰` and Valuative Extension -/

/-- A **relative étale coordinate DVR** `Spec R → 𝒰` at a point `y ∈ 𝒰_s` of a smooth
quasi-projective surface `𝒰 → B` (Proposition 4.3, EGA IV₄ Prop. 17.11.4 / Stacks 02GH):
a relative étale coordinate `t ∈ Γ(𝒰, W)` vanishing at `y` whose zero locus `V(t)` has local ring
`R = Localization.AtPrime p_y.asIdeal` at `y` which is a DVR with uniformizer the pullback of a
uniformizer of `𝒪_{B, s}`. -/
structure RelativeEtaleCoordinateDVR {k₀ : Type u} [Field k₀]
    (S : SmoothQuasiProjectiveSurfaceOverCurve k₀) (s : S.base.B) (y : S.𝒰)
    (hy : S.toB y = s) where
  V : S.base.B.Opens
  hV : IsAffineOpen V
  hsV : s ∈ V
  W : S.𝒰.Opens
  hW : IsAffineOpen W
  hyW : y ∈ W
  hWV : W ≤ S.toB ⁻¹ᵁ V
  /-- Relative étale coordinate near `y` vanishing at `y`. -/
  t : Γ(S.𝒰, W)
  ht_vanish : S.𝒰.evaluation W y hyW t = 0
  /-- Relative étale condition: `Γ(B, V)[X] → Γ(𝒰, W)` sending `X ↦ t` is étale. -/
  ht_etale : (Polynomial.eval₂RingHom (S.toB.appLE V W hWV).hom t).Etale
  /-- The point `p_y` on the zero locus `Spec (Γ(𝒰, W) / (t))` mapping to `y ∈ 𝒰`. -/
  p_y : PrimeSpectrum (Γ(S.𝒰, W) ⧸ Ideal.span ({t} : Set Γ(S.𝒰, W)))
  hp_y_map :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({t} : Set Γ(S.𝒰, W))))) ≫
      hW.fromSpec) p_y = y
  /-- The local ring `R` of `V(t)` at `y` is a discrete valuation ring. -/
  [isDomainR : IsDomain (Localization.AtPrime p_y.asIdeal)]
  [isDVRR : IsDiscreteValuationRing (Localization.AtPrime p_y.asIdeal)]

attribute [instance] RelativeEtaleCoordinateDVR.isDomainR RelativeEtaleCoordinateDVR.isDVRR

/-- The actual local ring `R` of the zero locus `V(t)` at `y`. -/
abbrev RelativeEtaleCoordinateDVR.R {k₀ : Type u} [Field k₀]
    {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s}
    (D : RelativeEtaleCoordinateDVR S s y hy) : Type u :=
  Localization.AtPrime D.p_y.asIdeal

/-- The canonical scheme morphism `Spec R ⟶ 𝒰` factoring through the zero locus `V(t) ⊆ W ⊆ 𝒰`. -/
noncomputable def RelativeEtaleCoordinateDVR.specToU {k₀ : Type u} [Field k₀]
    {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s}
    (D : RelativeEtaleCoordinateDVR S s y hy) : Spec ↧D.R ⟶ S.𝒰 :=
  Spec.map (CommRingCat.ofHom (algebraMap _ D.R)) ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span ({D.t} : Set Γ(S.𝒰, D.W))))) ≫
    D.hW.fromSpec

/-- The generic-point morphism `Spec Frac(R) ⟶ Spec R ⟶ 𝒰`. -/
noncomputable def RelativeEtaleCoordinateDVR.specFracToU {k₀ : Type u} [Field k₀]
    {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s}
    (D : RelativeEtaleCoordinateDVR S s y hy) : Spec ↧(FractionRing D.R) ⟶ S.𝒰 :=
  Spec.map (CommRingCat.ofHom (algebraMap D.R (FractionRing D.R))) ≫ D.specToU

/-- **Valuative criterion extension over a relative étale coordinate DVR** (proved unconditionally
from Mathlib's `IsProper.eq_valuativeCriterion`, closing EGA II Thm. 7.3.8 / Stacks 0BX5):
for any finite morphism `cMap : 𝒞 ⟶ 𝒰`, every `Frac(R)`-point of `𝒞` over `Spec R ⟶ 𝒰`
extends uniquely to an `R`-point `Spec R ⟶ 𝒞`. -/
theorem valuative_extend_over_dvr {k₀ : Type u} [Field k₀]
    {S : SmoothQuasiProjectiveSurfaceOverCurve k₀} {s : S.base.B} {y : S.𝒰} {hy : S.toB y = s}
    (D : RelativeEtaleCoordinateDVR S s y hy)
    {𝒞 : Scheme.{u}} (cMap : 𝒞 ⟶ S.𝒰) [IsFinite cMap]
    (ptJ : Spec ↧(FractionRing D.R) ⟶ 𝒞)
    (hcomm : ptJ ≫ cMap = D.specFracToU) :
    ∃! ptR : Spec ↧D.R ⟶ 𝒞,
      Spec.map (CommRingCat.ofHom (algebraMap D.R (FractionRing D.R))) ≫ ptR = ptJ ∧
      ptR ≫ cMap = D.specToU := by
  have hProper : IsProper cMap := inferInstance
  have hVC : ValuativeCriterion cMap := by
    have hEq := congrFun (congrFun (congrFun IsProper.eq_valuativeCriterion 𝒞) S.𝒰) cMap
    exact ((hEq.mp hProper).1.1.1)
  let sq : ValuativeCommSq cMap :=
    { R := D.R
      K := FractionRing D.R
      i₁ := ptJ
      i₂ := D.specToU
      commSq := ⟨hcomm⟩ }
  obtain ⟨⟨ptR, h1, h2⟩⟩ := (ValuativeCriterion.existence hVC) sq
  refine ⟨ptR, ⟨h1, h2⟩, fun ptR' ⟨h1', h2'⟩ => ?_⟩
  have hSub := (ValuativeCriterion.uniqueness hVC) sq
  exact congrArg (fun l => l.l) (hSub.elim ⟨ptR', h1', h2'⟩ ⟨ptR, h1, h2⟩)

end DiscreteSelmer.SurfaceSpreading
