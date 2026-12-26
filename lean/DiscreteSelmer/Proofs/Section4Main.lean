/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Proofs.Section2Curve
public import DiscreteSelmer.Proofs.Section4Torus

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 4 Main Proofs (`Proposition 4.3`, `Theorem 4.4`, `Theorem 1.1`)

Proves:
* **Proposition 4.3 (`hi:choices`)**: finiteness of classes matching finite-cover local
  evaluations for `trdeg_ℚ K ≥ 2` (horizontal torus lifting from `S`-integrality,
  vertical valuation agreement from supplied `VerticalDVRTestData`, and DVR torus
  lifting);
* **Theorem 4.4 (`hi:solvable`)**: finite localization fibres for every algebraic `K`-group
  with solvable identity component when `trdeg_ℚ K ≥ 2` (`decompSubgroup = ⊤` from
  `fibre_transitive`, `Function.Injective G0_to_S` via twisted Chevalley exactness, and
  `c_v^* z` local evaluation from local exactness and supplied pushforward compatibility);
* **Theorem 1.1 (`main`)**: complete equivalence `(i) ↔ (ii) ↔ (iii)` plus
  `⨁_{j ≥ 1} ℤ/mℤ ↪ Sha_X(T)` when `(i)` fails on abstract `MainVarietyContext`
  (place monotonicity `Sha_C(T) ↪* Sha_X(T)`).
-/

/-! ## Vertical Valuation Comparison & Proof of Proposition 4.3 (`hi:choices`) -/

/-- Vertical local integrality from `VerticalDVRTestData` for a cocycle `c` at vertical prime `s`:
1. Proves horizontal integral lift `b_Rv` at `V.vHit` and deduces the reduction identity
   `T_to_S_Rv b_Rv = eval_z_Rv c₁ - eval_z_Rv c₂` in `H¹(R_v, S)` via proved
   `semiabelian_intToLoc_S_inj` (`H¹(R_v, S) ↪ H¹(K_v, S)`);
2. Extends both `Frac(R)`-points `ptJOf c₁, ptJOf c₂` of the finite cover `spread.𝒞 → 𝒰` to
   `Spec dvr.R`-points via proved `SurfaceSpreading.valuative_extend_over_dvr` (closing EGA II
   Thm. 7.3.8 / Stacks 0BX5), proving `R`-integrality of `T_to_S_J [eval_c]`;
3. Runs DVR torus lifting over `dvr.R` to kill `val_J [eval_c]`;
4. Proves entrywise valuation equality `val_Lw (loc_ML (c h)) = val_J (eval_c h)` from the
   shared-uniformizer factorization `cocycle_shared_unif`;
5. Applies `torus_local_integral_iff_val_zero` to conclude local torus integrality at `s`. -/
theorem vertical_local_integral_of_dvr_test
    {Divisors : Type u} {C_Kv : Divisors → Type u}
    {surfaceTorus : SemiabelianHyperplaneData.{u}}
    {horizDivA : Divisors → surfaceTorus.abelianExt.Divisors}
    {eval_z_Rv : ∀ v : Divisors, C_Kv v → surfaceTorus.H1_Rv_S (horizDivA v)}
    {s : surfaceTorus.torusU.Divisors}
    {c : Cocycle1 surfaceTorus.torusU.F surfaceTorus.torusU.M_L}
    {k₀ : Type u} [Field k₀]
    {surf : SurfaceSpreading.SmoothQuasiProjectiveSurfaceOverCurve.{u} k₀}
    {𝒞 : AlgebraicGeometry.Scheme.{u}} {cMap : Quiver.Hom 𝒞 surf.𝒰}
    [AlgebraicGeometry.IsFinite cMap]
    {sPt : surf.base.B} {y : surf.𝒰} {hy : surf.toB y = sPt}
    (dvr : SurfaceSpreading.RelativeEtaleCoordinateDVR surf sPt y hy)
    (vHit : Divisors)
    (U : VerticalDVRSharedUnifData.{u} surfaceTorus s c)
    {H1_R_S H1_J_S H1_R_A H1_J_A H1_C_S : Type u}
    [AddCommGroup H1_R_S] [AddCommGroup H1_J_S] [AddCommGroup H1_R_A] [AddCommGroup H1_J_A]
    [AddCommGroup H1_C_S] {zCover : H1_C_S}
    (V : VerticalDVRSchemeData.{u} C_Kv surfaceTorus horizDivA eval_z_Rv s c cMap dvr vHit U
      H1_R_S H1_J_S H1_R_A H1_J_A H1_C_S zCover)
    (c₁ c₂ : C_Kv vHit)
    (hdiff_int :
      surfaceTorus.intToLoc_S (horizDivA vHit) (eval_z_Rv vHit c₁ - eval_z_Rv vHit c₂) =
        surfaceTorus.loc_S (horizDivA vHit) (surfaceTorus.T_to_S (QuotientAddGroup.mk c)))
    (hA0 : surfaceTorus.S_to_A (surfaceTorus.T_to_S (QuotientAddGroup.mk c)) = 0) :
    ∃ z : surfaceTorus.torusU.H1_Rv_T s,
      surfaceTorus.torusU.intToLoc_T s z = surfaceTorus.torusU.loc_T s (QuotientAddGroup.mk c) := by
  let Hs := MulAction.stabilizer surfaceTorus.torusU.F (surfaceTorus.torusU.primeAbove s)
  -- Step 1: Horizontal integral lift at vHit + proved H¹(R_v, S) ↪ H¹(K_v, S) reduction identity
  rcases semiabelian_lift_integral_at surfaceTorus (horizDivA vHit) (QuotientAddGroup.mk c)
    ⟨eval_z_Rv vHit c₁ - eval_z_Rv vHit c₂, hdiff_int⟩ hA0 with ⟨b_Rv, hb_Rv⟩
  have hRv_eq : surfaceTorus.T_to_S_Rv (horizDivA vHit) b_Rv =
      eval_z_Rv vHit c₁ - eval_z_Rv vHit c₂ := by
    apply semiabelian_intToLoc_S_inj surfaceTorus (horizDivA vHit)
    rw [← surfaceTorus.T_to_S_int_compat (horizDivA vHit) b_Rv, hb_Rv,
      surfaceTorus.T_to_S_loc_compat (horizDivA vHit) (QuotientAddGroup.mk c), hdiff_int]
  have hJ_eq : V.T_to_S_J (QuotientAddGroup.mk U.eval_c) =
      V.pullbackJ (V.ptJOf c₁) (V.ptJOf_comm c₁) zCover -
      V.pullbackJ (V.ptJOf c₂) (V.ptJOf_comm c₂) zCover := by
    rw [← V.redToJ_T_compat b_Rv hb_Rv, hRv_eq, map_sub,
      V.redToJ_eval_compat c₁, V.redToJ_eval_compat c₂]
  -- Step 2: Extend both Frac(R)-points of 𝒞 to Spec dvr.R via proved valuative_extend_over_dvr
  obtain ⟨ptR₁, ⟨h1J, h1U⟩, _⟩ :=
    SurfaceSpreading.valuative_extend_over_dvr dvr cMap (V.ptJOf c₁) (V.ptJOf_comm c₁)
  obtain ⟨ptR₂, ⟨h2J, h2U⟩, _⟩ :=
    SurfaceSpreading.valuative_extend_over_dvr dvr cMap (V.ptJOf c₂) (V.ptJOf_comm c₂)
  have hpbJ_congr :
      ∀ {p₁ p₂ : Quiver.Hom (AlgebraicGeometry.Spec ↧(FractionRing dvr.R)) 𝒞}
        (hp : p₁ = p₂) (hc₁ : CategoryTheory.CategoryStruct.comp p₁ cMap = dvr.specFracToU)
        (hc₂ : CategoryTheory.CategoryStruct.comp p₂ cMap = dvr.specFracToU)
        (z : H1_C_S),
        V.pullbackJ p₁ hc₁ z = V.pullbackJ p₂ hc₂ z := by
    rintro p _ rfl _ _ _
    rfl
  let zR := V.pullbackR ptR₁ h1U zCover - V.pullbackR ptR₂ h2U zCover
  have hzR : V.intToLoc_RS zR = V.T_to_S_J (QuotientAddGroup.mk U.eval_c) := by
    dsimp only [zR]
    rw [map_sub, V.pullback_compat ptR₁ h1U zCover, V.pullback_compat ptR₂ h2U zCover,
      hpbJ_congr h1J _ (V.ptJOf_comm c₁) zCover,
      hpbJ_congr h2J _ (V.ptJOf_comm c₂) zCover, ← hJ_eq]
  -- Step 3: DVR torus lifting over dvr.R shows [eval_c] ∈ im(i_RJ_*), hence val_J_* [eval_c] = 0
  have hAzR : V.S_to_A_R zR = 0 := by
    apply V.intToLoc_RA_inj
    rw [map_zero, ← V.S_to_A_RJ_compat zR, hzR, V.S_to_A_T_zero_J]
  rcases V.exact_TSA_R zR hAzR with ⟨w₁, hw₁⟩
  have hdiff : V.T_to_S_J (QuotientAddGroup.mk U.eval_c - groupH1Map U.i_RJ U.i_RJ_eqv w₁) = 0 := by
    rw [map_sub, V.T_to_S_RJ_compat, hw₁, hzR, sub_self]
  rcases V.proper_connect_R _ hdiff with ⟨w₂, hw₂⟩
  have heval_int : groupH1Map U.i_RJ U.i_RJ_eqv (w₁ + w₂) = QuotientAddGroup.mk U.eval_c := by
    rw [map_add, hw₂]
    abel
  have hvalJ_zero : groupH1Map U.val_J U.val_J_eqv (QuotientAddGroup.mk U.eval_c) = 0 := by
    rw [← heval_int]
    refine QuotientAddGroup.induction_on (w₁ + w₂) fun d => ?_
    change (QuotientAddGroup.mk (cocycle1Map U.val_J U.val_J_eqv (cocycle1Map U.i_RJ U.i_RJ_eqv d)) :
      GroupH1 Hs surfaceTorus.torusU.M) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    refine ⟨0, fun h => ?_⟩
    change U.val_J (U.i_RJ (d.1 h)) = (h : surfaceTorus.torusU.F) • (0 : surfaceTorus.torusU.M) - 0
    rw [smul_zero, sub_zero]
    exact (U.exact_RJM (U.i_RJ (d.1 h))).2 ⟨d.1 h, rfl⟩
  -- Step 4: Shared-uniformizer factorization proves vertical valuation = val_J [eval_c] = 0
  have hval_eq :
      groupH1Map (surfaceTorus.torusU.val_Lw s) (surfaceTorus.torusU.val_Lw_eqv s)
        (surfaceTorus.torusU.loc_T s (QuotientAddGroup.mk c)) =
      groupH1Map U.val_J U.val_J_eqv (QuotientAddGroup.mk U.eval_c) := by
    change QuotientAddGroup.mk _ = QuotientAddGroup.mk _
    congr 1
    apply Subtype.ext
    funext h
    rcases U.cocycle_shared_unif h with ⟨u, n, hloc, heval⟩
    change surfaceTorus.torusU.val_Lw s (surfaceTorus.torusU.loc_ML s (c.1 (h : surfaceTorus.torusU.F))) =
      U.val_J (U.eval_c.1 h)
    rw [hloc, heval, map_add, map_add,
      (surfaceTorus.torusU.exact_RwLwM s (surfaceTorus.torusU.i_RwLw s (U.regToRw u))).2 ⟨U.regToRw u, rfl⟩,
      (U.exact_RJM (U.i_RJ (U.regToRhat u))).2 ⟨U.regToRhat u, rfl⟩,
      zero_add, zero_add, U.val_unifSplit_Lw n, U.val_unifSplit_J n]
  -- Step 5: Apply proved cohomological criterion for the equivariantly split valuation sequence
  rw [torus_local_integral_iff_val_zero surfaceTorus.torusU s, hval_eq, hvalJ_zero]

/-- Proof of **Proposition 4.3 (`hi:choices`)**. -/
theorem proof_prop_4_3_hi_choices (D : FiniteChoicesData.{u}) :
    { a : D.H1_K_S | ∀ v : D.Divisors, ∃ c : D.C_Kv v, D.loc v a = D.eval_z v c }.Finite := by
  let Sol : Set D.H1_K_S :=
    { a : D.H1_K_S | ∀ v : D.Divisors, ∃ c : D.C_Kv v, D.loc v a = D.eval_z v c }
  by_cases hdim2 : 2 ≤ D.dimU
  · -- Branch 1: dim U ≥ 2 -> apply Proposition 4.2 directly on U
    rcases D.higherDim hdim2 with ⟨HD, e, vD, projD, hint, hlocD⟩
    have hvals_fin : (Set.range (fun c : D.C_Kv vD => projD (D.eval_z vD c))).Finite :=
      Set.finite_range _
    have hfib_fin : ∀ y ∈ Set.range (fun c : D.C_Kv vD => projD (D.eval_z vD c)),
        { a : D.H1_K_S | a ∈ Sol ∧ HD.loc_S HD.divD (e a) = y }.Finite := by
      intro y _
      have hHD : { s : HD.H1_K_S | s ∈ HD.integralS ∧ HD.loc_S HD.divD s = y }.Finite :=
        prop_4_2_hi_special_at HD y
      exact hHD.preimage (e.injective.injOn) |>.subset fun a ⟨ha_sol, ha_y⟩ =>
        ⟨hint a ha_sol, ha_y⟩
    have hunion : (⋃ y ∈ Set.range (fun c : D.C_Kv vD => projD (D.eval_z vD c)),
        { a : D.H1_K_S | a ∈ Sol ∧ HD.loc_S HD.divD (e a) = y }).Finite :=
      hvals_fin.biUnion hfib_fin
    refine hunion.subset fun a ha => ?_
    rcases ha vD with ⟨c, hc⟩
    exact Set.mem_biUnion ⟨c, rfl⟩ ⟨ha, by rw [hlocD a, hc]⟩
  · -- Branch 2: dim U = 1 (hence trdeg_ℚ k ≥ 1) -> abelian quotient + surface spreading
    have hdim1 : D.dimU = 1 := by
      have hpos := D.hdimU_pos
      omega
    rcases D.curveCase hdim1 with
      ⟨abelianExt, abelianPt, hUA, v0, S_to_A, spA_vals, surfaceTorus, spread, eS,
       vH, T_to_S_vH, horizDivA, loc_horiz_compat, eval_z_Rv, VertPrimes, _hVertNE, vertDiv,
       hA_int_sp, hSA_compat, hT_vH_compat, hT_vH_ker, hDivCover, hLoc_horiz, hEval_int, hVert_DVR⟩
    have hsp_ker_fin : Finite abelianPt.sp_c.ker := proof_theorem_3_1_ab_point abelianPt
    have hA_img_fin : (S_to_A '' Sol).Finite := by
      have hspA_fin : (Set.range spA_vals).Finite := Set.finite_range spA_vals
      have hpre_U_fin : (abelianPt.sp_c ⁻¹' Set.range spA_vals).Finite :=
        finite_preimage_of_finite_ker abelianPt.sp_c hsp_ker_fin hspA_fin
      have himg_fin : (abelianExt.toGeneric '' (hUA.symm '' (abelianPt.sp_c ⁻¹' Set.range spA_vals))).Finite :=
        (hpre_U_fin.image hUA.symm).image abelianExt.toGeneric
      refine himg_fin.subset ?_
      rintro _ ⟨a, ha_sol, rfl⟩
      have h1 := hA_int_sp a ha_sol
      rcases (proof_lemma_3_3_ab_extend abelianExt (S_to_A a) h1.1).1 with ⟨u, hu, _⟩
      rcases h1.2 u hu with ⟨c, hc⟩
      refine ⟨u, ⟨hUA u, ⟨c, hc.symm⟩, AddEquiv.symm_apply_apply hUA u⟩, hu⟩
    have hker_vH_fin : Finite T_to_S_vH.ker := by
      have hconn_fin : Finite surfaceTorus.connect_AD.range := connect_AD_range_finite surfaceTorus
      let _ := hconn_fin
      exact Finite.of_injective
        (fun d : T_to_S_vH.ker => (⟨d.1, hT_vH_ker d.1 d.2⟩ : surfaceTorus.connect_AD.range))
        fun a b h => Subtype.ext (congrArg (fun z : surfaceTorus.connect_AD.range => z.1) h)
    let diffVals : Set (D.H1_Kv_S vH) :=
      Set.range fun p : D.C_Kv vH × D.C_Kv vH => D.eval_z vH p.1 - D.eval_z vH p.2
    have hdiff_fin : diffVals.Finite := Set.finite_range _
    have hlocT_fin : (T_to_S_vH ⁻¹' diffVals).Finite :=
      finite_preimage_of_finite_ker T_to_S_vH hker_vH_fin hdiff_fin
    have hT_ker_fin : Finite ((surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD)).comp
        surfaceTorus.torusU.integralSubgroup.subtype).ker :=
      prop_4_2_torus_finite_ker surfaceTorus
    have hT_pre_fin : (((surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD)).comp
        surfaceTorus.torusU.integralSubgroup.subtype) ⁻¹' (T_to_S_vH ⁻¹' diffVals)).Finite :=
      finite_preimage_of_finite_ker _ hT_ker_fin hlocT_fin
    have hfib_fin : ∀ x ∈ S_to_A '' Sol, { a : D.H1_K_S | a ∈ Sol ∧ S_to_A a = x }.Finite := by
      rintro _ ⟨a₀, ha₀_sol, rfl⟩
      let _ : Finite (((surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD)).comp
          surfaceTorus.torusU.integralSubgroup.subtype) ⁻¹' (T_to_S_vH ⁻¹' diffVals)) :=
        hT_pre_fin.to_subtype
      have hsub_fin : Finite { a : D.H1_K_S // a ∈ Sol ∧ S_to_A a = S_to_A a₀ } :=
        finite_subtype_of_exists_lift
          (fun t : (((surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD)).comp
              surfaceTorus.torusU.integralSubgroup.subtype) ⁻¹' (T_to_S_vH ⁻¹' diffVals)) =>
            eS.symm (surfaceTorus.T_to_S t.1.1) + a₀)
          fun a => by
            have hA_diff : S_to_A (a.1 - a₀) = 0 := by rw [map_sub, a.2.2, sub_self]
            have hA_surf : surfaceTorus.S_to_A (eS (a.1 - a₀)) = 0 := hSA_compat (a.1 - a₀) hA_diff
            rcases surfaceTorus.exact_TSA (eS (a.1 - a₀)) hA_surf with ⟨t, ht_eq⟩
            -- Prove t ∈ surfaceTorus.torusU.integralSubgroup using semiabelian_lift_integral_at
            -- on horizontal divisors and vertical_local_integral_of_dvr_test on vertical divisors
            have ht_int : t ∈ surfaceTorus.torusU.integralSubgroup := by
              intro w
              rcases hDivCover w with ⟨v, rfl⟩ | ⟨s, rfl⟩
              · rcases a.2.1 v with ⟨c₁, hc₁⟩
                rcases ha₀_sol v with ⟨c₂, hc₂⟩
                have hS_int_diff : ∃ z : surfaceTorus.H1_Rv_S (horizDivA v),
                    surfaceTorus.intToLoc_S (horizDivA v) z =
                      surfaceTorus.loc_S (horizDivA v) (surfaceTorus.T_to_S t) :=
                  ⟨eval_z_Rv v c₁ - eval_z_Rv v c₂, by
                    rw [map_sub, hEval_int v c₁, hEval_int v c₂, ← hc₁, ← hc₂,
                      hLoc_horiz v a.1, hLoc_horiz v a₀, ht_eq, map_sub, map_sub]⟩
                exact semiabelian_lift_integral_at surfaceTorus (horizDivA v) t
                  hS_int_diff (ht_eq.symm ▸ hA_surf)
              · rcases QuotientAddGroup.mk_surjective t with ⟨c, rfl⟩
                rcases hVert_DVR a.1 a₀ c a.2.1 ha₀_sol a.2.2 ht_eq s with
                  ⟨⟨_sPt, _y, _hy, dvr, vHit, U, V⟩⟩
                rcases a.2.1 vHit with ⟨c₁, hc₁⟩
                rcases ha₀_sol vHit with ⟨c₂, hc₂⟩
                have hdiff_int :
                    surfaceTorus.intToLoc_S (horizDivA vHit)
                        (eval_z_Rv vHit c₁ - eval_z_Rv vHit c₂) =
                      surfaceTorus.loc_S (horizDivA vHit)
                        (surfaceTorus.T_to_S (QuotientAddGroup.mk c)) := by
                  rw [map_sub, hEval_int vHit c₁, hEval_int vHit c₂, ← hc₁, ← hc₂,
                    hLoc_horiz vHit a.1, hLoc_horiz vHit a₀, ht_eq, map_sub, map_sub]
                exact vertical_local_integral_of_dvr_test dvr vHit U V c₁ c₂ hdiff_int (ht_eq.symm ▸ hA_surf)
            have ht_loc : surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD) t ∈
                T_to_S_vH ⁻¹' diffVals := by
              change T_to_S_vH (surfaceTorus.torusU.loc_T (surfaceTorus.divEquiv surfaceTorus.divD) t) ∈ diffVals
              rw [hT_vH_compat t, ht_eq, AddEquiv.symm_apply_apply, map_sub]
              rcases a.2.1 vH with ⟨c₁, hc₁⟩
              rcases ha₀_sol vH with ⟨c₂, hc₂⟩
              exact ⟨(c₁, c₂), by rw [hc₁, hc₂]⟩
            refine ⟨⟨⟨t, ht_int⟩, ht_loc⟩, ?_⟩
            rw [ht_eq, AddEquiv.symm_apply_apply]
            abel
      exact Set.finite_coe_iff.1 hsub_fin
    have hunion : (⋃ x ∈ S_to_A '' Sol, { a : D.H1_K_S | a ∈ Sol ∧ S_to_A a = x }).Finite :=
      hA_img_fin.biUnion hfib_fin
    exact hunion.subset fun a ha => Set.mem_biUnion ⟨a, ha, rfl⟩ ⟨ha, rfl⟩

/-! ## Finite Component Group Trivial-Sha & Proof of Theorem 4.4 (`hi:solvable`) -/

/-- If `decompSubgroup γ` acts transitively on `splitGroup γ` by left multiplication, then
`decompSubgroup γ = ⊤`, so a local fixed point is globally fixed and `γ = base_C`. -/
theorem finite_component_sha_trivial
    {H1_K_C : Type u} {base_C : H1_K_C}
    {Divisors : Type u} {H1_Kv_C : Divisors → Type u} {base_Kv_C : ∀ v, H1_Kv_C v}
    {loc_C : ∀ v, H1_K_C → H1_Kv_C v}
    (I : FiniteComponentShaInput.{u} H1_K_C base_C H1_Kv_C base_Kv_C loc_C)
    (γ : H1_K_C) (hγ : ∀ v, loc_C v γ = base_Kv_C v) :
    γ = base_C := by
  have htop : I.decompSubgroup γ = ⊤ := by
    ext g
    simp only [Subgroup.mem_top, iff_true]
    rcases I.fibre_transitive γ hγ 1 g with ⟨d, hd⟩
    rw [mul_one] at hd
    exact hd ▸ d.2
  rcases I.local_fixed_point γ hγ with ⟨s, hs⟩
  apply I.global_point_trivial γ
  refine ⟨s, fun g => ?_⟩
  have hg_mem : g ∈ I.decompSubgroup γ := htop.symm ▸ trivial
  exact hs ⟨g, hg_mem⟩

/-- Proof of **Theorem 4.4 (`hi:solvable`)**:
proves `Function.Injective G0_to_S` from twisted Chevalley exactness (`Subsingleton (U_twist β)`)
and proves the `c_v^* z` local evaluation condition from local exactness and supplied pushforward
compatibility `hpush_z`. -/
theorem proof_theorem_4_4_hi_solvable (D : SolvableGroupData.{u})
    (y : ∀ v : D.Divisors, D.H1_Kv_G v) :
    { x : D.H1_K_G | ∀ v : D.Divisors, D.loc_G v x = y v }.Finite := by
  by_cases hne : { x : D.H1_K_G | ∀ v : D.Divisors, D.loc_G v x = y v }.Nonempty
  · rcases hne with ⟨α, hα⟩
    rcases D.twistAt α with
      ⟨choices, H1_K_G0, H1_Kv_G0, H1_Kv_G_U, base_Kv_G_U, loc_G_U, loc_G0,
       H1_K_C, base_C, H1_Kv_C, base_Kv_C, loc_C, compSha,
       twist_equiv, to_C, to_C_Kv, G0_to_G, G0_to_G_Kv, connect_C_Kv,
       G0_to_S, G0_to_S_Kv, H1_K_S_twist, base_S_twist, twist_S, G0_to_S_twist,
       U_twist, hU_sub, twist_G0, U_to_G0,
       htw_loc, htoC_base, htoC_compat, hexact_G0GC,
       hG0G_compat, hexact_CG0G, hG0S_compat, hpush_z,
       htwS_base, htwS_compat, hexact_UGS⟩
    -- Step 1: Prove Function.Injective G0_to_S from twisted Chevalley exact sequence + trivial H¹(U_β)
    have hG0_inj : Function.Injective G0_to_S := by
      intro β₁ β₂ hEq
      have h1 : G0_to_S_twist β₁ (twist_G0 β₁ β₁) = base_S_twist β₁ := by
        rw [htwS_compat β₁ β₁, htwS_base β₁]
      have h2 : G0_to_S_twist β₁ (twist_G0 β₁ β₂) = base_S_twist β₁ := by
        rw [htwS_compat β₁ β₂, ← hEq, htwS_base β₁]
      rcases hexact_UGS β₁ (twist_G0 β₁ β₁) h1 with ⟨u₁, hu₁⟩
      rcases hexact_UGS β₁ (twist_G0 β₁ β₂) h2 with ⟨u₂, hu₂⟩
      have _ := hU_sub β₁
      have hu_eq : u₁ = u₂ := Subsingleton.elim u₁ u₂
      have htw_eq : twist_G0 β₁ β₁ = twist_G0 β₁ β₂ :=
        hu₁.symm.trans ((congrArg (U_to_G0 β₁) hu_eq).trans hu₂)
      exact (twist_G0 β₁).injective htw_eq
    have hS_fin : { a : choices.H1_K_S | ∀ v : choices.Divisors,
        ∃ c : choices.C_Kv v, choices.loc v a = choices.eval_z v c }.Finite :=
      proof_prop_4_3_hi_choices choices
    let SolS := { a : choices.H1_K_S | ∀ v : choices.Divisors,
        ∃ c : choices.C_Kv v, choices.loc v a = choices.eval_z v c }
    let _ : Finite SolS := hS_fin.to_subtype
    -- Step 2: Lift each fibre element to G° and prove G0_to_S z ∈ SolS
    have hlift_all : ∀ x : { x : D.H1_K_G // ∀ v : D.Divisors, D.loc_G v x = y v },
        ∃ z : H1_K_G0, G0_to_G z = twist_equiv x.1 ∧ G0_to_S z ∈ SolS := by
      intro x
      have hx_eq : ∀ v, D.loc_G v x.1 = D.loc_G v α := fun v => (x.2 v).trans (hα v).symm
      have hx_U : ∀ v : choices.Divisors, loc_G_U v (twist_equiv x.1) = base_Kv_G_U v :=
        htw_loc x.1 hx_eq
      have hC_loc : ∀ v : choices.Divisors, loc_C v (to_C (twist_equiv x.1)) = base_Kv_C v :=
        fun v => by rw [← htoC_compat v, hx_U v, htoC_base v]
      have hC_triv : to_C (twist_equiv x.1) = base_C :=
        finite_component_sha_trivial compSha (to_C (twist_equiv x.1)) hC_loc
      rcases hexact_G0GC (twist_equiv x.1) hC_triv with ⟨z, hz⟩
      refine ⟨z, hz, fun v => ?_⟩
      have hz_Kv : G0_to_G_Kv v (loc_G0 v z) = base_Kv_G_U v := by
        rw [hG0G_compat v z, hz, hx_U v]
      rcases hexact_CG0G v (loc_G0 v z) hz_Kv with ⟨c, hc⟩
      exact ⟨c, by rw [← hG0S_compat v z, ← hc, hpush_z v c]⟩
    have hfib_fin : Finite { x : D.H1_K_G // ∀ v : D.Divisors, D.loc_G v x = y v } := by
      refine Finite.of_injective
        (fun x : { x : D.H1_K_G // ∀ v : D.Divisors, D.loc_G v x = y v } =>
          (⟨G0_to_S (hlift_all x).choose, (hlift_all x).choose_spec.2⟩ : SolS))
        fun x₁ x₂ h => ?_
      have hS_eq : G0_to_S (hlift_all x₁).choose = G0_to_S (hlift_all x₂).choose :=
        congrArg Subtype.val h
      have hG0_eq : (hlift_all x₁).choose = (hlift_all x₂).choose := hG0_inj hS_eq
      have htw_eq : twist_equiv x₁.1 = twist_equiv x₂.1 := by
        rw [← (hlift_all x₁).choose_spec.1, ← (hlift_all x₂).choose_spec.1, hG0_eq]
      exact Subtype.ext (twist_equiv.injective htw_eq)
    exact Set.finite_coe_iff.1 hfib_fin
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne]
    exact Set.finite_empty

/-! ## Proof of Theorem 1.1 (`main`) -/

/-- Auxiliary: `DirectSum ℕ (fun _ => ZMod m)` is infinite whenever `1 < m`. -/
theorem directSum_nat_zmod_infinite {m : ℕ} (hm : 1 < m) :
    Infinite (DirectSum ℕ (fun _ => ZMod m)) := by
  have _ : NeZero m := ⟨by omega⟩
  have _ : Fact (1 < m) := ⟨hm⟩
  have h1_ne : (1 : ZMod m) ≠ 0 := by
    intro h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  refine Infinite.of_injective (fun n : ℕ => DirectSum.of (fun _ : ℕ => ZMod m) n (1 : ZMod m)) ?_
  intro a b hab
  have heval := congrFun (congrArg DFunLike.coe hab) a
  by_contra hne
  rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ hne] at heval
  exact h1_ne heval

/-- Proof of **Theorem 1.1 (`main`)**:
`(i) ↔ (ii) ↔ (iii)`, and whenever `(i)` fails, for every `m > 1` constructs the regular
`(ℤ/m)⁴`-cover via Proposition 2.4 and proves `Sha_C(T) ↪* Sha_X(T)` by place monotonicity
along `placeEmbed` on abstract `MainVarietyContext`. -/
theorem proof_theorem_1_1_main (X : MainVarietyContext.{u}) :
    (X.CondI ↔ X.CondII) ∧ (X.CondII ↔ X.CondIII) ∧
    (¬ X.CondI → ∀ m : ℕ, 1 < m →
      ∃ (T : X.AbelianNormTorus)
        (f : DirectSum ℕ (fun _ => ZMod m) →+
          Additive { x : X.solvH1 (X.torusAsSolvable T) //
            ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
              X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }),
        Function.Injective f) := by
  have hI_II : X.CondI → X.CondII := by
    intro hI G y
    rcases X.solvableDataOfTrdeg hI G with ⟨D, eH, eD, eL, hcompat⟩
    let y' : ∀ w : D.Divisors, D.H1_Kv_G w := fun w =>
      (eD.apply_symm_apply w) ▸ eL (eD.symm w) (y (eD.symm w))
    have hD_fin : { z : D.H1_K_G | ∀ w : D.Divisors, D.loc_G w z = y' w }.Finite :=
      proof_theorem_4_4_hi_solvable D y'
    refine (hD_fin.preimage (eH.injective.injOn)).subset fun x hx w => ?_
    change D.loc_G w (eH x) = (eD.apply_symm_apply w) ▸ eL (eD.symm w) (y (eD.symm w))
    have h1 : D.loc_G (eD (eD.symm w)) (eH x) = eL (eD.symm w) (y (eD.symm w)) :=
      (hcompat (eD.symm w) x).symm.trans (congrArg (eL (eD.symm w)) (hx (eD.symm w)))
    have htr : ∀ {w1 w2 : D.Divisors} (he : w1 = w2) (z : D.H1_Kv_G w1),
        D.loc_G w1 (eH x) = z → D.loc_G w2 (eH x) = he ▸ z := by
      rintro w1 _ rfl z hz
      exact hz
    exact htr (eD.apply_symm_apply w) _ h1
  have hII_III : X.CondII → X.CondIII := fun hII T =>
    hII (X.torusAsSolvable T)
      (fun v => X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)))
  -- Step 3: ¬(i) → construct Sha_C(T) ↪* Sha_X(T) by place monotonicity X^{(1)} ⊆ C^{(1)}
  have hnotI_dirsum : ¬ X.CondI → ∀ m : ℕ, 1 < m →
      ∃ (T : X.AbelianNormTorus)
        (f : DirectSum ℕ (fun _ => ZMod m) →+
          Additive { x : X.solvH1 (X.torusAsSolvable T) //
            ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
              X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }),
        Function.Injective f := by
    intro hnotI m hm
    have htrdeg0 : X.trdeg_k = 0 := by
      have hlt : X.trdeg_k + X.dimX < 2 := Nat.lt_of_not_ge hnotI
      have hpos := X.hdimX_pos
      omega
    have hdim1 : X.dimX = 1 := by
      have hlt : X.trdeg_k + X.dimX < 2 := Nat.lt_of_not_ge hnotI
      have hpos := X.hdimX_pos
      omega
    rcases X.curveCompletion htrdeg0 hdim1 m hm with ⟨C, placeEmbed, hRealize⟩
    rcases proof_prop_2_4_norm_curve_pullback C with
      ⟨L₀, _, _, _, _, hGal₀, hReg₀, _, ⟨φ, hφ_inj⟩⟩
    rcases hRealize L₀ hGal₀ hReg₀ with ⟨T, eH, eLoc, hLocCompat⟩
    let pb := C.pullbackCover L₀ hGal₀ hReg₀
    -- Place monotonicity: Sha_C(T) ⊆ Sha_X(T) via ambient MulEquiv eH
    have hMem : ∀ x : shaSubgroup pb.placeData,
        ∀ v : X.solvDiv, X.solvLoc (X.torusAsSolvable T) v (eH x.1) =
          X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) := fun x v => by
      rw [hLocCompat v x.1, X.torusBase_one T, X.torusLoc_one T v]
      have hx_triv : torusLocalizationHom pb.placeData x.1 = 1 := x.2
      rw [hx_triv]
      exact map_one (eLoc v)
    let ShaX := { x : X.solvH1 (X.torusAsSolvable T) //
      ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
        X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }
    let embedSha : shaSubgroup pb.placeData →* ShaX :=
      { toFun := fun x => ⟨eH x.1, hMem x⟩
        map_one' := Subtype.ext (map_one eH)
        map_mul' := fun x y => Subtype.ext (map_mul eH x.1 y.1) }
    have hembed_inj : Function.Injective embedSha := fun x y h =>
      Subtype.ext (eH.injective (congrArg Subtype.val h))
    let embedAdd : Additive (shaSubgroup pb.placeData) →+
        Additive { x : X.solvH1 (X.torusAsSolvable T) //
          ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
            X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) } :=
      MonoidHom.toAdditive embedSha
    refine ⟨T, embedAdd.comp φ, ?_⟩
    intro a b hab
    exact hφ_inj (Additive.toMul.injective (hembed_inj (Additive.ofMul.injective hab)))
  have hIII_I : X.CondIII → X.CondI := by
    intro hIII
    by_contra hnotI
    rcases hnotI_dirsum hnotI 2 (by decide) with ⟨T, f, hf_inj⟩
    have hfin : { x : X.solvH1 (X.torusAsSolvable T) |
        ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
          X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }.Finite :=
      hIII T
    have _ : Finite (Additive { x : X.solvH1 (X.torusAsSolvable T) //
        ∀ v, X.solvLoc (X.torusAsSolvable T) v x =
          X.solvLoc (X.torusAsSolvable T) v (X.solvBase (X.torusAsSolvable T)) }) :=
      hfin.to_subtype
    have hds_fin : Finite (DirectSum ℕ (fun _ => ZMod 2)) := Finite.of_injective f hf_inj
    have hds_inf : Infinite (DirectSum ℕ (fun _ => ZMod 2)) :=
      directSum_nat_zmod_infinite (by decide)
    exact not_finite (DirectSum ℕ (fun _ => ZMod 2))
  exact ⟨⟨hI_II, fun hII => hIII_I (hII_III hII)⟩, ⟨hII_III, fun hIII => hI_II (hIII_I hIII)⟩,
    hnotI_dirsum⟩

end DiscreteSelmer.Proofs
