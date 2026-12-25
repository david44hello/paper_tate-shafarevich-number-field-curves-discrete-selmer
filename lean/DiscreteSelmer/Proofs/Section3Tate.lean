/-
Copyright 2026 Dave Goel.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at http://www.apache.org/licenses/LICENSE-2.0
-/
module

public import DiscreteSelmer.Proofs.Section3Abelian
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

namespace DiscreteSelmer.Proofs

universe u

/-!
# Section 3 Tate-Module Proofs (`Corollary 3.4` and the Discrete Selmer Conjecture)

Proves:
* Prime-part factorization `M = k * r` relative to any set of primes `PSet`;
* `T^Σ H = 0` for any finite abelian group `H`;
* Exactness of `Σ`-completion on kernels of homomorphisms between finitely generated
  abelian groups (via the elementary torsion-exponent Artin–Rees lemma);
* **Corollary 3.4 (`ab:tate`)** (kernel identification and simultaneous injectivity at
  Hilbert-irreducibility points);
* **Discrete Selmer Conjecture (`[ST]`, Conjecture 3.8)**.
-/

/-! ## Prime-Part Factorization and Vanishing of `T^Σ H` for Finite `H` -/

/-- Every positive integer `M > 0` factors as `M = k * r` where all prime factors of `k`
lie in `PSet` and no prime factor of `r` lies in `PSet`. -/
theorem exists_sigma_part (PSet : Set ℕ) :
    ∀ M : ℕ, 0 < M →
      ∃ k r : ℕ, M = k * r ∧ 0 < k ∧ 0 < r ∧
        (∀ p : ℕ, p.Prime → p ∣ k → p ∈ PSet) ∧
        (∀ p : ℕ, p.Prime → p ∣ r → p ∉ PSet) := by
  intro M
  induction M using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1
      refine ⟨1, 1, rfl, Nat.one_pos, Nat.one_pos, ?_, ?_⟩
      · intro p hp hdvd; exact (hp.not_dvd_one hdvd).elim
      · intro p hp hdvd; exact (hp.not_dvd_one hdvd).elim
    · have hgt1 : 1 < n := by omega
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      rcases hpdvd with ⟨m, hm⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < n := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      rcases ih m hm_lt hm_pos with ⟨k, r, hmr, hk_pos, hr_pos, hk_mem, hr_not⟩
      by_cases hpS : p ∈ PSet
      · refine ⟨p * k, r, by rw [hm, hmr, mul_assoc], Nat.mul_pos hp.pos hk_pos, hr_pos, ?_, hr_not⟩
        intro q hq hqdvd
        rcases hq.dvd_mul.1 hqdvd with hqp | hqk
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqp]
          exact hpS
        · exact hk_mem q hq hqk
      · refine ⟨k, p * r, by rw [hm, hmr]; ring, hk_pos, Nat.mul_pos hp.pos hr_pos, hk_mem, ?_⟩
        intro q hq hqdvd
        rcases hq.dvd_mul.1 hqdvd with hqp | hqr
        · rw [(Nat.prime_dvd_prime_iff_eq hq hp).1 hqp]
          exact hpS
        · exact hr_not q hq hqr

/-- Coprimality of a `PSet`-number and a `PSet`-free number. -/
theorem coprime_of_sigma_disjoint {PSet : Set ℕ} {a b : ℕ}
    (ha : ∀ p : ℕ, p.Prime → p ∣ a → p ∈ PSet)
    (hb : ∀ p : ℕ, p.Prime → p ∣ b → p ∉ PSet) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  have hg_pos : 0 < Nat.gcd a b := by
    by_contra h0
    have hg0 : Nat.gcd a b = 0 := by omega
    have ha0 : a = 0 := (Nat.gcd_eq_zero_iff.1 hg0).1
    have hb0 : b = 0 := (Nat.gcd_eq_zero_iff.1 hg0).2
    have h2 : (2 : ℕ).Prime := Nat.prime_two
    exact hb 2 h2 (hb0 ▸ dvd_zero 2) (ha 2 h2 (ha0 ▸ dvd_zero 2))
  let p := (Nat.gcd a b).minFac
  have hp : p.Prime := Nat.minFac_prime hne
  have hpg : p ∣ Nat.gcd a b := Nat.minFac_dvd _
  exact hb p hp (dvd_trans hpg (Nat.gcd_dvd_right a b))
    (ha p hp (dvd_trans hpg (Nat.gcd_dvd_left a b)))

/-- If `H` is a finite abelian group, then its `Σ`-Tate module `T^Σ H` is trivial (`Subsingleton`). -/
theorem tateModule_subsingleton_of_finite (PSet : Set ℕ) {H : Type u} [AddCommGroup H]
    [Finite H] : Subsingleton (TateModuleOfTorsion PSet H) := by
  have hM_pos : 0 < Nat.card H := Nat.card_pos
  rcases exists_sigma_part PSet (Nat.card H) hM_pos with ⟨k, r, hkr, hk_pos, _, hk_mem, hr_not⟩
  refine ⟨fun f g => ?_⟩
  have hzero : ∀ h : TateModuleOfTorsion PSet H, h = 0 := by
    intro h
    apply Subtype.ext
    funext n
    apply Subtype.ext
    have hkn_mem : ∀ p : ℕ, p.Prime → p ∣ k * n.1 → p ∈ PSet := fun p hp hpdvd =>
      (hp.dvd_mul.1 hpdvd).elim (hk_mem p hp) (n.2.2 p hp)
    let kn : SigmaNat PSet := ⟨k * n.1, Nat.mul_pos hk_pos n.2.1, hkn_mem⟩
    have hdvd : n.1 ∣ kn.1 := dvd_mul_left n.1 k
    have hcomp := congrArg Subtype.val (h.2 n kn hdvd)
    change (k * n.1 / n.1) • (h.1 kn).1 = (h.1 n).1 at hcomp
    rw [Nat.mul_div_cancel k n.2.1] at hcomp
    rw [← hcomp]
    let x : H := (h.1 kn).1
    have hx1 : (k * n.1) • x = 0 := (h.1 kn).2
    have hx2 : (k * r) • x = 0 := by
      rw [← hkr]
      exact natCard_nsmul_eq_zero x
    have hord1 : addOrderOf x ∣ k * n.1 := addOrderOf_dvd_iff_nsmul_eq_zero.2 hx1
    have hord2 : addOrderOf x ∣ k * r := addOrderOf_dvd_iff_nsmul_eq_zero.2 hx2
    have hord_gcd : addOrderOf x ∣ Nat.gcd (k * n.1) (k * r) := Nat.dvd_gcd hord1 hord2
    have hcop : Nat.Coprime n.1 r := coprime_of_sigma_disjoint n.2.2 hr_not
    have hgcd_eq : Nat.gcd (k * n.1) (k * r) = k := by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one]
    rw [hgcd_eq] at hord_gcd
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 hord_gcd
  rw [hzero f, hzero g]

/-! ## Elementary Artin–Rees Lemma for `Σ`-Completions of Finitely Generated Abelian Groups -/

/-- Elementary Artin–Rees for a subgroup `S ≤ M` of a finitely generated abelian group `M`:
there exists a `PSet`-number `k` such that for every `n : SigmaNat PSet`,
`S ∩ (k * n) M ⊆ n S`. -/
theorem artin_rees_sigma_subgroup (PSet : Set ℕ) {M : Type u} [AddCommGroup M] [AddGroup.FG M]
    (S : AddSubgroup M) :
    ∃ k : SigmaNat PSet, ∀ (n : SigmaNat PSet) (x : M) (hx : x ∈ S),
      x ∈ nsmulSubgroup M (k.1 * n.1) →
      (⟨x, hx⟩ : S) ∈ nsmulSubgroup S n.1 := by
  -- M ⧸ S is finitely generated, so its torsion has a finite exponent C > 0
  have hQ_fg : AddGroup.FG (M ⧸ S) :=
    AddGroup.fg_of_surjective (QuotientAddGroup.mk'_surjective S)
  rcases exists_pos_exponent_torsion_of_fg (L := M ⧸ S) with ⟨C, hC_pos, hC_kill⟩
  rcases exists_sigma_part PSet C hC_pos with ⟨k, r, hkr, hk_pos, _, hk_mem, hr_not⟩
  refine ⟨⟨k, hk_pos, hk_mem⟩, fun n x hx ⟨m, hm⟩ => ?_⟩
  let q : M ⧸ S := QuotientAddGroup.mk m
  have hq_kn : (k * n.1) • q = 0 := by
    change QuotientAddGroup.mk ((k * n.1) • m) = 0
    rw [hm]
    exact (QuotientAddGroup.eq_zero_iff _).2 hx
  have hq_C : (k * r) • q = 0 := by
    rw [← hkr]
    exact hC_kill q ⟨k * n.1, Nat.mul_pos hk_pos n.2.1, hq_kn⟩
  have hord1 : addOrderOf q ∣ k * n.1 := addOrderOf_dvd_iff_nsmul_eq_zero.2 hq_kn
  have hord2 : addOrderOf q ∣ k * r := addOrderOf_dvd_iff_nsmul_eq_zero.2 hq_C
  have hord_gcd : addOrderOf q ∣ Nat.gcd (k * n.1) (k * r) := Nat.dvd_gcd hord1 hord2
  have hcop : Nat.Coprime n.1 r := coprime_of_sigma_disjoint n.2.2 hr_not
  rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hord_gcd
  have hkq0 : k • q = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hord_gcd
  have hkm_mem : k • m ∈ S := (QuotientAddGroup.eq_zero_iff _).1 hkq0
  refine ⟨⟨k • m, hkm_mem⟩, ?_⟩
  apply Subtype.ext
  change n.1 • (k • m) = x
  rw [← mul_nsmul', mul_comm n.1 k, hm]

/-- Product of two `SigmaNat PSet` elements (transparent `abbrev` so `(mulSigma a b).1 = a.1 * b.1`). -/
abbrev mulSigma {PSet : Set ℕ} (a b : SigmaNat PSet) : SigmaNat PSet :=
  ⟨a.1 * b.1, Nat.mul_pos a.2.1 b.2.1, fun p hp hdvd =>
    (hp.dvd_mul.1 hdvd).elim (a.2.2 p hp) (b.2.2 p hp)⟩

/-- Exactness of `Σ`-completion on kernels: for finitely generated abelian groups `M, N`
and `φ : M →+ N`, `ker(M^{\wedge, Σ} → N^{\wedge, Σ}) ≃+ (ker φ)^{\wedge, Σ}`. -/
theorem sigmaCompletion_ker_equiv (PSet : Set ℕ) {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] [AddGroup.FG M] [AddGroup.FG N]
    (φ : M →+ N) :
    Nonempty ((sigmaCompletionMap PSet φ).ker ≃+ SigmaCompletion PSet φ.ker) := by
  let ι_raw : SigmaCompletion PSet φ.ker →+ SigmaCompletion PSet M :=
    sigmaCompletionMap PSet φ.ker.subtype
  have hι_mem : ∀ f : SigmaCompletion PSet φ.ker,
      ι_raw f ∈ (sigmaCompletionMap PSet φ).ker := by
    intro f
    change sigmaCompletionMap PSet φ (ι_raw f) = 0
    apply Subtype.ext
    funext n
    change QuotientAddGroup.map _ _ φ _ (QuotientAddGroup.map _ _ φ.ker.subtype _ (f.1 n)) = 0
    refine QuotientAddGroup.induction_on (f.1 n) fun x => ?_
    change QuotientAddGroup.mk (φ x.1) = 0
    rw [x.2]
    rfl
  let ι : SigmaCompletion PSet φ.ker →+ (sigmaCompletionMap PSet φ).ker :=
    { toFun := fun f => ⟨ι_raw f, hι_mem f⟩
      map_zero' := Subtype.ext (map_zero ι_raw)
      map_add' := fun f g => Subtype.ext (map_add ι_raw f g) }
  rcases artin_rees_sigma_subgroup PSet φ.ker with ⟨k₁, hk₁⟩
  rcases artin_rees_sigma_subgroup PSet φ.range with ⟨k₂, hk₂⟩
  -- Injectivity of ι
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    funext n
    have hcomp := f.2 n (mulSigma k₁ n) (dvd_mul_left n.1 k₁.1)
    have hfn' : ι_raw f = 0 := congrArg Subtype.val hf
    have hzero_kn : (ι_raw f).1 (mulSigma k₁ n) = 0 := congrFun (congrArg Subtype.val hfn') (mulSigma k₁ n)
    rw [← hcomp]
    have hfn_kn : ∀ q : φ.ker ⧸ nsmulSubgroup φ.ker (mulSigma k₁ n).1,
        QuotientAddGroup.map (nsmulSubgroup φ.ker (mulSigma k₁ n).1)
          (nsmulSubgroup M (mulSigma k₁ n).1) φ.ker.subtype
          (fun _ ⟨y, hy⟩ => ⟨φ.ker.subtype y, (map_nsmul φ.ker.subtype (mulSigma k₁ n).1 y).symm.trans
            (congrArg φ.ker.subtype hy)⟩) q = 0 →
        modTransition φ.ker (dvd_mul_left n.1 k₁.1) q = 0 := by
      intro q hq
      refine QuotientAddGroup.induction_on q (fun x => ?_) hq
      intro hx
      change (QuotientAddGroup.mk x : φ.ker ⧸ nsmulSubgroup φ.ker n.1) = 0
      exact (QuotientAddGroup.eq_zero_iff _).2
        (hk₁ n x.1 x.2 ((QuotientAddGroup.eq_zero_iff _).1 hx))
    exact hfn_kn (f.1 (mulSigma k₁ n)) hzero_kn
  -- Surjectivity of ι
  have hι_surj : Function.Surjective ι := by
    intro ⟨g, hg⟩
    have hφm_all : ∀ n : SigmaNat PSet,
        φ (Quotient.out (g.1 (mulSigma k₂ (mulSigma k₁ n)))) ∈
          nsmulSubgroup N (mulSigma k₂ (mulSigma k₁ n)).1 := by
      intro n
      let m := Quotient.out (g.1 (mulSigma k₂ (mulSigma k₁ n)))
      have hg2 : (sigmaCompletionMap PSet φ g).1 (mulSigma k₂ (mulSigma k₁ n)) = 0 :=
        congrFun (congrArg Subtype.val hg) (mulSigma k₂ (mulSigma k₁ n))
      have hmk : QuotientAddGroup.mk m = g.1 (mulSigma k₂ (mulSigma k₁ n)) :=
        Quotient.out_eq (g.1 (mulSigma k₂ (mulSigma k₁ n)))
      have hmap : QuotientAddGroup.mk (φ m) =
          (sigmaCompletionMap PSet φ g).1 (mulSigma k₂ (mulSigma k₁ n)) := by
        change QuotientAddGroup.map (nsmulSubgroup M (mulSigma k₂ (mulSigma k₁ n)).1)
          (nsmulSubgroup N (mulSigma k₂ (mulSigma k₁ n)).1) φ
          (fun _ ⟨y, hy⟩ => ⟨φ y, (map_nsmul φ _ y).symm.trans (congrArg φ hy)⟩)
          (QuotientAddGroup.mk m) = _
        rw [hmk]; rfl
      rw [hg2] at hmap
      exact (QuotientAddGroup.eq_zero_iff _).1 hmap
    let liftM0 : ∀ n : SigmaNat PSet, M := fun n =>
      let m := Quotient.out (g.1 (mulSigma k₂ (mulSigma k₁ n)))
      let hrange_div := hk₂ (mulSigma k₁ n) (φ m) ⟨m, rfl⟩ (hφm_all n)
      hrange_div.choose.2.choose
    let liftK : ∀ n : SigmaNat PSet, φ.ker := fun n =>
      let m := Quotient.out (g.1 (mulSigma k₂ (mulSigma k₁ n)))
      ⟨m - (mulSigma k₁ n).1 • liftM0 n, by
        change φ (m - (mulSigma k₁ n).1 • liftM0 n) = 0
        rw [map_sub, map_nsmul]
        have hrange_div := hk₂ (mulSigma k₁ n) (φ m) ⟨m, rfl⟩ (hφm_all n)
        have hm₀ : φ (liftM0 n) = hrange_div.choose.1 := hrange_div.choose.2.choose_spec
        have hw : (mulSigma k₁ n).1 • hrange_div.choose.1 = φ m :=
          congrArg Subtype.val hrange_div.choose_spec
        rw [hm₀, hw, sub_self]⟩
    have hlift_mod : ∀ (n : SigmaNat PSet),
        (QuotientAddGroup.mk (liftK n).1 : M ⧸ nsmulSubgroup M (mulSigma k₁ n).1) =
          g.1 (mulSigma k₁ n) := by
      intro n
      let m := Quotient.out (g.1 (mulSigma k₂ (mulSigma k₁ n)))
      have hcomp : modTransition M (dvd_mul_left (mulSigma k₁ n).1 k₂.1)
          (g.1 (mulSigma k₂ (mulSigma k₁ n))) = g.1 (mulSigma k₁ n) :=
        g.2 (mulSigma k₁ n) (mulSigma k₂ (mulSigma k₁ n)) (dvd_mul_left (mulSigma k₁ n).1 k₂.1)
      have hm_eq : (QuotientAddGroup.mk m : M ⧸ nsmulSubgroup M (mulSigma k₁ n).1) =
          g.1 (mulSigma k₁ n) := by
        rw [← hcomp]
        have hmk : QuotientAddGroup.mk m = g.1 (mulSigma k₂ (mulSigma k₁ n)) :=
          Quotient.out_eq (g.1 (mulSigma k₂ (mulSigma k₁ n)))
        rw [← hmk]
        rfl
      rw [← hm_eq]
      symm
      rw [QuotientAddGroup.eq]
      refine ⟨-(liftM0 n), ?_⟩
      change (mulSigma k₁ n).1 • (-(liftM0 n)) = -m + (m - (mulSigma k₁ n).1 • liftM0 n)
      rw [smul_neg]
      abel
    have hcompat : ∀ (a b : SigmaNat PSet) (hab : a.1 ∣ b.1),
        modTransition φ.ker hab (QuotientAddGroup.mk (liftK b)) =
          QuotientAddGroup.mk (liftK a) := by
      intro a b hab
      change (QuotientAddGroup.mk (liftK b) : φ.ker ⧸ nsmulSubgroup φ.ker a.1) =
        QuotientAddGroup.mk (liftK a)
      rw [QuotientAddGroup.eq]
      have hdiff_M : (liftK a).1 - (liftK b).1 ∈ nsmulSubgroup M (mulSigma k₁ a).1 := by
        have ha_eq := hlift_mod a
        have hb_eq := hlift_mod b
        have hka_kb : (mulSigma k₁ a).1 ∣ (mulSigma k₁ b).1 := Nat.mul_dvd_mul_left k₁.1 hab
        have hcomp := g.2 (mulSigma k₁ a) (mulSigma k₁ b) hka_kb
        have hb_mod : (QuotientAddGroup.mk (liftK b).1 : M ⧸ nsmulSubgroup M (mulSigma k₁ a).1) =
            g.1 (mulSigma k₁ a) := by
          rw [← hcomp, ← hb_eq]
          rfl
        have heq_q : (QuotientAddGroup.mk (liftK b).1 : M ⧸ nsmulSubgroup M (mulSigma k₁ a).1) =
            QuotientAddGroup.mk (liftK a).1 := hb_mod.trans ha_eq.symm
        have hmem : -(liftK b).1 + (liftK a).1 ∈ nsmulSubgroup M (mulSigma k₁ a).1 :=
          (QuotientAddGroup.eq).1 heq_q
        have hcomm : -(liftK b).1 + (liftK a).1 = (liftK a).1 - (liftK b).1 := by abel
        exact hcomm ▸ hmem
      have hmem_K : -(liftK b) + liftK a ∈ nsmulSubgroup φ.ker a.1 := by
        have h := hk₁ a ((liftK a).1 - (liftK b).1) (φ.ker.sub_mem (liftK a).2 (liftK b).2) hdiff_M
        have heq : (⟨(liftK a).1 - (liftK b).1, φ.ker.sub_mem (liftK a).2 (liftK b).2⟩ : φ.ker) =
            -(liftK b) + liftK a := by
          apply Subtype.ext
          change (liftK a).1 - (liftK b).1 = -(liftK b).1 + (liftK a).1
          abel
        exact heq ▸ h
      exact hmem_K
    refine ⟨⟨fun n => QuotientAddGroup.mk (liftK n), hcompat⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext n
    change (QuotientAddGroup.mk (liftK n).1 : M ⧸ nsmulSubgroup M n.1) = g.1 n
    have hcomp := g.2 n (mulSigma k₁ n) (dvd_mul_left n.1 k₁.1)
    rw [← hcomp, ← hlift_mod n]
    rfl
  exact ⟨(AddEquiv.ofBijective ι ⟨hι_inj, hι_surj⟩).symm⟩

/-! ## Proof of Corollary 3.4 (`ab:tate`) and Discrete Selmer Conjecture -/

/-- Proof of **Corollary 3.4 (`ab:tate`), Part 1**: additive-group isomorphism between the
kernel of specialization `D.spLim : D.sysU.Lim →+ D.sysc.Lim` on the supplied inverse systems
and `SigmaCompletion PSet D.sp_pts.ker`. -/
theorem proof_corollary_3_4_ab_tate_kernel
    {PSet : Set ℕ} (_hPSet : PSet.Nonempty) (_hPrimes : ∀ p ∈ PSet, p.Prime)
    (D : TateSpecializationData.{u} PSet) :
    Nonempty (D.spLim.ker ≃+ SigmaCompletion PSet D.sp_pts.ker) := by
  -- Step 1: Kummer embedding j : SigmaCompletion PSet D.A_K →+ D.sysU.Lim
  let jU : SigmaCompletion PSet D.A_K →+ D.sysU.Lim :=
    { toFun := fun f => ⟨fun n => D.kumU_in n (f.1 n), fun m n hmn =>
        (D.kumU_in_compat m n hmn (f.1 n)).trans (congrArg (D.kumU_in m) (f.2 m n hmn))⟩
      map_zero' := Subtype.ext (funext fun n => map_zero (D.kumU_in n))
      map_add' := fun f g => Subtype.ext (funext fun n => map_add (D.kumU_in n) _ _) }
  have hjU_inj : Function.Injective jU := by
    intro f g h
    apply Subtype.ext
    funext n
    exact D.kumU_in_inj n (congrFun (congrArg Subtype.val h) n)
  -- Step 2: By Theorem 3.1, ker(sp_c) is finite, so T^Σ(ker(sp_c)) = 0
  have hker_fin : Finite D.pointData.sp_c.ker := proof_theorem_3_1_ab_point D.pointData
  have hTate_sub : Subsingleton (TateModuleOfTorsion PSet D.pointData.sp_c.ker) :=
    tateModule_subsingleton_of_finite PSet
  -- Step 3: Show jU maps (sigmaCompletionMap PSet D.sp_pts).ker bijectively onto D.spLim.ker
  have hjU_compat : ∀ f : SigmaCompletion PSet D.A_K,
      D.spLim (jU f) = 0 ↔ f ∈ (sigmaCompletionMap PSet D.sp_pts).ker := by
    intro f
    constructor
    · intro hf
      apply Subtype.ext
      funext n
      have hn : D.sp_sys n.1 (D.kumU_in n (f.1 n)) = 0 :=
        congrFun (congrArg Subtype.val hf) n
      apply D.kumc_in_inj n
      change D.kumc_in n ((sigmaCompletionMap PSet D.sp_pts f).1 n) = D.kumc_in n 0
      rw [map_zero]
      have hcomm : D.kumc_in n ((sigmaCompletionMap PSet D.sp_pts f).1 n) =
          D.sp_sys n.1 (D.kumU_in n (f.1 n)) := by
        change D.kumc_in n (QuotientAddGroup.map (nsmulSubgroup D.A_K n.1)
            (nsmulSubgroup D.pointData.Ac_kc n.1) D.sp_pts
            (fun _ ⟨y, hy⟩ => ⟨D.sp_pts y, (map_nsmul D.sp_pts n.1 y).symm.trans
              (congrArg D.sp_pts hy)⟩) (f.1 n)) =
          D.sp_sys n.1 (D.kumU_in n (f.1 n))
        refine QuotientAddGroup.induction_on (f.1 n) fun a => (D.sp_kum_in_compat n a).symm
      exact hcomm.trans hn
    · intro hf
      apply Subtype.ext
      funext n
      have hn : (sigmaCompletionMap PSet D.sp_pts f).1 n = 0 :=
        congrFun (congrArg Subtype.val hf) n
      have hcomm : D.sp_sys n.1 (D.kumU_in n (f.1 n)) =
          D.kumc_in n ((sigmaCompletionMap PSet D.sp_pts f).1 n) := by
        change D.sp_sys n.1 (D.kumU_in n (f.1 n)) =
          D.kumc_in n (QuotientAddGroup.map (nsmulSubgroup D.A_K n.1)
            (nsmulSubgroup D.pointData.Ac_kc n.1) D.sp_pts
            (fun _ ⟨y, hy⟩ => ⟨D.sp_pts y, (map_nsmul D.sp_pts n.1 y).symm.trans
              (congrArg D.sp_pts hy)⟩) (f.1 n))
        refine QuotientAddGroup.induction_on (f.1 n) fun a => D.sp_kum_in_compat n a
      rw [show (D.spLim (jU f)).1 n = D.sp_sys n.1 (D.kumU_in n (f.1 n)) from rfl, hcomm]
      exact (congrArg (D.kumc_in n) hn).trans (map_zero (D.kumc_in n))
  let e1 : (sigmaCompletionMap PSet D.sp_pts).ker →+ D.spLim.ker :=
    { toFun := fun f => ⟨jU f.1, (hjU_compat f.1).2 f.2⟩
      map_zero' := Subtype.ext (map_zero jU)
      map_add' := fun f g => Subtype.ext (map_add jU f.1 g.1) }
  have he1_inj : Function.Injective e1 := fun f g h =>
    Subtype.ext (hjU_inj (congrArg Subtype.val h))
  have he1_surj : Function.Surjective e1 := by
    intro ⟨x, hx⟩
    -- Project x to T^Σ(H¹(U, 𝒜)); since D.spLim x = 0, every component lies in ker(sp_c)
    have hout_ker : ∀ n : SigmaNat PSet, (D.kumU_out n (x.1 n)).1 ∈ D.pointData.sp_c.ker := by
      intro n
      change D.pointData.sp_c (D.kumU_out n (x.1 n)).1 = 0
      rw [← D.sp_kum_out_compat n (x.1 n)]
      have hxn : D.sp_sys n.1 (x.1 n) = 0 := congrFun (congrArg Subtype.val hx) n
      rw [hxn, map_zero]
      rfl
    let t : TateModuleOfTorsion PSet D.pointData.sp_c.ker :=
      ⟨fun n => ⟨⟨(D.kumU_out n (x.1 n)).1, hout_ker n⟩, Subtype.ext (D.kumU_out n (x.1 n)).2⟩,
       fun m n hmn => Subtype.ext (Subtype.ext (by
         have hc := congrArg Subtype.val (D.kumU_out_compat m n hmn (x.1 n))
         rw [x.2 m n hmn] at hc
         exact hc))⟩
    have ht0 : t = 0 := Subsingleton.elim t 0
    have hout0 : ∀ n : SigmaNat PSet, D.kumU_out n (x.1 n) = 0 := fun n => by
      have hn := congrArg Subtype.val (congrArg Subtype.val (congrFun (congrArg Subtype.val ht0) n))
      exact Subtype.ext hn
    have hlift : ∀ n : SigmaNat PSet, ∃ a, D.kumU_in n a = x.1 n := fun n =>
      (D.kumU_exact n (x.1 n)).1 (hout0 n)
    let f : SigmaCompletion PSet D.A_K :=
      ⟨fun n => (hlift n).choose, fun m n hmn => by
        apply D.kumU_in_inj m
        rw [← D.kumU_in_compat m n hmn, (hlift n).choose_spec, x.2 m n hmn,
          (hlift m).choose_spec]⟩
    have hjf : jU f = x := by
      apply Subtype.ext
      funext n
      exact (hlift n).choose_spec
    have hf_mem : f ∈ (sigmaCompletionMap PSet D.sp_pts).ker :=
      (hjU_compat f).1 (hjf.symm ▸ hx)
    exact ⟨⟨f, hf_mem⟩, Subtype.ext hjf⟩
  rcases sigmaCompletion_ker_equiv PSet D.sp_pts with ⟨e2⟩
  exact ⟨(AddEquiv.ofBijective e1 ⟨he1_inj, he1_surj⟩).symm.trans e2⟩

/-- In a finitely generated abelian group `K`, any element infinitely divisible by a prime `ℓ`
is torsion. -/
theorem torsion_of_infinitely_divisible_fg {K : Type u} [AddCommGroup K] [AddGroup.FG K]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (x : K) (hdiv : ∀ r : ℕ, ∃ y : K, ℓ ^ r • y = x) :
    ∃ m : ℕ, 0 < m ∧ m • x = 0 := by
  let _ : Module.Finite ℤ K := Module.Finite.iff_addGroup_fg.2 inferInstance
  -- Quotient by the torsion submodule T is finitely generated and torsion-free over PID ℤ, hence free
  let T : Submodule ℤ K :=
    { carrier := { x : K | ∃ m : ℕ, 0 < m ∧ m • x = 0 }
      zero_mem' := ⟨1, Nat.one_pos, one_nsmul 0⟩
      add_mem' := fun {a b} ⟨ma, hma, ha⟩ ⟨mb, hmb, hb⟩ =>
        ⟨ma * mb, Nat.mul_pos hma hmb, by
          rw [smul_add, mul_comm ma mb, mul_nsmul', ha, smul_zero, zero_add,
            mul_comm mb ma, mul_nsmul', hb, smul_zero]⟩
      smul_mem' := fun r {y} ⟨m, hm, hy⟩ =>
        ⟨m, hm, by
          change m • (r • y) = 0
          rw [← natCast_zsmul, ← mul_zsmul, mul_comm (m : ℤ) r, mul_zsmul,
            natCast_zsmul, hy, zsmul_zero]⟩ }
  let Q := K ⧸ T
  have _ : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro r q hrq
    refine Submodule.Quotient.induction_on T q (fun y hy => ?_) hrq
    by_cases hr0 : r = 0
    · exact Or.inl hr0
    · right
      have hyT : r • y ∈ T := (Submodule.Quotient.mk_eq_zero T).1 (by
        rw [Submodule.Quotient.mk_smul]
        exact hy)
      rcases hyT with ⟨m, hm, hmy⟩
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨m * r.natAbs, Nat.mul_pos hm (Int.natAbs_pos.2 hr0), ?_⟩
      rw [mul_nsmul']
      rcases Int.natAbs_eq r with hpos | hneg
      · rw [← natCast_zsmul y r.natAbs, ← hpos]; exact hmy
      · have hneg' : (r.natAbs : ℤ) = -r := by omega
        rw [← natCast_zsmul y r.natAbs, hneg', neg_zsmul, smul_neg, hmy, neg_zero]
  have hQ_free : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ Q
  have hqx_zero : (Submodule.Quotient.mk x : Q) = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    change b.repr (Submodule.Quotient.mk x) i = 0
    by_contra hne
    let k : ℤ := b.repr (Submodule.Quotient.mk x) i
    have hk_ne : k ≠ 0 := hne
    have hdvd_all : ∀ r : ℕ, (ℓ ^ r : ℕ) ∣ k.natAbs := by
      intro r
      rcases hdiv r with ⟨y, hy⟩
      have hq : (ℓ ^ r : ℤ) * b.repr (Submodule.Quotient.mk y) i = k := by
        have h1 : b.repr (Submodule.Quotient.mk (ℓ ^ r • y)) i = k := by
          rw [hy]
        rw [Submodule.Quotient.mk_smul, map_nsmul, Finsupp.coe_smul, Pi.smul_apply,
          nsmul_eq_mul] at h1
        exact h1
      have hdvd_int : ((ℓ ^ r : ℕ) : ℤ) ∣ k := ⟨b.repr (Submodule.Quotient.mk y) i, by
        rw [← hq]; push_cast; ring⟩
      exact Int.natCast_dvd.1 hdvd_int
    have hgt : k.natAbs < ℓ ^ (k.natAbs + 1) := by
      have h2 : 2 ≤ ℓ := hℓ.two_le
      calc k.natAbs < 2 ^ k.natAbs := Nat.lt_two_pow_self
        _ ≤ ℓ ^ k.natAbs := Nat.pow_le_pow_left h2 _
        _ < ℓ ^ (k.natAbs + 1) := Nat.pow_lt_pow_right hℓ.one_lt (Nat.lt_succ_self _)
    have hle : ℓ ^ (k.natAbs + 1) ≤ k.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.2 hk_ne) (hdvd_all (k.natAbs + 1))
    omega
  exact (Submodule.Quotient.mk_eq_zero T).1 hqx_zero

/-- Pointwise helper for **Corollary 3.4 (`ab:tate`), Part 2**: injectivity of `D.spLim`
once a prime `ℓ` with `𝒜_c(k(c))[ℓ] = 0` and mod-`ℓ` injectivity is established. -/
theorem tate_injective_of_pointwise
    {PSet : Set ℕ} (hPSet : PSet.Nonempty) (hPrimes : ∀ p ∈ PSet, p.Prime)
    (D : TateSpecializationData.{u} PSet)
    (ℓ : ℕ) (hℓ : ℓ.Prime)
    (h_tors_inj : ∀ x : D.A_K, (∃ m : ℕ, 0 < m ∧ m • x = 0) → D.sp_pts x = 0 → x = 0)
    (h_c_no_ell : ∀ y : D.pointData.Ac_kc, ℓ • y = 0 → y = 0)
    (h_mod_ell_inj : ∀ x : D.A_K,
      (∃ y : D.pointData.Ac_kc, ℓ • y = D.sp_pts x) → ∃ z : D.A_K, ℓ • z = x) :
    Function.Injective D.spLim := by
  -- Step 1: Show D.sp_pts.ker = ⊥ via repeated ℓ-divisibility inside ker
  have hker_bot : ∀ P : D.sp_pts.ker, P = 0 := by
    intro P
    have hdiv : ∀ r : ℕ, ∃ Q : D.sp_pts.ker, ℓ ^ r • Q = P := by
      intro r
      induction r with
      | zero => exact ⟨P, by simp⟩
      | succ k ih =>
        rcases ih with ⟨Q, hQ⟩
        have hQ_mod : ∃ y : D.pointData.Ac_kc, ℓ • y = D.sp_pts Q.1 :=
          ⟨0, (smul_zero ℓ).trans Q.2.symm⟩
        rcases h_mod_ell_inj Q.1 hQ_mod with ⟨R, hR⟩
        have hR_ker : D.sp_pts R = 0 := by
          apply h_c_no_ell
          rw [← map_nsmul, hR]
          exact Q.2
        refine ⟨⟨R, hR_ker⟩, ?_⟩
        apply Subtype.ext
        change ℓ ^ (k + 1) • R = P.1
        rw [pow_succ, mul_nsmul', hR]
        exact congrArg Subtype.val hQ
    -- D.sp_pts.ker is finitely generated since D.A_K is a finitely generated ℤ-module (Noetherian)
    let _ : Module.Finite ℤ D.A_K := Module.Finite.iff_addGroup_fg.2 inferInstance
    let _ : IsNoetherian ℤ D.A_K := isNoetherian_of_isNoetherianRing_of_finite ℤ D.A_K
    have hker_fg : AddGroup.FG D.sp_pts.ker := by
      let Ssub : Submodule ℤ D.A_K := D.sp_pts.ker.toIntSubmodule
      have hfg : Ssub.FG := IsNoetherian.noetherian Ssub
      have hfin : Module.Finite ℤ Ssub := Module.Finite.iff_fg.2 hfg
      have _ : AddGroup.FG Ssub := Module.Finite.iff_addGroup_fg.1 hfin
      let f : Ssub →+ D.sp_pts.ker :=
        { toFun := fun x => ⟨x.1, x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      exact AddGroup.fg_of_surjective (f := f) fun y => ⟨⟨y.1, y.2⟩, rfl⟩
    let _ : AddGroup.FG D.sp_pts.ker := hker_fg
    rcases torsion_of_infinitely_divisible_fg hℓ P hdiv with ⟨m, hm_pos, hmP⟩
    apply Subtype.ext
    exact h_tors_inj P.1 ⟨m, hm_pos, congrArg Subtype.val hmP⟩ P.2
  -- Step 2: Therefore SigmaCompletion PSet D.sp_pts.ker is trivial, hence D.spLim.ker = ⊥
  rcases proof_corollary_3_4_ab_tate_kernel hPSet hPrimes D with ⟨e⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hsub : Subsingleton (SigmaCompletion PSet D.sp_pts.ker) := by
    refine ⟨fun a b => ?_⟩
    apply Subtype.ext
    funext n
    refine QuotientAddGroup.induction_on (a.1 n) fun u =>
      QuotientAddGroup.induction_on (b.1 n) fun v => ?_
    rw [hker_bot u, hker_bot v]
  have hx0 : (⟨x, hx⟩ : D.spLim.ker) = 0 := by
    apply e.injective
    exact Subsingleton.elim _ _
  exact congrArg Subtype.val hx0

/-- Proof of **Corollary 3.4 (`ab:tate`), Part 2**: chooses a prime `ℓ` coprime to a torsion
annihilator of `A(K)` and derives simultaneous injectivity of `spLim` across all nonempty
prime sets `PSet` at points furnished by `D.hilbert_irred_point`. -/
theorem proof_corollary_3_4_ab_tate_injective
    (D : TateHilbertDensityData.{u}) :
    ∀ V : D.ZariskiOpen, ∃ c : D.ClosedPoint, D.memOpen c V ∧
      ∀ (PSet : Set ℕ), PSet.Nonempty → (∀ p ∈ PSet, p.Prime) →
        Function.Injective (D.tateAt c PSet).spLim := by
  -- Step 1: Choose a prime ℓ larger than the finite torsion exponent e of A(K)
  rcases exists_pos_exponent_torsion_of_fg (L := D.A_K) with ⟨e, he_pos, he_kill⟩
  rcases Nat.exists_infinite_primes (e + 1) with ⟨ℓ, hℓ_ge, hℓ_prime⟩
  have hAK_no_ell : ∀ x : D.A_K, ℓ • x = 0 → x = 0 := by
    intro x hx
    have hxe : e • x = 0 := he_kill x ⟨ℓ, hℓ_prime.pos, hx⟩
    have hndvd : ¬ ℓ ∣ e := fun hdvd => by
      have hle := Nat.le_of_dvd he_pos hdvd
      omega
    have hcop : Nat.Coprime ℓ e := (hℓ_prime.coprime_iff_not_dvd).2 hndvd
    have hord1 : addOrderOf x ∣ ℓ := addOrderOf_dvd_iff_nsmul_eq_zero.2 hx
    have hord2 : addOrderOf x ∣ e := addOrderOf_dvd_iff_nsmul_eq_zero.2 hxe
    have hord_gcd : addOrderOf x ∣ Nat.gcd ℓ e := Nat.dvd_gcd hord1 hord2
    rw [hcop.gcd_eq_one] at hord_gcd
    have h1 : 1 • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hord_gcd
    simpa using h1
  -- Step 2: For every nonempty Zariski open V, Hilbert irreducibility furnishes c ∈ V
  intro V
  rcases D.hilbert_irred_point ℓ hℓ_prime V with
    ⟨c, hcV, ⟨ι, hι_inj⟩, H1Q, H1c, _, _, kumQ, infl, kumc, hkumQ_inj, hinfl_inj, hkum_compat⟩
  -- Step 3: Deduce 𝒜_c(k(c))[ℓ] = 0 from A(K)[ℓ] = 0 and the injection ι
  have h_c_no_ell : ∀ y : D.Ac_kc c, ℓ • y = 0 → y = 0 := by
    intro y hy
    have h1 : ι ⟨y, hy⟩ = ⟨0, smul_zero ℓ⟩ := Subtype.ext (hAK_no_ell (ι ⟨y, hy⟩).1 (ι ⟨y, hy⟩).2)
    have h2 : ι ⟨0, smul_zero ℓ⟩ = ⟨0, smul_zero ℓ⟩ :=
      Subtype.ext (hAK_no_ell (ι ⟨0, smul_zero ℓ⟩).1 (ι ⟨0, smul_zero ℓ⟩).2)
    exact congrArg Subtype.val (hι_inj (h1.trans h2.symm))
  -- Step 4: Deduce mod-ℓ injectivity of A(K)/ℓ → 𝒜_c(k(c))/ℓ from Kummer + inflation
  have h_mod_ell_inj : ∀ x : D.A_K,
      (∃ y : D.Ac_kc c, ℓ • y = D.sp_pts c x) → ∃ z : D.A_K, ℓ • z = x := by
    intro x ⟨y, hy⟩
    have hmk_c : (QuotientAddGroup.mk (D.sp_pts c x) :
        D.Ac_kc c ⧸ nsmulSubgroup (D.Ac_kc c) ℓ) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).2 ⟨y, hy⟩
    have hinfl0 : infl (kumQ (QuotientAddGroup.mk x)) = 0 := by
      rw [hkum_compat x, hmk_c, map_zero]
    have hmk_x : (QuotientAddGroup.mk x : D.A_K ⧸ nsmulSubgroup D.A_K ℓ) = 0 :=
      hkumQ_inj ((hinfl_inj (hinfl0.trans (map_zero infl).symm)).trans (map_zero kumQ).symm)
    exact (QuotientAddGroup.eq_zero_iff _).1 hmk_x
  -- Step 5: Transport to every nonempty prime set PSet simultaneously
  refine ⟨c, hcV, fun PSet hPSet hPrimes => ?_⟩
  let eA := D.A_K_eq c PSet
  let eAc := D.Ac_kc_eq c PSet
  refine tate_injective_of_pointwise hPSet hPrimes (D.tateAt c PSet) ℓ hℓ_prime ?_ ?_ ?_
  · intro x ⟨m, hm, hmx⟩ hsp
    have hmx' : m • eA.symm x = 0 := by
      apply eA.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, hmx, map_zero]
    have hsp' : D.sp_pts c (eA.symm x) = 0 := by
      apply eAc.injective
      rw [D.sp_pts_compat c PSet, AddEquiv.apply_symm_apply, hsp, map_zero]
    have h0 : eA.symm x = 0 := D.h_tors_inj c (eA.symm x) ⟨m, hm, hmx'⟩ hsp'
    rw [← AddEquiv.apply_symm_apply eA x, h0, map_zero]
  · intro y hy
    have hy' : ℓ • eAc.symm y = 0 := by
      apply eAc.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, hy, map_zero]
    have h0 : eAc.symm y = 0 := h_c_no_ell (eAc.symm y) hy'
    rw [← AddEquiv.apply_symm_apply eAc y, h0, map_zero]
  · intro x ⟨y, hy⟩
    have hy' : ℓ • eAc.symm y = D.sp_pts c (eA.symm x) := by
      apply eAc.injective
      rw [map_nsmul, AddEquiv.apply_symm_apply, D.sp_pts_compat c PSet,
        AddEquiv.apply_symm_apply, hy]
    rcases h_mod_ell_inj (eA.symm x) ⟨eAc.symm y, hy'⟩ with ⟨z, hz⟩
    refine ⟨eA z, ?_⟩
    rw [← map_nsmul, hz, AddEquiv.apply_symm_apply]

/-- Proof of the **Discrete Selmer Conjecture (`[ST]`, Conjecture 3.8)**. -/
theorem proof_discrete_selmer_conjecture (D : DiscreteSelmerData.{u}) :
    (∀ ℓ : ℕ, ℓ.Prime → Subsingleton (TateModuleOfTorsion {ℓ} D.Sha_U_A)) ∧
    D.kummerImage = ⊤ := by
  have hShaLoc_fin : Finite { x : D.extData.H1_K_A // ∀ v : D.extData.Divisors, D.extData.loc v x = 0 } :=
    (proof_theorem_1_2_mainab D.extData D.ptData D.hUA D.div0 D.pointOnDiv0).1
  let _ := hShaLoc_fin
  have hShaU_fin : Finite D.Sha_U_A :=
    Finite.of_injective
      (fun s : D.Sha_U_A =>
        (⟨D.shaEmbed s, D.shaEmbed_loc_zero s⟩ :
          { x : D.extData.H1_K_A // ∀ v : D.extData.Divisors, D.extData.loc v x = 0 }))
      fun s₁ s₂ h => D.shaEmbed_inj (congrArg Subtype.val h)
  have hTate : ∀ ℓ : ℕ, ℓ.Prime → Subsingleton (TateModuleOfTorsion {ℓ} D.Sha_U_A) :=
    fun ℓ _ => tateModule_subsingleton_of_finite {ℓ}
  exact ⟨hTate, D.st_prop_3_7 hTate⟩

end DiscreteSelmer.Proofs
