module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicR2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.RelPicL3bBCD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N2.Topo

set_option maxSynthPendingDepth 3

/-!
# Injectivity step (L3b) of the dense-open iso

`poincare_injective'` has the same statement as `R2.poincare_injective` (in `RelPicL3`; this file is
developed in parallel, so it does not import it).  It is proved from one geometric leaf (itself proved elsewhere),
`badLocus_isConstructible` (semicontinuity of `h⁰` + Chevalley), by pure commutative algebra:

* the *bad locus* `Bad ⊂ Spec B` (primes `q = ker β` of field points `β` at which `cls_β` is not
  injective) is constructible (leaf);
* `Bad` contains no generic point of `Spec B` (`PoincareData.generic`: a minimal prime of the
  flat `A'_a`-algebra `B` contracts to `0`);
* hence (`B` Noetherian, reduced: finite étale over a domain) `Bad ⊆ V(t)` with `t` outside all
  minimal primes, and `t` divides a nonzero `c ∈ A'_a` (integrality of `t`; `c` the constant term of
  a minimal monic polynomial); clearing the denominator of `c` gives `s ∈ A'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Topology TensorProduct

universe u

namespace KLOS.Neron.Spec.R2

section Alg

variable {B : Type*} [CommRing B]

/-- A constructible subset of `Spec B` (`B` Noetherian) containing no generic point of an
irreducible component is contained in `V(I)` for an ideal `I` lying in no minimal prime. -/
theorem exists_ideal_avoid_minimal [IsNoetherianRing B] (C : Set (PrimeSpectrum B))
    (hC : IsConstructible C)
    (h : ∀ θ : PrimeSpectrum B, θ.asIdeal ∈ minimalPrimes B → θ ∉ C) :
    ∃ I : Ideal B, (∀ q ∈ minimalPrimes B, ¬ I ≤ q) ∧ C ⊆ PrimeSpectrum.zeroLocus (I : Set B) := by
  classical
  set M : Set (PrimeSpectrum B) := {θ | θ.asIdeal ∈ minimalPrimes B} with hM
  have hMfin : M.Finite := by
    have := minimalPrimes.finite_of_isNoetherianRing B
    exact (this.preimage (fun x _ y _ hxy => PrimeSpectrum.ext hxy) |>.subset (fun _ h => h))
  have key : ∀ θ ∈ M, ∃ O : Set (PrimeSpectrum B), IsOpen O ∧ θ ∈ O ∧ O ∩ C = ∅ := by
    intro θ hθ
    rcases KLOS.Chow.N2.germ_of_isConstructible hC θ with ⟨O, hO, hθO, hsub⟩ | ⟨O, hO, hθO, hdis⟩
    · exact absurd (hsub ⟨hθO, subset_closure rfl⟩) (h θ hθ)
    · refine ⟨O \ ⋃ θ' ∈ M \ {θ}, closure {θ'}, ?_, ⟨hθO, ?_⟩, ?_⟩
      · refine hO.sdiff ?_
        exact (hMfin.diff).isClosed_biUnion (fun _ _ => isClosed_closure)
      · simp only [Set.mem_iUnion, not_exists]
        intro θ' hθ' hmem
        have hle : θ'.asIdeal ≤ θ.asIdeal := (PrimeSpectrum.le_iff_mem_closure θ' θ).2 hmem
        have : θ.asIdeal ≤ θ'.asIdeal := hθ.2 ⟨hθ'.1.1.1, bot_le⟩ hle
        exact hθ'.2 (PrimeSpectrum.ext (le_antisymm hle this))
      · refine Set.eq_empty_iff_forall_notMem.2 ?_
        rintro x ⟨⟨hxO, hxN⟩, hxC⟩
        obtain ⟨q, hq, hqx⟩ := Ideal.exists_minimalPrimes_le (show (⊥ : Ideal B) ≤ x.asIdeal from bot_le)
        let qq : PrimeSpectrum B := ⟨q, hq.1.1⟩
        have hxcl : x ∈ closure {qq} := (PrimeSpectrum.le_iff_mem_closure qq x).1 hqx
        by_cases hqθ : qq = θ
        · rw [hqθ] at hxcl
          exact hdis x hxO hxcl hxC
        · exact hxN (Set.mem_iUnion₂.2 ⟨qq, ⟨hq, hqθ⟩, hxcl⟩)
  choose! O hOo hOm hOC using key
  set W : Set (PrimeSpectrum B) := ⋃ θ ∈ M, O θ with hW
  have hWo : IsOpen W := isOpen_biUnion (fun θ hθ => hOo θ hθ)
  have hWC : Disjoint W C := by
    rw [Set.disjoint_left]
    intro x hx hxC
    obtain ⟨θ, hθ, hxθ⟩ := Set.mem_iUnion₂.1 hx
    have : x ∈ O θ ∩ C := ⟨hxθ, hxC⟩
    rw [hOC θ hθ] at this
    exact this
  refine ⟨PrimeSpectrum.vanishingIdeal Wᶜ, ?_, ?_⟩
  · intro q hq hle
    let θ : PrimeSpectrum B := ⟨q, hq.1.1⟩
    have hθM : θ ∈ M := hq
    have hcl : θ ∈ PrimeSpectrum.zeroLocus ((PrimeSpectrum.vanishingIdeal Wᶜ : Ideal B) : Set B) := hle
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hWo.isClosed_compl.closure_eq] at hcl
    exact hcl (Set.mem_iUnion₂.2 ⟨θ, hθM, hOm θ hθM⟩)
  · intro x hxC
    apply PrimeSpectrum.subset_zeroLocus_vanishingIdeal
    exact fun hx => (Set.disjoint_left.1 hWC) hx hxC

/-- In a reduced ring an element outside all minimal primes is a nonzerodivisor. -/
theorem eq_zero_of_mul_eq_zero_of_notMem_minimalPrimes [IsReduced B] {t : B}
    (ht : ∀ q ∈ minimalPrimes B, t ∉ q) {y : B} (h : t * y = 0) : y = 0 := by
  by_contra hy
  have : y ∉ Ideal.radical (⊥ : Ideal B) := by
    rintro ⟨n, hn⟩
    exact hy (IsReduced.eq_zero y ⟨n, hn⟩)
  rw [← Ideal.sInf_minimalPrimes] at this
  simp only [Submodule.mem_sInf, not_forall] at this
  obtain ⟨q, hq, hyq⟩ := this
  have : t * y ∈ q := by rw [h]; exact q.zero_mem
  rcases hq.1.1.mem_or_mem this with h1 | h1
  · exact ht q hq h1
  · exact hyq h1

variable {R : Type*} [CommRing R] [Nontrivial R] [Algebra R B]

/-- A nonzerodivisor `t` of a module-finite `R`-algebra divides a nonzero element of `R`. -/
theorem exists_ne_zero_algebraMap_mem_span [Module.Finite R B] {t : B}
    (ht : ∀ y : B, t * y = 0 → y = 0) :
    ∃ c : R, c ≠ 0 ∧ ∃ r : B, algebraMap R B c = t * r := by
  classical
  have hint : IsIntegral R t := Algebra.IsIntegral.isIntegral t
  have hex : ∃ n, ∃ p : R[X], p.Monic ∧ p.natDegree = n ∧ Polynomial.aeval t p = 0 := by
    obtain ⟨p, hp, hp0⟩ := hint
    exact ⟨_, p, hp, rfl, hp0⟩
  obtain ⟨p, hpm, hpn, hp0⟩ := Nat.find_spec hex
  have hmin : ∀ q : R[X], q.Monic → Polynomial.aeval t q = 0 → p.natDegree ≤ q.natDegree := by
    intro q hq hq0
    rw [hpn]; exact Nat.find_min' hex ⟨q, hq, rfl, hq0⟩
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_sub_C (p := p)
  refine ⟨p.coeff 0, ?_, -(Polynomial.aeval t q), ?_⟩
  · intro hc
    rw [hc, map_zero, sub_zero] at hq
    have hqm : q.Monic := by
      rw [hq] at hpm
      exact Polynomial.Monic.of_mul_monic_left Polynomial.monic_X hpm
    have hq0 : q ≠ 0 := hqm.ne_zero
    have h1 : Polynomial.aeval t q = 0 := by
      apply ht
      have := congrArg (Polynomial.aeval t) hq
      simpa [hp0] using this.symm
    have := hmin q hqm h1
    have hd : p.natDegree = q.natDegree + 1 := by
      rw [hq, Polynomial.natDegree_X_mul hq0]
    omega
  · have := congrArg (Polynomial.aeval t) hq
    simp only [map_sub, hp0, Polynomial.aeval_C, map_mul, Polynomial.aeval_X, zero_sub] at this
    rw [mul_neg, ← this, neg_neg]

/-- **Constructible sets avoiding the generic points lie over a nonzero element.** -/
theorem exists_ne_zero_mem_of_isConstructible [IsNoetherianRing B] [IsReduced B]
    [Module.Finite R B] (C : Set (PrimeSpectrum B)) (hC : IsConstructible C)
    (h : ∀ θ : PrimeSpectrum B, θ.asIdeal ∈ minimalPrimes B → θ ∉ C) :
    ∃ c : R, c ≠ 0 ∧ ∀ q ∈ C, algebraMap R B c ∈ q.asIdeal := by
  classical
  obtain ⟨I, hI, hCI⟩ := exists_ideal_avoid_minimal C hC h
  have hfin : (minimalPrimes B).Finite := minimalPrimes.finite_of_isNoetherianRing B
  have : ∃ t ∈ I, ∀ q ∈ minimalPrimes B, t ∉ q := by
    by_contra hcon
    push Not at hcon
    have hsub : (I : Set B) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal B)), (id i : Ideal B) := by
      intro t ht
      obtain ⟨q, hq, htq⟩ := hcon t ht
      exact Set.mem_iUnion₂.2 ⟨q, by simpa using hq, htq⟩
    rw [Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥ (fun i hi _ _ => by
      exact (hfin.mem_toFinset.1 hi).1.1)] at hsub
    obtain ⟨q, hq, hIq⟩ := hsub
    exact hI q (by simpa using hq) hIq
  obtain ⟨t, htI, ht⟩ := this
  obtain ⟨c, hc, r, hr⟩ := exists_ne_zero_algebraMap_mem_span (R := R) (B := B)
    (fun y hy => eq_zero_of_mul_eq_zero_of_notMem_minimalPrimes ht hy)
  refine ⟨c, hc, fun q hq => ?_⟩
  have : I ≤ q.asIdeal := (PrimeSpectrum.mem_zeroLocus _ _).1 (hCI hq)
  rw [hr]
  exact q.asIdeal.mul_mem_right _ (this htI)

/-- A minimal prime of a flat algebra over a domain contracts to `0`. -/
theorem under_eq_bot_of_mem_minimalPrimes [IsDomain R] [Module.Flat R B] {q : Ideal B}
    (hq : q ∈ minimalPrimes B) : q.comap (algebraMap R B) = ⊥ := by
  haveI : q.IsPrime := hq.1.1
  haveI : Algebra.HasGoingDown R B := Algebra.HasGoingDown.of_flat
  haveI : (⊥ : Ideal R).IsPrime := inferInstance
  haveI : q.LiesOver (q.under R) := ⟨rfl⟩
  obtain ⟨P, hPq, hP, hPo⟩ := Ideal.exists_ideal_le_liesOver_of_le (R := R) (p := ⊥)
    (q := q.under R) q bot_le
  have : q ≤ P := hq.2 ⟨hP, bot_le⟩ hPq
  have hPq' : P = q := le_antisymm hPq this
  subst hPq'
  exact hPo.over.symm

/-- A flat étale algebra over a domain is reduced. -/
theorem isReduced_of_etale [IsDomain R] [Module.Flat R B] [Algebra.Etale R B] :
    IsReduced B := by
  classical
  let K := FractionRing R
  haveI : Algebra.FormallyUnramified K (K ⊗[R] B) := inferInstance
  haveI : IsReduced (K ⊗[R] B) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[R] B)
  exact isReduced_of_injective (Algebra.TensorProduct.includeRight : B →ₐ[R] K ⊗[R] B)
    (Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective R K))

end Alg


section Main

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- The **bad locus** of Poincaré data: the primes `q = ker β` of `B` of field points `β : B → L`
(`L` essentially of finite type) at which the classifying map `cls_β` is not injective. -/
def badLocus {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥]
    (P : PoincareData c' π 𝒥) : Set (PrimeSpectrum P.cov.B) :=
  {q | ∃ (L : Type u) (_ : Field L) (β : P.cov.B →+* L),
    RingHom.ker β = q.asIdeal ∧
      EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) ∧
      ¬ Function.Injective (cls c' π 𝒥 P.PB β)}

/-- **(L3b-geom) The bad locus is constructible.**

Let `S = 𝒥_B ×_B 𝒥_B` and `N = (pr₁, pr₂)^*(PB ⊗ PB^{-1})`-type line bundle on `T_S`.  The locus
`Z ⊂ S` where `N_z` is trivial equals `{h⁰(N_z) ≥ 1}` (the degree of `N_z` is `0`: it is locally
constant on the connected fibres of `S → Spec B` and `0` at generic points by `PoincareData.generic`),
which is closed by upper semicontinuity of `h⁰` (proper flat finitely presented `T_S → S`); it
contains the diagonal `Δ`.  `Bad` is the image of `Z ∖ Δ` under the finitely presented map
`S → Spec B` (triviality of `N` descends along field extensions since `T` has the section `σ`), hence
constructible by Chevalley. -/
theorem badLocus_isConstructible {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    IsConstructible (badLocus P) :=
  BCD.isConstructible_badLocusAux P h

/-- **(L3b) Injectivity** of `cls_β` outside finitely many fibres. -/
theorem poincare_injective' {f' : k[X]} {c' : Chart (j ≫ P1.toSpec k) f'}
    {𝒥 : Over (Spec (CommRingCat.of (Localization.Away f')))} [GrpObj 𝒥] [IsCommMonObj 𝒥]
    [IsAbelianScheme 𝒥] (h : Setting k U T j π) (P : PoincareData c' π 𝒥) :
    ∃ s : Localization.Away f', s ≠ 0 ∧
      ∀ {L : Type u} [Field L] (β : P.cov.B →+* L),
        β (algebraMap (Localization.Away f') P.cov.B s) ≠ 0 →
        EssFT (β.comp (algebraMap (Localization.Away f') P.cov.B)) →
        Function.Injective (cls c' π 𝒥 P.PB β) := by
  have hf' : f' ≠ 0 := by
    rintro rfl
    have hu : IsUnit (algebraMap k[X] (Localization.Away (0 : k[X])) 0) :=
      IsLocalization.Away.algebraMap_isUnit 0
    rw [map_zero, isUnit_zero_iff] at hu
    haveI := subsingleton_of_zero_eq_one hu
    exact P.cov.ha (Subsingleton.elim _ _)
  haveI : IsDomain (Localization.Away f') := isDomain_away hf'
  set a := P.cov.a with ha_def
  have ha : a ≠ 0 := P.cov.ha
  haveI : IsDomain (Localization.Away a) :=
    IsLocalization.isDomain_localization (M := Submonoid.powers a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  haveI : IsNoetherianRing (Localization.Away f') :=
    IsLocalization.isNoetherianRing (Submonoid.powers f') _ inferInstance
  haveI : IsNoetherianRing (Localization.Away a) :=
    IsLocalization.isNoetherianRing (Submonoid.powers a) _ inferInstance
  haveI : IsNoetherianRing P.cov.B := Algebra.FiniteType.isNoetherianRing (Localization.Away a) P.cov.B
  haveI : Module.Flat (Localization.Away a) P.cov.B := inferInstance
  haveI : IsReduced P.cov.B := isReduced_of_etale (R := Localization.Away a) (B := P.cov.B)
  have hinjA : Function.Injective (algebraMap (Localization.Away f') (Localization.Away a)) :=
    IsLocalization.injective (Localization.Away a)
      (powers_le_nonZeroDivisors_of_noZeroDivisors ha)
  have hmin : ∀ θ : PrimeSpectrum P.cov.B, θ.asIdeal ∈ minimalPrimes P.cov.B →
      θ ∉ badLocus P := by
    rintro θ hθ ⟨L, _, β, hker, hE, hnot⟩
    apply hnot
    have hbot := under_eq_bot_of_mem_minimalPrimes (R := Localization.Away a) hθ
    have hinj : Function.Injective (β.comp (algebraMap (Localization.Away f') P.cov.B)) := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have h1 : algebraMap (Localization.Away f') P.cov.B x ∈ θ.asIdeal := by
        rw [← hker]; exact hx
      have h2 : algebraMap (Localization.Away a) P.cov.B
          (algebraMap (Localization.Away f') (Localization.Away a) x) ∈ θ.asIdeal := by
        rwa [← IsScalarTower.algebraMap_apply]
      have h3 : algebraMap (Localization.Away f') (Localization.Away a) x ∈
          θ.asIdeal.comap (algebraMap (Localization.Away a) P.cov.B) := h2
      rw [hbot, Ideal.mem_bot] at h3
      exact (injective_iff_map_eq_zero _).1 hinjA x h3
    exact (P.generic β hinj hE).2.2.1
  obtain ⟨c, hc, hcq⟩ := exists_ne_zero_mem_of_isConstructible (R := Localization.Away a)
    (B := P.cov.B) (badLocus P) (badLocus_isConstructible h P) hmin
  obtain ⟨⟨x, y⟩, hxy⟩ := IsLocalization.surj (Submonoid.powers a) c
  have hy : algebraMap (Localization.Away f') (Localization.Away a) (y : Localization.Away f') ≠ 0 :=
    (IsLocalization.map_units (Localization.Away a) y).ne_zero
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxy
    exact (mul_ne_zero hc hy) hxy
  refine ⟨x, hx0, fun {L} _ β hβ hE => ?_⟩
  by_contra hnon
  have hbad : (⟨RingHom.ker β, RingHom.ker_isPrime β⟩ : PrimeSpectrum P.cov.B) ∈ badLocus P :=
    by
      refine Exists.intro L ?_
      refine Exists.intro ‹Field L› ?_
      refine Exists.intro β ?_
      exact And.intro (Eq.refl (RingHom.ker β)) (And.intro hE hnon)
  have hmem := hcq _ hbad
  apply hβ
  have : algebraMap (Localization.Away f') P.cov.B x =
      algebraMap (Localization.Away a) P.cov.B
        (c * algebraMap (Localization.Away f') (Localization.Away a) (y : Localization.Away f')) := by
    rw [IsScalarTower.algebraMap_apply (Localization.Away f') (Localization.Away a) P.cov.B, hxy]
  rw [this, map_mul, map_mul]
  have : β (algebraMap (Localization.Away a) P.cov.B c) = 0 := hmem
  rw [this, zero_mul]

end Main

end KLOS.Neron.Spec.R2
