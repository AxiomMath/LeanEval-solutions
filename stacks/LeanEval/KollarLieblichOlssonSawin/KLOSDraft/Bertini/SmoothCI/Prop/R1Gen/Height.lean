module

public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Height
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Height lemmas for the generic fibre theorem for `(R₁)`

* `height_add_le_of_le`: for primes `Q ≤ P` of a Noetherian ring, `ht Q + ht (P/Q) ≤ ht P`.
* `exists_ne_zero_height_le`: generic flatness (Stacks 051R) + going-down: for a finite type algebra
  `T` over a Noetherian domain `D` and a prime `Q` of `T`, there is `d ≠ 0` such that every prime
  `P ⊇ Q` of `T` with `d ∉ P ∩ D` has `ht (P ∩ D) ≤ ht (P/Q)`.
* `exists_ne_zero_height_add_two`: if the minimal primes `Q` of `J` lying over the generic point of `D`
  have height `≥ 2`, there is `d ≠ 0` with `ht (P ∩ D) + 2 ≤ ht P` for all primes `P ⊇ J` with
  `d ∉ P ∩ D`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Bertini.SmoothCI.R1Gen

theorem height_add_le_of_le {A : Type*} [CommRing A] [IsNoetherianRing A] (Q P : Ideal A)
    [Q.IsPrime] [P.IsPrime] (h : Q ≤ P) :
    Q.height + (P.map (Ideal.Quotient.mk Q)).height ≤ P.height := by
  have hP' : (P.map (Ideal.Quotient.mk Q)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime h
  obtain ⟨lq, hlq, hlenq⟩ := Q.exists_ltSeries_length_eq_height
  obtain ⟨lr, hlr, hlenr⟩ := (P.map (Ideal.Quotient.mk Q)).exists_ltSeries_length_eq_height
  let l' : LTSeries (PrimeSpectrum A) :=
    lr.map (PrimeSpectrum.comap (Ideal.Quotient.mk Q))
      (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hQle : Q ≤ l'.head.asIdeal := by
    simp only [l', LTSeries.head_map, PrimeSpectrum.comap_asIdeal]
    exact (Ideal.mk_ker (I := Q)).symm.le.trans (Ideal.ker_le_comap _)
  have hlast : l'.last = ⟨P, inferInstance⟩ := by
    apply PrimeSpectrum.ext
    simp only [l', LTSeries.last_map, hlr, PrimeSpectrum.comap_asIdeal]
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
    simp [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, h]
  have hlen' : l'.length = lr.length := by simp [l']
  rw [← hlenq, ← hlenr, ← Nat.cast_add]
  have hPh : P.height = Order.height (⟨P, inferInstance⟩ : PrimeSpectrum A) := by
    exact PrimeSpectrum.height_eq_orderHeight ⟨P, inferInstance⟩
  rw [hPh]
  rcases (hQle).eq_or_lt with heq | hlt
  · have hlq' : lq.last = l'.head := by
      apply PrimeSpectrum.ext; rw [hlq]; exact heq
    have := Order.length_le_height (p := lq.smash l' hlq') (x := ⟨P, inferInstance⟩) (by
      rw [RelSeries.last_smash, hlast])
    simpa [hlen'] using this
  · have hlt' : lq.last < l'.head := by
      rw [hlq]; exact hlt
    have hs : (lq.snoc l'.head hlt').last = l'.head := by simp
    have := Order.length_le_height (p := (lq.snoc l'.head hlt').smash l' hs)
      (x := ⟨P, inferInstance⟩) (by rw [RelSeries.last_smash, hlast])
    refine le_trans ?_ this
    have hl : ((lq.snoc l'.head hlt').smash l' hs).length = lq.length + 1 + lr.length := by
      simp [hlen']
    rw [hl]; norm_cast; omega

theorem exists_ne_zero_flat_localization (D S : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [CommRing S] [Algebra D S] [Algebra.FiniteType D S] :
    ∃ d : D, d ≠ 0 ∧ ∀ (Rf Sf : Type u) [CommRing Rf] [CommRing Sf] [Algebra D Rf] [Algebra S Sf]
      [Algebra D Sf] [Algebra Rf Sf] [IsScalarTower D S Sf] [IsScalarTower D Rf Sf]
      [IsLocalization.Away d Rf] [IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers d)) Sf],
      Module.Flat Rf Sf := by
  obtain ⟨d, hd, hfree⟩ := Module.exists_ne_zero_free_localizedModule_away (R := D) (S := S) (M := S)
  refine ⟨d, hd, fun Rf Sf _ _ _ _ _ _ _ _ _ _ => ?_⟩
  haveI : Module.Free Rf Sf := hfree Rf Sf (IsScalarTower.toAlgHom D S Sf).toLinearMap
  infer_instance

theorem exists_ne_zero_height_le (D T : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [CommRing T] [Algebra D T] [Algebra.FiniteType D T] (Q : Ideal T) [Q.IsPrime] :
    ∃ d : D, d ≠ 0 ∧ ∀ P : Ideal T, P.IsPrime → Q ≤ P → d ∉ P.under D →
      (P.under D).height ≤ (P.map (Ideal.Quotient.mk Q)).height := by
  obtain ⟨d, hd, hflat⟩ := exists_ne_zero_flat_localization D (T ⧸ Q)
  refine ⟨d, hd, fun P hP hQP hdP => ?_⟩
  set S := T ⧸ Q
  set M := Algebra.algebraMapSubmonoid S (Submonoid.powers d)
  let Rf := Localization.Away d
  let Sf := Localization M
  letI : Algebra Rf Sf := localizationAlgebra (Submonoid.powers d) S
  haveI : IsScalarTower D Rf Sf := inferInstance
  haveI hfl : Module.Flat Rf Sf := hflat Rf Sf
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing D S
  haveI : IsNoetherianRing Sf := IsLocalization.isNoetherianRing M Sf inferInstance
  haveI : IsNoetherianRing Rf := IsLocalization.isNoetherianRing (Submonoid.powers d) Rf inferInstance
  let Pb : Ideal S := P.map (Ideal.Quotient.mk Q)
  haveI hPb : Pb.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hQP
  have hPbunder : Pb.under D = P.under D := by
    have h1 : Pb.comap (Ideal.Quotient.mk Q) = P := by
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective]
      simp [← RingHom.ker_eq_comap_bot, Ideal.mk_ker, hQP]
    ext x
    have : algebraMap D S x = Ideal.Quotient.mk Q (algebraMap D T x) := rfl
    simp only [Ideal.mem_comap, this]
    rw [← Ideal.mem_comap, h1]
  have hdisj : Disjoint (Pb : Set S) (M : Set S) := by
    rw [Set.disjoint_left]
    intro x hx hxM
    obtain ⟨a, ha, rfl⟩ := hxM
    obtain ⟨n, rfl⟩ := ha
    have h1 : d ^ n ∈ Pb.under D := hx
    rw [hPbunder] at h1
    haveI : (P.under D).IsPrime := Ideal.comap_isPrime _ _
    exact hdP (Ideal.IsPrime.mem_of_pow_mem inferInstance n h1)
  haveI hPt : (Pb.map (algebraMap S Sf)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M Sf Pb hPb hdisj.symm
  set Pt : Ideal Sf := Pb.map (algebraMap S Sf)
  have hPtS : Pt.under S = Pb := IsLocalization.comap_map_of_isPrime_disjoint M Sf hPb hdisj.symm
  haveI : (Pt.under Rf).IsPrime := Ideal.comap_isPrime _ _
  haveI : Pt.LiesOver (Pt.under Rf) := ⟨rfl⟩
  have key := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Pt.under Rf) Pt
  have e1 : (Pt.under Rf).height = ((Pt.under Rf).under D).height :=
    (IsLocalization.height_under (Submonoid.powers d) (Pt.under Rf)).symm
  have e2 : Pt.height = Pb.height := by
    rw [← IsLocalization.height_under M Pt, hPtS]
  have e3 : (Pt.under Rf).under D = P.under D := by
    rw [Ideal.under_under, ← hPbunder, ← hPtS, Ideal.under_under]
  rw [← e3, ← e1]
  calc (Pt.under Rf).height ≤ Pt.height := by rw [key]; exact le_self_add
    _ = Pb.height := e2

theorem exists_ne_zero_height_add_two (D T : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    [CommRing T] [Algebra D T] [Algebra.FiniteType D T] (J : Ideal T)
    (hJ : ∀ Q ∈ J.minimalPrimes, Q.under D = ⊥ → 2 ≤ Q.height) :
    ∃ d : D, d ≠ 0 ∧ ∀ P : Ideal T, P.IsPrime → J ≤ P → d ∉ P.under D →
      (P.under D).height + 2 ≤ P.height := by
  classical
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing D T
  have hloc : ∀ Q : Ideal T, ∃ d : D, d ≠ 0 ∧ (Q.IsPrime → ∀ P : Ideal T, P.IsPrime → Q ≤ P →
      d ∉ P.under D → (Q.under D = ⊥ → (P.under D).height ≤ (P.map (Ideal.Quotient.mk Q)).height) ∧
        Q.under D = ⊥) := by
    intro Q
    by_cases hQ : Q.IsPrime
    · by_cases hb : Q.under D = ⊥
      · obtain ⟨d, hd, h⟩ := exists_ne_zero_height_le D T Q
        exact ⟨d, hd, fun _ P hP hQP hdP => ⟨fun _ => h P hP hQP hdP, hb⟩⟩
      · obtain ⟨a, haQ, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
        refine ⟨a, ha0, fun _ P hP hQP hdP => ?_⟩
        exact absurd (Ideal.comap_mono hQP haQ) hdP
    · exact ⟨1, one_ne_zero, fun h => absurd h hQ⟩
  choose f hf0 hf using hloc
  have hfin : (J.minimalPrimes).Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing T J
  refine ⟨∏ Q ∈ hfin.toFinset, f Q, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun Q _ => hf0 Q
  · intro P hP hJP hdP
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hJP
    haveI := hQ.1.1
    have hfQ : f Q ∉ P.under D := by
      intro h
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f (hfin.mem_toFinset.mpr hQ)
      exact hdP (by rw [hc]; exact Ideal.mul_mem_right _ _ h)
    obtain ⟨h1, h2⟩ := hf Q hQ.1.1 P hP hQP hfQ
    have h3 := h1 h2
    have h4 := hJ Q hQ h2
    have h5 := height_add_le_of_le Q P hQP
    calc (P.under D).height + 2 ≤ (P.map (Ideal.Quotient.mk Q)).height + Q.height :=
          add_le_add h3 h4
      _ = Q.height + (P.map (Ideal.Quotient.mk Q)).height := add_comm _ _
      _ ≤ P.height := h5

end KLOS.Bertini.SmoothCI.R1Gen

end
