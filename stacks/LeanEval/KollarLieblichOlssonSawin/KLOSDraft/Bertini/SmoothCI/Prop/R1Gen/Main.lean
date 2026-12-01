module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.Cut
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1Gen.Height
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1Gen.Stalk
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1Gen.Smooth

set_option maxSynthPendingDepth 3

/-!
# Generic fibre theorem for `(R₁)` (characteristic `0`)

Let `T` be a finite type algebra over `D = k[x_ι]` (`k` of characteristic `0`) with `Spec T` regular
in codimension `≤ 1`, and let `J` be an ideal with `V(J)` the non-smooth locus of `D → T`.

* Over the generic point, `T ⊗ Frac D` is regular in codimension `≤ 1`, and regular = smooth over a
  perfect field, so every minimal prime of `J` over the generic point has height `≥ 2`
  (`two_le_height_of_not_mem_smoothLocus`).
* Generic freeness (Stacks 051R) and going-down give `d ≠ 0` with
  `ht (P ∩ D) + 2 ≤ ht P` for all primes `P ⊇ J` with `d ∉ P ∩ D` (`exists_ne_zero_height_add_two`).
* For a fibre `R` of `T` over a `k`-point `c` with `d(c) ≠ 0` and a prime `P` of `R` of height `≤ 1`:
  if the contraction of `P` to `T` contains `J`, then `ht P ≥ 2` since `ht P' ≤ ht (P' ∩ D) + ht P`
  (Krull); otherwise `D → T` is smooth there, hence `R` is smooth over `k` at `P`, hence `R_P` is
  regular (`isRegularLocalRing_of_comap_mem_smoothLocus`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.R1Gen

theorem height_map_ker_comap {T R : Type u} [CommRing T] [CommRing R] (φ : T →+* R)
    (hs : Function.Surjective φ) (P : Ideal R) [P.IsPrime] :
    ((P.comap φ).map (Ideal.Quotient.mk (RingHom.ker φ))).height = P.height := by
  let e := RingHom.quotientKerEquivOfSurjective hs
  have h1 : (P.comap e.toRingHom).comap (Ideal.Quotient.mk (RingHom.ker φ)) = P.comap φ := by
    rw [Ideal.comap_comap]
    congr 1
  rw [← h1, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  exact RingEquiv.height_comap e P

theorem genericFibre_isR1 : GenericFibre IsR1 := by
  intro k _ _ ι _ T _ _ _ _ _ hT
  have hT' := (isR1_spec_iff T).mp hT
  haveI : Algebra.FinitePresentation (MvPolynomial ι k) T :=
    Algebra.FinitePresentation.of_finiteType.mp ‹_›
  haveI : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing (MvPolynomial ι k) T
  have hUo : IsOpen (Algebra.smoothLocus (MvPolynomial ι k) T) := Algebra.isOpen_smoothLocus
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hUo.isClosed_compl
  have hJmin : ∀ Q ∈ J.minimalPrimes, Q.under (MvPolynomial ι k) = ⊥ → 2 ≤ Q.height := by
    intro Q hQ hb
    haveI := hQ.1.1
    refine two_le_height_of_not_mem_smoothLocus k (MvPolynomial ι k) T hT' Q hb ?_
    have : (⟨Q, hQ.1.1⟩ : PrimeSpectrum T) ∈ PrimeSpectrum.zeroLocus (J : Set T) := hQ.1.2
    rw [← hJ] at this
    exact this
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_height_add_two (MvPolynomial ι k) T J hJmin
  refine ⟨d, hd0, fun c hc R _ _ φ hφ hs hker => ?_⟩
  show IsR1 (Spec (CommRingCat.of R))
  rw [isR1_spec_iff]
  intro P _ hP1
  letI : Algebra (MvPolynomial ι k) k := (MvPolynomial.eval c).toAlgebra
  have hκ : Function.Surjective (algebraMap (MvPolynomial ι k) k) := fun a =>
    ⟨MvPolynomial.C a, by simp [RingHom.algebraMap_toAlgebra]⟩
  haveI : (P.comap φ).IsPrime := Ideal.comap_isPrime _ _
  by_cases hJP : J ≤ P.comap φ
  · exfalso
    have hdP : d ∉ (P.comap φ).under (MvPolynomial ι k) := by
      intro hmem
      have h1 : φ (algebraMap _ T d) ∈ P := hmem
      rw [hφ] at h1
      exact Ideal.IsPrime.ne_top ‹P.IsPrime›
        (P.eq_top_of_isUnit_mem h1 (IsUnit.map _ (isUnit_iff_ne_zero.mpr hc)))
    have h1 := hd (P.comap φ) inferInstance hJP hdP
    set p := (P.comap φ).under (MvPolynomial ι k) with hp
    have hpker : p = RingHom.ker (MvPolynomial.eval c) := by
      symm
      refine (RingHom.ker_isMaximal_of_surjective _ ?_).eq_of_le
        (Ideal.comap_isPrime _ _).ne_top ?_
      · exact hκ
      · intro x hx
        show φ (algebraMap _ T x) ∈ P
        rw [hφ, RingHom.mem_ker.mp hx, map_zero]
        exact P.zero_mem
    have hN : Ideal.map (algebraMap (MvPolynomial ι k) T) p = RingHom.ker φ := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [hpker] at hx
        show φ (algebraMap _ T x) = 0
        rw [hφ, RingHom.mem_ker.mp hx, map_zero]
      · intro t ht
        rw [hpker]
        exact hker t ht
    haveI : Ideal.LiesOver (P.comap φ) p := ⟨rfl⟩
    have h2 := Ideal.height_le_height_add_of_liesOver p (P.comap φ)
    rw [hN, height_map_ker_comap φ hs P] at h2
    have hfin : p.height < ⊤ := Ideal.height_lt_top (Ideal.comap_isPrime _ _).ne_top
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hfin.ne
    rw [← hn] at h1 h2
    have h3 : (n : ℕ∞) + 2 ≤ n + P.height := h1.trans h2
    have h4 : (2 : ℕ∞) ≤ P.height := (ENat.add_le_add_iff_left (ENat.coe_ne_top n)).mp h3
    have := h4.trans hP1
    norm_num at this
  · refine isRegularLocalRing_of_comap_mem_smoothLocus (MvPolynomial ι k) k T R hκ φ
      (fun x => hφ x) hs (fun t ht => hker t ht) P ?_
    have : (⟨P.comap φ, inferInstance⟩ : PrimeSpectrum T) ∉ PrimeSpectrum.zeroLocus (J : Set T) :=
      fun h => hJP h
    by_contra hns
    apply this
    rw [← hJ]
    exact hns

end KLOS.Bertini.SmoothCI.R1Gen

end
