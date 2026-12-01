module

public import StacksFrontier.RingTheory.Smooth.LocusBaseChange
public import StacksFrontier.RingTheory.Smooth.SmoothAt
public import StacksFrontier.RingTheory.GeometricallyIntegral.SmoothGenericFibre
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.SmoothLocus

set_option maxSynthPendingDepth 3

/-!
# Generic smoothness in characteristic `0` (ring-theoretic core)

If `T` is a smooth `k`-algebra, `k` of characteristic `0`, and a finite type algebra over
`D = k[x_ι]`, then the fibres of `Spec T → 𝔸^ι_k` over the `k`-points of a nonempty open are
smooth (Hartshorne III.10.7 / Stacks 056V + 00TT + openness of the smooth locus).

Main result: `KLOS.Bertini.SmoothCI.exists_ne_zero_smooth_fibre`.
-/

@[expose] public section

open Algebra TensorProduct

universe u

namespace KLOS.Bertini.SmoothCI



section
theorem isSepExt_of_perfect (K : Type u) [Field K] [PerfectField K] (L : Type u) [Field L] [Algebra K L] :
    Algebra.IsSeparableExtension K L :=
  ⟨fun L' _ => by
      obtain ⟨s, hs, hsep⟩ :=
        exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L'
      exact ⟨(s : Set L'), hs, hsep⟩⟩

theorem isSmoothAt_iff_regular (K : Type u) [Field K] [PerfectField K] (S : Type u) [CommRing S]
    [Algebra K S] [Algebra.FiniteType K S] (q : Ideal S) [q.IsPrime] :
    Algebra.IsSmoothAt K q ↔ IsRegularLocalRing (Localization.AtPrime q) := by
  haveI := isSepExt_of_perfect K q.ResidueField
  exact Algebra.isSmoothAt_iff_isRegularLocalRing q _
end

attribute [local instance] Algebra.TensorProduct.rightAlgebra

section
variable (k : Type u) [Field k] [CharZero k] (D T : Type u) [CommRing D] [IsDomain D] [Algebra k D]
  [CommRing T] [Algebra k T] [Algebra D T] [IsScalarTower k D T] [Algebra.Smooth k T]
  [Algebra.FiniteType D T]

include k in
theorem charZero_fractionRing_aux : CharZero (FractionRing D) := by
  letI : Algebra k (FractionRing D) := inferInstance
  have h : Function.Injective (algebraMap k (FractionRing D)) :=
    (algebraMap k (FractionRing D)).injective
  exact (RingHom.charZero_iff h).mp ‹_›

include k in
theorem smoothLocus_fractionRing_tensor :
    Algebra.smoothLocus (FractionRing D) (FractionRing D ⊗[D] T) = Set.univ := by
  classical
  ext Q
  simp only [Set.mem_univ, iff_true]
  show Algebra.IsSmoothAt (FractionRing D) Q.asIdeal
  let S := FractionRing D ⊗[D] T
  haveI : Algebra.FiniteType (FractionRing D) S := inferInstance
  haveI := charZero_fractionRing_aux k D
  haveI : PerfectField (FractionRing D) := PerfectField.ofCharZero
  haveI : PerfectField k := PerfectField.ofCharZero
  haveI : Algebra.FiniteType k T := by
    have := (inferInstance : Algebra.FinitePresentation k T)
    exact inferInstance
  rw [isSmoothAt_iff_regular]
  set q : Ideal T := Q.asIdeal.comap (algebraMap T S) with hq
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hsm : Algebra.IsSmoothAt k q := by
    have := Algebra.smoothLocus_eq_univ (R := k) (A := T)
    have h2 : (⟨q, inferInstance⟩ : PrimeSpectrum T) ∈ Algebra.smoothLocus k T := by
      rw [this]; trivial
    exact h2
  rw [isSmoothAt_iff_regular] at hsm
  haveI : IsLocalization (Algebra.algebraMapSubmonoid T (nonZeroDivisors D)) S :=
    IsLocalization.tensorRight (FractionRing D) (nonZeroDivisors D)
  let SQ := Localization.AtPrime Q.asIdeal
  haveI : IsLocalization.AtPrime SQ q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
      (Algebra.algebraMapSubmonoid T (nonZeroDivisors D)) SQ Q.asIdeal
  let e : Localization.AtPrime q ≃ₐ[T] SQ := IsLocalization.algEquiv q.primeCompl _ _
  exact IsRegularLocalRing.of_ringEquiv e.toRingEquiv
end

section
variable (k : Type u) [Field k] [CharZero k] (D T : Type u) [CommRing D] [IsDomain D] [Algebra k D]
  [CommRing T] [Algebra k T] [Algebra D T] [IsScalarTower k D T] [Algebra.Smooth k T]
  [Algebra.FiniteType D T] [IsNoetherianRing D]

include k in
theorem exists_ne_zero_forall_smoothAt :
    ∃ d : D, d ≠ 0 ∧ ∀ q : PrimeSpectrum T, d ∉ q.asIdeal.comap (algebraMap D T) →
      q ∈ Algebra.smoothLocus D T := by
  classical
  haveI : Algebra.FinitePresentation D T := Algebra.FinitePresentation.of_finiteType.mp ‹_›
  set U := Algebra.smoothLocus D T with hU
  have hUo : IsOpen U := Algebra.isOpen_smoothLocus
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hUo.isClosed_compl
  let M := Algebra.algebraMapSubmonoid T (nonZeroDivisors D)
  haveI : IsLocalization M (FractionRing D ⊗[D] T) :=
    IsLocalization.tensorRight (FractionRing D) (nonZeroDivisors D)
  -- every prime of T disjoint from M lies in U
  have hdisj : ∀ q : PrimeSpectrum T, Disjoint (q.asIdeal : Set T) M → q ∈ U := by
    intro q hq
    have hQ : (Ideal.map (algebraMap T (FractionRing D ⊗[D] T)) q.asIdeal).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint M _ q.asIdeal q.isPrime hq.symm
    have hc := IsLocalization.comap_map_of_isPrime_disjoint M (FractionRing D ⊗[D] T) q.isPrime
      hq.symm
    have h1 := smoothLocus_comap_of_isPushout D T (FractionRing D) (FractionRing D ⊗[D] T)
    rw [smoothLocus_fractionRing_tensor k D T] at h1
    have h2 : (PrimeSpectrum.comap (algebraMap T (FractionRing D ⊗[D] T)) ⟨_, hQ⟩) ∈ U := by
      have : (⟨_, hQ⟩ : PrimeSpectrum (FractionRing D ⊗[D] T)) ∈
          PrimeSpectrum.comap (algebraMap T (FractionRing D ⊗[D] T)) ⁻¹' U := by
        rw [h1]; trivial
      exact this
    convert h2 using 1
    ext1
    exact hc.symm
  have hex : ∃ m ∈ M, m ∈ I := by
    by_contra hcon
    have hd : Disjoint (I : Set T) (M : Set T) := Set.disjoint_left.mpr fun m hmI hmM =>
      hcon ⟨m, hmM, hmI⟩
    obtain ⟨p, hp, hIp, hpd⟩ := Ideal.exists_le_prime_disjoint I M hd
    have h1 : (⟨p, hp⟩ : PrimeSpectrum T) ∈ U := hdisj ⟨p, hp⟩ hpd
    have h2 : (⟨p, hp⟩ : PrimeSpectrum T) ∈ Uᶜ := by
      rw [hI]; exact hIp
    exact h2 h1
  obtain ⟨m, ⟨d, hd, rfl⟩, hmI⟩ := hex
  refine ⟨d, nonZeroDivisors.ne_zero hd, fun q hq => ?_⟩
  by_contra hqU
  have h2 : q ∈ Uᶜ := hqU
  rw [hI] at h2
  exact hq (h2 hmI)
end

section
variable (D κ T : Type u) [CommRing D] [CommRing κ] [CommRing T] [Algebra D κ] [Algebra D T]
  [Algebra.FinitePresentation D T]

theorem smooth_tensor_of_forall_mem_smoothLocus
    (H : ∀ Q : PrimeSpectrum (κ ⊗[D] T),
      PrimeSpectrum.comap (algebraMap T (κ ⊗[D] T)) Q ∈ Algebra.smoothLocus D T) :
    Algebra.Smooth κ (κ ⊗[D] T) := by
  have hfp : Algebra.FinitePresentation κ (κ ⊗[D] T) := inferInstance
  rw [Algebra.smooth_iff]
  refine ⟨?_, hfp⟩
  rw [← Algebra.smoothLocus_eq_univ_iff]
  ext Q
  simp only [Set.mem_univ, iff_true]
  have h1 := H Q
  rw [Algebra.smoothLocus_eq_iUnion_basicOpen D T] at h1
  obtain ⟨⟨g, hg⟩, hQg⟩ := Set.mem_iUnion.mp h1
  haveI : Algebra.Smooth D (Localization.Away g) := hg
  haveI : Algebra.Smooth κ (κ ⊗[D] Localization.Away g) := Algebra.Smooth.baseChange D _ _
  let e := IsLocalization.Away.tensorProductEquivTMulRight D κ g (Localization.Away g)
  haveI : Algebra.Smooth κ (Localization.Away ((1 : κ) ⊗ₜ[D] g)) :=
    Algebra.Smooth.of_equiv (e.restrictScalars κ)
  have h2 := (Algebra.basicOpen_subset_smoothLocus_iff_smooth (R := κ)
    (A := κ ⊗[D] T) (f := (1 : κ) ⊗ₜ[D] g)).mpr inferInstance
  apply h2
  have hQg' : (algebraMap T (κ ⊗[D] T)) g ∉ Q.asIdeal := by simpa using hQg
  exact hQg'
end

section
variable (D κ T : Type u) [CommRing D] [Field κ] [CommRing T] [Algebra D κ] [Algebra D T]
  [Algebra.FinitePresentation D T]

theorem smooth_tensor_field (d : D) (hd0 : algebraMap D κ d ≠ 0)
    (hd : ∀ q : PrimeSpectrum T, d ∉ q.asIdeal.comap (algebraMap D T) →
      q ∈ Algebra.smoothLocus D T) :
    Algebra.Smooth κ (κ ⊗[D] T) := by
  refine smooth_tensor_of_forall_mem_smoothLocus D κ T fun Q => hd _ fun hmem => hd0 ?_
  have h1 : (algebraMap T (κ ⊗[D] T)) (algebraMap D T d) ∈ Q.asIdeal := hmem
  have h2 : (algebraMap T (κ ⊗[D] T)) (algebraMap D T d) =
      algebraMap κ (κ ⊗[D] T) (algebraMap D κ d) := by
    show (1 : κ) ⊗ₜ[D] (algebraMap D T d) = (algebraMap D κ d) ⊗ₜ[D] (1 : T)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul']
  rw [h2] at h1
  have h3 : algebraMap D κ d ∈ Ideal.comap (algebraMap κ (κ ⊗[D] T)) Q.asIdeal := h1
  have h4 : Ideal.comap (algebraMap κ (κ ⊗[D] T)) Q.asIdeal = ⊥ := by
    rcases Ideal.eq_bot_or_top (Ideal.comap (algebraMap κ (κ ⊗[D] T)) Q.asIdeal) with h | h
    · exact h
    · exact absurd h (Ideal.comap_isPrime (algebraMap κ (κ ⊗[D] T)) Q.asIdeal).ne_top
  rw [h4] at h3
  simpa using h3
end

section
variable (D κ T R : Type u) [CommRing D] [CommRing κ] [CommRing T] [CommRing R] [Algebra D κ]
  [Algebra D T] [Algebra κ R]

theorem exists_algEquiv_tensor (hκ : Function.Surjective (algebraMap D κ)) (φ : T →+* R)
    (hφ : ∀ x : D, φ (algebraMap D T x) = algebraMap κ R (algebraMap D κ x))
    (hsurj : Function.Surjective φ)
    (hker : ∀ t, φ t = 0 → t ∈ Ideal.map (algebraMap D T) (RingHom.ker (algebraMap D κ))) :
    Nonempty ((κ ⊗[D] T) ≃ₐ[κ] R) := by
  letI : Algebra D R := ((algebraMap κ R).comp (algebraMap D κ)).toAlgebra
  haveI : IsScalarTower D κ R := IsScalarTower.of_algebraMap_eq' rfl
  let g : T →ₐ[D] R := { φ with commutes' := fun x => hφ x }
  let f : κ ⊗[D] T →ₐ[κ] R :=
    Algebra.TensorProduct.lift (Algebra.ofId κ R) g (fun _ _ => Commute.all _ _)
  have hf : ∀ t : T, f (1 ⊗ₜ t) = φ t := fun t => by simp [f, g]
  have hf2 : ∀ (a : κ) (t : T), f (a ⊗ₜ t) = algebraMap κ R a * φ t := fun a t => by simp [f, g]
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩⟩
  · -- injective
    rw [injective_iff_map_eq_zero]
    intro x hx
    -- every element is of the form 1 ⊗ t
    have key : ∀ y : κ ⊗[D] T, ∃ t : T, y = 1 ⊗ₜ t := by
      intro y
      induction y using TensorProduct.induction_on with
      | zero => exact ⟨0, by simp⟩
      | tmul a t =>
        obtain ⟨d, rfl⟩ := hκ a
        refine ⟨d • t, ?_⟩
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      | add y z hy hz =>
        obtain ⟨t1, rfl⟩ := hy
        obtain ⟨t2, rfl⟩ := hz
        exact ⟨t1 + t2, by rw [TensorProduct.tmul_add]⟩
    obtain ⟨t, rfl⟩ := key x
    rw [hf] at hx
    have := hker t hx
    have hmain : ∀ t ∈ Ideal.map (algebraMap D T) (RingHom.ker (algebraMap D κ)),
        (1 : κ) ⊗ₜ[D] t = 0 := by
      intro t ht
      induction ht using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨d, hd, rfl⟩ := hy
        have hd' : algebraMap D κ d = 0 := hd
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, mul_one]
        have : (algebraMap D κ) d = 0 := hd'
        rw [this, TensorProduct.zero_tmul]
      | zero => simp
      | add y z _ _ hy hz => rw [TensorProduct.tmul_add, hy, hz, add_zero]
      | smul a y _ hy =>
        have : (1 : κ) ⊗ₜ[D] (a • y) = ((1 : κ) ⊗ₜ[D] a) * ((1 : κ) ⊗ₜ[D] y) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl
        rw [this, hy, mul_zero]
    exact hmain t this
  · intro r
    obtain ⟨t, rfl⟩ := hsurj r
    exact ⟨1 ⊗ₜ t, hf t⟩
end

section Final

variable {k : Type u} [Field k] [CharZero k] {ι : Type} [Finite ι]
  (T : Type u) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
  [IsScalarTower k (MvPolynomial ι k) T] [Algebra.Smooth k T]
  [Algebra.FiniteType (MvPolynomial ι k) T]

/-- **Generic smoothness (char 0).** -/
theorem exists_ne_zero_smooth_fibre :
    ∃ d : MvPolynomial ι k, d ≠ 0 ∧ ∀ c : ι → k, MvPolynomial.eval c d ≠ 0 →
      ∀ (R : Type u) [CommRing R] [Algebra k R] (φ : T →+* R),
        (∀ x : MvPolynomial ι k, φ (algebraMap _ T x) = algebraMap k R (MvPolynomial.eval c x)) →
        Function.Surjective φ →
        (∀ t, φ t = 0 →
          t ∈ Ideal.map (algebraMap (MvPolynomial ι k) T) (RingHom.ker (MvPolynomial.eval c))) →
        Algebra.Smooth k R := by
  haveI : Algebra.FinitePresentation (MvPolynomial ι k) T :=
    Algebra.FinitePresentation.of_finiteType.mp ‹_›
  obtain ⟨d, hd0, hd⟩ := exists_ne_zero_forall_smoothAt k (MvPolynomial ι k) T
  refine ⟨d, hd0, fun c hc R _ _ φ hφ hs hker => ?_⟩
  letI : Algebra (MvPolynomial ι k) k := (MvPolynomial.eval c).toAlgebra
  have hsm : Algebra.Smooth k (k ⊗[MvPolynomial ι k] T) :=
    smooth_tensor_field (MvPolynomial ι k) k T d hc hd
  have hκ : Function.Surjective (algebraMap (MvPolynomial ι k) k) := fun a =>
    ⟨MvPolynomial.C a, by simp [RingHom.algebraMap_toAlgebra]⟩
  obtain ⟨e⟩ := exists_algEquiv_tensor (MvPolynomial ι k) k T R hκ φ hφ hs hker
  exact Algebra.Smooth.of_equiv e

end Final

end KLOS.Bertini.SmoothCI

end
