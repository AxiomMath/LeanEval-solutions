module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.GenericSmooth

set_option maxSynthPendingDepth 3

/-!
# Smoothness inputs for the generic fibre theorem for `(R₁)`

* `two_le_height_of_not_mem_smoothLocus`: a prime `Q` of `T` over the generic point of `D` at which
  `D → T` is not smooth has height `≥ 2` if `T` is regular in codimension `≤ 1` (char `0`).
* `isRegularLocalRing_of_comap_mem_smoothLocus`: if `φ : T → R` presents `R` as the fibre of `T`
  over a `κ`-point of `D` and `P` is a prime of `R` whose contraction to `T` is a smooth point of
  `D → T`, then `R_P` is regular (`κ` perfect).
-/

@[expose] public noncomputable section

open Algebra TensorProduct

universe u

namespace KLOS.Bertini.SmoothCI.R1Gen
open KLOS.Bertini.SmoothCI

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem two_le_height_of_not_mem_smoothLocus
    (k : Type u) [Field k] [CharZero k] (D T : Type u) [CommRing D] [IsDomain D] [Algebra k D]
    [CommRing T] [Algebra D T] [Algebra.FiniteType D T] [IsNoetherianRing D]
    [Algebra.FinitePresentation D T]
    (hT : ∀ (p : Ideal T) [p.IsPrime], p.height ≤ 1 → IsRegularLocalRing (Localization.AtPrime p))
    (Q : Ideal T) [Q.IsPrime] (hQ : Q.under D = ⊥)
    (hns : (⟨Q, inferInstance⟩ : PrimeSpectrum T) ∉ Algebra.smoothLocus D T) :
    2 ≤ Q.height := by
  by_contra hlt
  have hle : Q.height ≤ 1 := by
    by_contra h
    exact hlt (by simpa [one_add_one_eq_two] using Order.add_one_le_of_lt (not_le.mp h))
  apply hns
  haveI := charZero_fractionRing_aux k D
  haveI : PerfectField (FractionRing D) := PerfectField.ofCharZero
  let M := Algebra.algebraMapSubmonoid T (nonZeroDivisors D)
  let S := FractionRing D ⊗[D] T
  haveI : IsLocalization M S := IsLocalization.tensorRight (FractionRing D) (nonZeroDivisors D)
  have hdisj : Disjoint (M : Set T) (Q : Set T) := by
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ hx
    have h1 : a ∈ Q.under D := hx
    rw [hQ] at h1
    have : a = 0 := by simpa using h1
    exact nonZeroDivisors.ne_zero ha this
  haveI hQS : (Q.map (algebraMap T S)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint M S Q ‹_› hdisj
  have hcomap : (Q.map (algebraMap T S)).comap (algebraMap T S) = Q :=
    IsLocalization.comap_map_of_isPrime_disjoint M S ‹_› hdisj
  let SQ := Localization.AtPrime (Q.map (algebraMap T S))
  haveI : IsLocalization.AtPrime SQ Q := by
    have key : ∀ (q' : Ideal T) [q'.IsPrime], q' = Q → IsLocalization.AtPrime SQ q' →
        IsLocalization.AtPrime SQ Q := by
      rintro q' hq rfl h
      exact h
    exact key _ hcomap
      (IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M SQ
        (Q.map (algebraMap T S)))
  have hreg := hT Q hle
  let e : Localization.AtPrime Q ≃ₐ[T] SQ := IsLocalization.algEquiv Q.primeCompl _ _
  haveI : IsRegularLocalRing SQ := IsRegularLocalRing.of_ringEquiv e.toRingEquiv
  haveI : Algebra.FiniteType (FractionRing D) S := inferInstance
  have hsm : Algebra.IsSmoothAt (FractionRing D) (Q.map (algebraMap T S)) :=
    (isSmoothAt_iff_regular (FractionRing D) S (Q.map (algebraMap T S))).mpr inferInstance
  have h1 := smoothLocus_comap_of_isPushout D T (FractionRing D) S
  have h2 : (⟨Q.map (algebraMap T S), hQS⟩ : PrimeSpectrum S) ∈ Algebra.smoothLocus (FractionRing D) S := hsm
  rw [← h1] at h2
  have h3 : PrimeSpectrum.comap (algebraMap T S) ⟨Q.map (algebraMap T S), hQS⟩ = ⟨Q, inferInstance⟩ :=
    PrimeSpectrum.ext hcomap
  rw [Set.mem_preimage, h3] at h2
  exact h2

section
variable (D κ T : Type u) [CommRing D] [CommRing κ] [CommRing T] [Algebra D κ] [Algebra D T]
  [Algebra.FinitePresentation D T]

theorem mem_smoothLocus_tensor (Q : PrimeSpectrum (κ ⊗[D] T))
    (H : PrimeSpectrum.comap (algebraMap T (κ ⊗[D] T)) Q ∈ Algebra.smoothLocus D T) :
    Q ∈ Algebra.smoothLocus κ (κ ⊗[D] T) := by
  have h1 := H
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
variable (D κ T R : Type u) [CommRing D] [CommRing κ] [CommRing T] [CommRing R] [Algebra D κ]
  [Algebra D T] [Algebra κ R]

theorem exists_algEquiv_tensor' (hκ : Function.Surjective (algebraMap D κ)) (φ : T →+* R)
    (hφ : ∀ x : D, φ (algebraMap D T x) = algebraMap κ R (algebraMap D κ x))
    (hsurj : Function.Surjective φ)
    (hker : ∀ t, φ t = 0 → t ∈ Ideal.map (algebraMap D T) (RingHom.ker (algebraMap D κ))) :
    ∃ e : (κ ⊗[D] T) ≃ₐ[κ] R, ∀ t : T, e (1 ⊗ₜ[D] t) = φ t := by
  letI : Algebra D R := ((algebraMap κ R).comp (algebraMap D κ)).toAlgebra
  haveI : IsScalarTower D κ R := IsScalarTower.of_algebraMap_eq' rfl
  let g : T →ₐ[D] R := { φ with commutes' := fun x => hφ x }
  let f : κ ⊗[D] T →ₐ[κ] R :=
    Algebra.TensorProduct.lift (Algebra.ofId κ R) g (fun _ _ => Commute.all _ _)
  have hf : ∀ t : T, f (1 ⊗ₜ t) = φ t := fun t => by simp [f, g]
  have hf2 : ∀ (a : κ) (t : T), f (a ⊗ₜ t) = algebraMap κ R a * φ t := fun a t => by simp [f, g]
  refine ⟨AlgEquiv.ofBijective f ⟨?_, ?_⟩, fun t => hf t⟩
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

section
variable (D κ T R : Type u) [CommRing D] [Field κ] [PerfectField κ] [CommRing T] [CommRing R]
  [Algebra D κ] [Algebra D T] [Algebra κ R] [Algebra.FinitePresentation D T]
  [Algebra.FiniteType D T]

theorem isRegularLocalRing_of_comap_mem_smoothLocus (hκ : Function.Surjective (algebraMap D κ))
    (φ : T →+* R) (hφ : ∀ x : D, φ (algebraMap D T x) = algebraMap κ R (algebraMap D κ x))
    (hsurj : Function.Surjective φ)
    (hker : ∀ t, φ t = 0 → t ∈ Ideal.map (algebraMap D T) (RingHom.ker (algebraMap D κ)))
    (P : Ideal R) [P.IsPrime]
    (hP : (⟨P.comap φ, inferInstance⟩ : PrimeSpectrum T) ∈ Algebra.smoothLocus D T) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  obtain ⟨e, he⟩ := exists_algEquiv_tensor' D κ T R hκ φ hφ hsurj hker
  let Q : Ideal (κ ⊗[D] T) := P.comap e.toRingEquiv.toRingHom
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hQ : PrimeSpectrum.comap (algebraMap T (κ ⊗[D] T)) ⟨Q, inferInstance⟩ =
      ⟨P.comap φ, inferInstance⟩ := by
    apply PrimeSpectrum.ext
    ext t
    show e (1 ⊗ₜ[D] t) ∈ P ↔ φ t ∈ P
    rw [he]
  have hsm : (⟨Q, inferInstance⟩ : PrimeSpectrum (κ ⊗[D] T)) ∈ Algebra.smoothLocus κ (κ ⊗[D] T) :=
    mem_smoothLocus_tensor D κ T _ (by rw [hQ]; exact hP)
  haveI : Algebra.FiniteType κ (κ ⊗[D] T) := inferInstance
  have hreg : IsRegularLocalRing (Localization.AtPrime Q) :=
    (isSmoothAt_iff_regular κ (κ ⊗[D] T) Q).mp hsm
  have hmap : Q.primeCompl.map e.toRingEquiv.toRingHom = P.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      refine ⟨e.symm x, ?_, by simp⟩
      show e (e.symm x) ∉ P
      simpa using hx
  let ε : Localization.AtPrime Q ≃+* Localization.AtPrime P :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime Q) (Localization.AtPrime P)
      e.toRingEquiv hmap
  exact IsRegularLocalRing.of_ringEquiv ε
end

end KLOS.Bertini.SmoothCI.R1Gen

end
