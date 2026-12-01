module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# A local subring of the fraction field of a Dedekind domain is a valuation ring

If `C` is a Dedekind domain with fraction field `L` and `R ⊆ L` is a local subring containing
`C` whose maximal ideal meets `C` nontrivially, then `R` is a valuation ring of `L`.
-/

@[expose] public noncomputable section

namespace KLOS.Pencils

theorem valuationRing_of_dedekind {C L : Type*} [CommRing C] [IsDomain C] [IsDedekindDomain C]
    [Field L] [Algebra C L] [IsFractionRing C L] (R : Subring L) [IsLocalRing R]
    (hC : ∀ c : C, algebraMap C L c ∈ R) (c0 : C) (hc0 : c0 ≠ 0)
    (hnu : ¬ IsUnit (⟨algebraMap C L c0, hC c0⟩ : R)) :
    ∀ z : L, z ∈ R ∨ z⁻¹ ∈ R := by
  let φ : C →+* R := (algebraMap C L).codRestrict R hC
  let q : Ideal C := (IsLocalRing.maximalIdeal R).comap φ
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hq : q ≠ ⊥ := by
    intro h
    have : c0 ∈ q := by
      show φ c0 ∈ IsLocalRing.maximalIdeal R
      exact hnu
    rw [h] at this
    exact hc0 (by simpa using this)
  let v : IsDedekindDomain.HeightOneSpectrum C := ⟨q, inferInstance, hq⟩
  -- elements outside `q` become units of `R`
  have hunit : ∀ d : C, d ∉ q → ∃ u ∈ R, algebraMap C L d * u = 1 := by
    intro d hd
    have : IsUnit (φ d) := by
      by_contra h
      exact hd h
    obtain ⟨u, hu⟩ := this.exists_right_inv
    refine ⟨u.1, u.2, ?_⟩
    have := congrArg Subtype.val hu
    simpa [φ] using this
  intro z
  obtain ⟨n, d, h⟩ := IsDedekindDomain.HeightOneSpectrum.exists_primeCompl_mul_eq_or_mul_eq v z
  obtain ⟨u, huR, hu⟩ := hunit d.1 d.2
  have hd0 : algebraMap C L d ≠ 0 := fun h0 => by simp [h0] at hu
  rcases h with h | h
  · left
    have : z = algebraMap C L n * u := by
      calc z = z * (algebraMap C L d * u) := by rw [hu, mul_one]
        _ = algebraMap C L n * u := by rw [← mul_assoc, h]
    rw [this]
    exact R.mul_mem (hC n) huR
  · right
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at h
      exact hd0 h.symm
    have : z⁻¹ = algebraMap C L n * u := by
      field_simp
      rw [h, hu]
    rw [this]
    exact R.mul_mem (hC n) huR

end KLOS.Pencils

end
