module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Setup

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `exists_squarefree_spec`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

/-- A monic polynomial over a domain whose image under an injective map to a field is squarefree
is squarefree. -/
theorem squarefree_of_squarefree_map {R L : Type*} [CommRing R] [IsDomain R] [Field L]
    (χ : R →+* L) (hχ : Function.Injective χ) {p : R[X]} (hp : p.Monic)
    (hsq : Squarefree (p.map χ)) : Squarefree p := by
  intro x hx
  have hu : IsUnit (x.map χ) := hsq _ (by rw [← Polynomial.map_mul]; exact Polynomial.map_dvd χ hx)
  have hdeg : x.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hχ x]; exact natDegree_eq_zero_of_isUnit hu
  rw [eq_C_of_natDegree_eq_zero hdeg] at hx ⊢
  rw [← C_mul, C_dvd_iff_dvd_coeff] at hx
  have h1 := hx p.natDegree
  rw [hp.coeff_natDegree] at h1
  exact isUnit_C.mpr (isUnit_of_mul_isUnit_left (isUnit_of_dvd_one h1))

/-- The resultant of `p` and `p'` commutes with a ring map preserving the relevant degrees. -/
theorem resultant_derivative_map {R S : Type*} [CommRing R] [CommRing S] (χ : R →+* S) (p : R[X])
    (h1 : (p.map χ).natDegree = p.natDegree)
    (h2 : ((derivative p).map χ).natDegree = (derivative p).natDegree) :
    resultant (p.map χ) (derivative (p.map χ)) = χ (resultant p (derivative p)) := by
  rw [← resultant_map_map, derivative_map]
  simp only [h1, h2]

/-- A monic polynomial over a domain with nonzero resultant against its derivative is
squarefree. -/
theorem squarefree_of_resultant_ne_zero {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hp : p.Monic) (hres : resultant p (derivative p) ≠ 0) : Squarefree p := by
  let L := FractionRing R
  let χ : R →+* L := algebraMap R L
  have hχ : Function.Injective χ := IsFractionRing.injective R L
  have h' : resultant (p.map χ) (derivative (p.map χ)) ≠ 0 := by
    rw [resultant_derivative_map χ p (natDegree_map_eq_of_injective hχ _)
      (natDegree_map_eq_of_injective hχ _)]
    exact fun h => hres (hχ (by rw [h, map_zero]))
  have hcop : IsCoprime (p.map χ) (derivative (p.map χ)) := by
    by_contra hc
    exact h' (resultant_eq_zero_iff.mpr ⟨Or.inl (hp.map χ).ne_zero, hc⟩)
  exact squarefree_of_squarefree_map χ hχ hp (Polynomial.Separable.squarefree hcop)

end KLOS.HilbertRatFunc

end
