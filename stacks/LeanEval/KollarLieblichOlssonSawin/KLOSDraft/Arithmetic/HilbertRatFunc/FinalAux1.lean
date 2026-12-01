module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertRatFunc.Setup

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas for `irreducible_of_transitive`
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

/-- A polynomial whose image under an injective, unit-reflecting ring map is a unit is a unit. -/
theorem isUnit_of_isUnit_map {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) (hu : ∀ r, IsUnit (f r) → IsUnit r)
    (p : R[X]) (h : IsUnit (p.map f)) : IsUnit p := by
  have hdeg : p.natDegree = 0 := by
    rw [← natDegree_map_eq_of_injective hf p]; exact natDegree_eq_zero_of_isUnit h
  rw [eq_C_of_natDegree_eq_zero hdeg] at h ⊢
  rw [Polynomial.map_C, isUnit_C] at h
  exact isUnit_C.mpr (hu _ h)

/-- If `a * b = ∏ P i` is squarefree with all `P i` irreducible and all dividing `a`, then `b` is
a unit. -/
theorem isUnit_of_forall_dvd {M : Type*} [CommRing M] [IsDomain M] [UniqueFactorizationMonoid M]
    {ι : Type*} (s : Finset ι) (P : ι → M) (hirr : ∀ i ∈ s, Irreducible (P i)) (a b : M)
    (hab : a * b = ∏ i ∈ s, P i) (hsq : Squarefree (a * b)) (hdiv : ∀ i ∈ s, P i ∣ a) :
    IsUnit b := by
  by_contra hb
  have hb0 : b ≠ 0 := by rintro rfl; exact hsq.ne_zero (mul_zero a)
  obtain ⟨π, hπ, hπb⟩ := WfDvdMonoid.exists_irreducible_factor hb hb0
  have hπp : Prime π := hπ.prime
  obtain ⟨i, hi, hπi⟩ := (hπp.dvd_finset_prod_iff P).mp (hab ▸ dvd_mul_of_dvd_right hπb a)
  have hπa : π ∣ a := hπi.trans (hdiv i hi)
  exact hπ.not_isUnit (hsq π (mul_dvd_mul hπa hπb))

end KLOS.HilbertRatFunc

end
