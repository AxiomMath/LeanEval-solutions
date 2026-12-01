module

public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.LocalRing.Basic

set_option maxSynthPendingDepth 3

/-!
# Principal ideals from principal powers

In a local domain, an ideal whose `m`-th power is a nonzero principal ideal is itself principal.

## Main results
* `KLOS.ideal_isPrincipal_of_pow_eq_span` : if `J ^ m = (g)` with `m ≠ 0`, `g ≠ 0` in a local
  domain `A`, then `J` is principal.
-/

@[expose] public noncomputable section

namespace KLOS

/-- In a local domain, an ideal whose `m`-th power (`m ≥ 1`) is principal and nonzero is
principal. -/
theorem ideal_isPrincipal_of_pow_eq_span {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
    (J : Ideal A) (m : ℕ) (hm : m ≠ 0) (g : A) (hg : g ≠ 0)
    (h : J ^ m = Ideal.span {g}) : J.IsPrincipal := by
  have hmax : {I : Ideal A | I.IsMaximal}.Finite := by
    have : {I : Ideal A | I.IsMaximal} ⊆ {IsLocalRing.maximalIdeal A} := fun I hI =>
      (IsLocalRing.eq_maximalIdeal hI)
    exact (Set.finite_singleton _).subset this
  refine Ideal.IsPrincipal.of_finite_maximals_of_isUnit hmax ?_
  rw [← isUnit_pow_iff hm, ← FractionalIdeal.coeIdeal_pow, h]
  rw [FractionalIdeal.coeIdeal_span_singleton]
  refine isUnit_iff_exists_inv.2 ⟨FractionalIdeal.spanSingleton _ (algebraMap A (FractionRing A) g)⁻¹, ?_⟩
  rw [FractionalIdeal.spanSingleton_mul_spanSingleton, mul_inv_cancel₀, FractionalIdeal.spanSingleton_one]
  simpa using hg

end KLOS

end
