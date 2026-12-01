module

public import Mathlib.RingTheory.OrderOfVanishing.Basic

set_option maxSynthPendingDepth 3

/-!
# Lengths of `R/(g^m, J)` for a prime `J`
-/

@[expose] public noncomputable section

namespace KLOS.Lift6410.LP

open Ideal

lemma length_span_sup_eq_ord {R : Type*} [CommRing R] (J : Ideal R) (h : R) :
    Module.length R (R ⧸ (Ideal.span {h} ⊔ J)) =
      Ring.ord (R ⧸ J) (Ideal.Quotient.mk J h) := by
  rw [sup_comm]
  have e := (DoubleQuot.quotQuotEquivQuotSupₐ R J (Ideal.span {h})).toLinearEquiv
  rw [← e.length_eq]
  have hm : Ideal.map (Ideal.Quotient.mkₐ R J) (Ideal.span {h}) =
      Ideal.span {Ideal.Quotient.mk J h} := by
    rw [Ideal.map_span]; simp
  unfold Ring.ord
  rw [← hm]
  exact (Module.length_eq_of_surjective (S := R) (R := R ⧸ J)
    (M := (R ⧸ J) ⧸ Ideal.map (Ideal.Quotient.mkₐ R J) (Ideal.span {h}))
    Ideal.Quotient.mk_surjective)

theorem length_span_pow_sup {R : Type*} [CommRing R] (J : Ideal R) [J.IsPrime] (g : R)
    (hg : g ∉ J) (m : ℕ) :
    Module.length R (R ⧸ (Ideal.span {g ^ m} ⊔ J)) =
      m * Module.length R (R ⧸ (Ideal.span {g} ⊔ J)) := by
  rw [length_span_sup_eq_ord, length_span_sup_eq_ord]
  have hne : Ideal.Quotient.mk J g ∈ nonZeroDivisors (R ⧸ J) := by
    apply mem_nonZeroDivisors_of_ne_zero
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  rw [map_pow, Ring.ord_pow hne]
  simp

end KLOS.Lift6410.LP

end
