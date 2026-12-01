module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertSetBasic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RatFuncDatum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertMulti
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Permanence.MvPoly

set_option maxSynthPendingDepth 3

/-!
# Restriction of Hilbert sets from `K(x)` to `K` (Fried–Jarden §13.2)

A one-variable Hilbert set of `K(x)` (`K` of characteristic `0`) contains the image of a Hilbert
set of `K`.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

theorem IsHilbertSet.restrict_ratFunc (L : Type*) [Field L] [CharZero L] {H₁ : Set (RatFunc L)}
    (h : IsHilbertSet H₁) : ∃ H : Set L, IsHilbertSet H ∧ algebraMap L (RatFunc L) '' H ⊆ H₁ := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  obtain ⟨p, bF, hbF, hpirr, hpdeg, -, hmain⟩ := exists_hilbert_datum f hf g hg
  obtain ⟨p0, b, hb, hp0, hp0d, -, hmain2⟩ := datum_ratFunc L p hpirr hpdeg
  have hfin : {c : L | bF.eval (algebraMap L (RatFunc L) c) = 0}.Finite :=
    (finite_setOf_isRoot hbF).preimage (algebraMap L (RatFunc L)).injective.injOn
  obtain ⟨g₂, hg₂, hg₂c⟩ := exists_poly_avoiding_basic _ hfin
  refine ⟨_, isHilbertSet_mk' (m := 1) (fun _ => p0) (b * g₂) (mul_ne_zero hb hg₂)
    (fun _ => ⟨hp0, hp0d⟩) subset_rfl, ?_⟩
  rintro _ ⟨c, ⟨hc, hci⟩, rfl⟩
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hc
  have h1 := hmain2 c hc.1 (hci 0)
  have h2 := hg₂c c hc.2
  exact hsub (hmain _ h2 h1)

end KLOS.Descent

end
