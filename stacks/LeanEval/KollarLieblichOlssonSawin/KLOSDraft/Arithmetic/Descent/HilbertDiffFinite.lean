module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertSetBasic

set_option maxSynthPendingDepth 3

/-!
# A Hilbert set minus a finite set is a Hilbert set
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- A Hilbert set minus a finite set is (contains) a Hilbert set. -/
theorem IsHilbertSet.diff_finite {k : Type*} [Field k] {H : Set k} (h : IsHilbertSet H)
    {Z : Set k} (hZ : Z.Finite) : IsHilbertSet (H \ Z) := by
  obtain ⟨m, f, g, hg, hf, hsub⟩ := h
  obtain ⟨g₁, hg₁, hg₁Z⟩ := exists_poly_avoiding_basic Z hZ
  refine ⟨m, f, g * g₁, mul_ne_zero hg hg₁, hf, ?_⟩
  rintro a ⟨hga, ha⟩
  rw [eval_mul, mul_ne_zero_iff] at hga
  exact ⟨hsub ⟨hga.1, ha⟩, hg₁Z a hga.2⟩

end KLOS.Descent

end
