module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertQ.Dorge.HilbertIrreducibility
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef

set_option maxSynthPendingDepth 3

/-!
# `ℚ` is Hilbertian

Hilbert's irreducibility theorem for `ℚ`, deduced from the (ported) Dörge-style proof in
`KLOSDraft.Arithmetic.HilbertQ.Dorge.*` (see the credits in those files).
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS

theorem isHilbertian_rat_aux : IsHilbertian ℚ := by
  intro f hirr hdeg _
  have h := KLOS.HilbertQ.hilbert_irreducibility_theorem f hirr hdeg
  have h2 := h.image (f := fun t : ℤ => ((t : ℤ) : ℚ)) Int.cast_injective.injOn
  refine h2.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ht

end KLOS

end
