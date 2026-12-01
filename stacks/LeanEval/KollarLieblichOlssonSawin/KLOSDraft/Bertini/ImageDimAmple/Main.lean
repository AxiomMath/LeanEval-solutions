module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.ImageDimAmple.Algebraic

set_option maxSynthPendingDepth 3

/-!
# `ImageDimGE` for ample base point free systems
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.ImageDimAmple

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L]

theorem imageDimGE_of_ample' [IsIntegral X] [IsProper f]
    (hL : Scheme.Modules.IsAmple X L) (V : LinSys f L) [FiniteDimensional k V]
    (hV : IsBaseFree V) (r : ℕ) (hdim : (r : WithBot ℕ∞) ≤ topologicalKrullDim X) :
    ImageDimGE r V := by
  letI := KLOS.functionFieldAlgebra f
  obtain ⟨t, htV, hηt⟩ := hV (genericPoint X)
  have halg := isAlgebraic_adjoin_ratios hL V hV htV hηt
  have hr := le_trdeg_functionField' r hdim (f := f)
  obtain ⟨x, hxS, hxind⟩ := exists_algIndep_of_algebraic (ratios V (t : Γ(L, ⊤))) hr
  exact imageDimGE_of_isRatio_family V htV hηt x hxS hxind

end KLOS.Bertini.ImageDimAmple

end
