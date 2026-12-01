module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.DominantPrimeCycle
public import StacksFrontier.AlgebraicGeometry.Chow.Setup.JacobsonDimension

set_option maxSynthPendingDepth 3

/-!
# Dimension of the closure of a point as a relative dimension (helper for `Picard/Hodge`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow

universe u

namespace KLOS

variable {k : Type u} [Field k]

theorem dim_integralComponentAt_eq_relativeDimension {A : Scheme.{u}} (p : A ⟶ Spec (.of k))
    [LocallyOfFiniteType p] (x : A) :
    topologicalKrullDim (integralComponentAt x).subscheme =
      (relativeDimension (fieldChowSituation k).dimensionFunction p x).toNat := by
  have hδ : ∀ s : (fieldChowSituation k).S, IsClosed ({s} : Set (fieldChowSituation k).S) →
      (fieldChowSituation k).dimensionFunction s = 0 := fun _ _ => rfl
  have : JacobsonSpace (fieldChowSituation k).S :=
    inferInstanceAs (JacobsonSpace (Spec (.of k)))
  haveI : IsIntegral (integralComponentAt x).subscheme := isIntegral_integralComponentAt x
  have h := topologicalKrullDim_eq_relativeDimension_toNat (fieldChowSituation k) hδ p
    (integralComponentAt x).subschemeι (genericPoint (integralComponentAt x).subscheme)
    (genericPoint_spec _)
  have e : (integralComponentAt x).subschemeι.base
      (genericPoint (integralComponentAt x).subscheme) = x :=
    genericPointOf_integralComponentAt x
  rwa [e] at h

end KLOS

end
