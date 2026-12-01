module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic

set_option maxSynthPendingDepth 3

/-!
# Components of a base change as integral varieties (definitions; book 10.1.15)

For `f : X ⟶ Spec k`, a field extension `K/k` and an irreducible component `C` of
`X_K = X ×_k K`, the reduced induced subscheme `Y = C_red` with its closed immersion `ι : Y ⟶ X_K`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample CategoryTheory.Limits

universe u

namespace KLOS.Bertini.CM

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  (K : Type u) [Field K] [Algebra k K]

/-- The base change `X_K`. -/
abbrev XK : Scheme.{u} := pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))

/-- The projection `X_K ⟶ X`. -/
abbrev pX : XK f K ⟶ X := pullback.fst _ _

/-- The structure morphism `X_K ⟶ Spec K`. -/
abbrev qK : XK f K ⟶ Spec (.of K) := pullback.snd _ _

variable {f K}

/-- An irreducible component of `X_K` as a reduced subscheme. -/
abbrev compSub (C : Set (XK f K)) (hC : IsClosed C) : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC⟩ : TopologicalSpace.Closeds (XK f K))).subscheme

/-- The closed immersion `C_red ⟶ X_K`. -/
abbrev compι (C : Set (XK f K)) (hC : IsClosed C) : compSub C hC ⟶ XK f K :=
  (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC⟩ : TopologicalSpace.Closeds (XK f K))).subschemeι

/-- The structure morphism of `C_red` over `K`. -/
abbrev compHom (C : Set (XK f K)) (hC : IsClosed C) : compSub C hC ⟶ Spec (.of K) :=
  compι C hC ≫ qK f K

/-- The composite `C_red ⟶ X`. -/
abbrev compToX (C : Set (XK f K)) (hC : IsClosed C) : compSub C hC ⟶ X :=
  compι C hC ≫ pX f K

theorem isClosed_of_mem (C : Set (XK f K)) (hC : C ∈ irreducibleComponents (XK f K)) :
    IsClosed C := isClosed_of_mem_irreducibleComponents C hC

theorem range_compι (C : Set (XK f K)) (hC : IsClosed C) :
    Set.range (compι C hC).base = C := by
  simpa using Scheme.IdealSheafData.range_subschemeι_vanishingIdeal
    (⟨C, hC⟩ : TopologicalSpace.Closeds (XK f K))

theorem compSub_isIntegral (C : Set (XK f K)) (hC : C ∈ irreducibleComponents (XK f K)) :
    IsIntegral (compSub C (isClosed_of_mem C hC)) :=
  StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible _
    hC.1

example [IsProper f] (C : Set (XK f K)) (hC : IsClosed C) : IsProper (compHom C hC) := by
  infer_instance

end KLOS.Bertini.CM

end
