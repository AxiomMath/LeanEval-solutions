module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Reduction
public import CFSG.Assembly.InCatalogConverse
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Mann–Shalev growth: sporadic socles (finite)
-/

@[expose] public section

namespace NikolovSegal.MS

open TauCeti

universe u

/-- Sporadic socles: `|Aut s|` is bounded, so `|A| ≤ B` and `socleCountBound_of_card_le`
applies. -/
theorem socleCountBound_sporadic : ∃ C : ℕ, ∀ s : SporadicName,
    SocleCountBound C (ULift.{u} s.Group) := by
  classical
  have hfin : ∀ s : SporadicName, Finite s.Group := fun s =>
    (CFSG.Assembly.index_finite_simple (.sporadic s)).1
  have hfa : ∀ s : SporadicName, Finite (MulAut s.Group) := fun s => by
    haveI := hfin s
    exact Finite.of_injective (fun f : MulAut s.Group => (f : s.Group → s.Group))
      DFunLike.coe_injective
  refine ⟨Finset.univ.sup fun s : SporadicName => Nat.card (MulAut s.Group), fun s => ?_⟩
  apply socleCountBound_of_card_le
  intro A _ _ S' hS ⟨e⟩
  haveI := hfa s
  let e' : S' ≃* s.Group := e.trans MulEquiv.ulift
  have hinj : Function.Injective
      (fun f : MulAut S' => (e'.symm.trans (f.trans e') : MulAut s.Group)) := by
    intro f g h
    ext x
    have := congrArg (fun k : MulAut s.Group => k (e' x)) h
    simpa using this
  refine (card_le_card_mulAut_of_isASSocle hS).trans ((Nat.card_le_card_of_injective _ hinj).trans ?_)
  exact Finset.le_sup (f := fun s : SporadicName => Nat.card (MulAut s.Group)) (Finset.mem_univ s)

end NikolovSegal.MS
