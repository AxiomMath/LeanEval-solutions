module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Connectedness in dimension `c` (Hartshorne)

`IsConnectedInDim Y c` : `Y` is *connected in dimension `c`* (Hartshorne, *Complete intersections and
connectedness*, Amer. J. Math. 84 (1962)): `Y ∖ T` is connected for every closed `T ⊆ Y` with
`dim T < c` (so `c(Y) ≥ c` for the connectedness dimension `c(Y)`; `c = 0` means `Y` connected,
`c ≥ 1` implies that `Y` is nonempty, ...).  An irreducible `Y` of dimension `n` is connected in
dimension `n`.

This file only holds the definition (moved here from `Conn/Hartshorne.lean`, so that the proof
files of `hartshorne_ample_section` can use it without importing it) and elementary lemmas.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Bertini

/-- `Y` is connected in dimension `c`: `Y ∖ T` is connected for every closed `T` of dimension `< c`. -/
def IsConnectedInDim (Y : Scheme.{u}) (c : ℕ) : Prop :=
  ∀ T : Set Y, IsClosed T → topologicalKrullDim T < (c : WithBot ℕ∞) → ConnectedSpace ((Tᶜ : Set Y))

/-- Connected in dimension `c` is inherited by smaller `c`. -/
theorem IsConnectedInDim.mono {Y : Scheme.{u}} {c c' : ℕ} (h : IsConnectedInDim Y c) (hcc : c' ≤ c) :
    IsConnectedInDim Y c' := fun T hT hdim =>
  h T hT (hdim.trans_le (by exact_mod_cast hcc))

theorem topologicalKrullDim_empty_lt (X : Type*) [TopologicalSpace X] [IsEmpty X] (c : ℕ) :
    topologicalKrullDim X < (c : WithBot ℕ∞) := by
  have : IsEmpty (TopologicalSpace.IrreducibleCloseds X) :=
    ⟨fun t => (IsEmpty.false (t.2.1.nonempty.some))⟩
  rw [topologicalKrullDim, Order.krullDim_eq_bot_iff.2 this]
  exact WithBot.bot_lt_coe _

/-- Connected in dimension `c` implies connected. -/
theorem IsConnectedInDim.connectedSpace {Y : Scheme.{u}} {c : ℕ} (h : IsConnectedInDim Y c) :
    ConnectedSpace Y := by
  have := h ∅ isClosed_empty (topologicalKrullDim_empty_lt _ c)
  rw [Set.compl_empty] at this
  exact (Homeomorph.Set.univ Y).symm.connectedSpace_iff.mpr this

end KLOS.Bertini

end
