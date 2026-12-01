module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaMinus.Induction
public import LeanEval.Ore.Lie.POmegaMinus.Stable

/-!
# Ω⁻ small field (q < 4n): split into sorried sub-lemmas

Work on `OmegaM m K b c = Ω⁻_{2m+2}(K)` (`m = n - 1`).  Write `Scal m K` for its scalar matrices.
`CommModScalar m K b c` says every non-scalar `g ∈ Ω` is a commutator of `Ω` up to a scalar, i.e.
`ore` holds for `PΩ⁻_{2m+2}(K)` (this is what `ore_POmegaMinus_smallField` asserts).

Route (Thompson-style induction on `m`, K fixed, `|K| < 4(m+1)`):
* `fixedPair_case` : g has a fixed hyperbolic pair  ⇒ conjugate into the embedded `Ω⁻_{2m}`
  (`conj_into_embed`) ⇒ commutator by induction (`commutator_of_embed`).
* `noFixedPair_case`: g has no fixed hyperbolic pair, non-scalar ⇒ commutator mod scalars
  (Singer-type regular class / indecomposable elements; the genuinely hard, character-theoretic part).
* `base_case` : m = 3 (Ω⁻₈(q)), q < 16.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open

/-- Scalar matrices of the index type `Idx m`. -/
@[expose] def Scal (m : ℕ) (K : Type) [Field K] : Subgroup (Matrix.GeneralLinearGroup (Idx m) K) :=
  StatedScalars (Idx m) K

/-- Every non-scalar element of `Ω⁻_{2m+2}(K)` is a commutator in `Ω⁻_{2m+2}(K)` up to a scalar. -/
@[expose] def CommModScalar (m : ℕ) (K : Type) [Field K] (b c : K) : Prop :=
  ∀ g ∈ OmegaM m K b c, g ∉ Scal m K →
    ∃ z ∈ Scal m K, ∃ x ∈ OmegaM m K b c, ∃ y ∈ OmegaM m K b c, x * y * x⁻¹ * y⁻¹ = g * z

/-- g has a fixed hyperbolic pair. -/
def HasFixedPair (m : ℕ) (K : Type) [Field K] (b c : K) (g : Matrix.GeneralLinearGroup (Idx m) K) : Prop :=
  ∃ e f : Idx m → K, Q m K b c e = 0 ∧ Q m K b c f = 0 ∧ polar (Q m K b c) e f = 1 ∧
    Matrix.mulVec (g : Matrix (Idx m) (Idx m) K) e = e ∧ Matrix.mulVec (g : Matrix (Idx m) (Idx m) K) f = f

end CFSG.LeanEval.Ore.OmegaMinus
