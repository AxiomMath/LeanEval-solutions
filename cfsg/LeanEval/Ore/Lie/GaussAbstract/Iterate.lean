module

public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# The structure-free part of the iteration

`iterate_of_step`: if each relative simple root `j < n` has a *step* (conjugate by an element of `Adj`
so that the invariant `Inv j` improves to `Inv (j+1)`), and the final invariant `Inv n` forces the
torus part to be trivial, then every state `V·T·U` with `Inv 0` is conjugate to `V'·U'`.
This is all that is needed to combine per-orbit steps whose parameter groups are not additive fields
(e.g. the Suzuki-type orbit of ²F₄).
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

theorem iterate_of_step {G : Type*} [Group G] (Adj Neg Pos : Subgroup G) (n : ℕ)
    (Inv : ℕ → G → G → G → Prop)
    (hend : ∀ V T U, Inv n V T U → V ∈ Neg ∧ T = 1 ∧ U ∈ Pos)
    (step : ∀ j, j < n → ∀ V T U, Inv j V T U →
      ∃ kk ∈ Adj, ∃ V' T' U', kk * (V * T * U) * kk⁻¹ = V' * T' * U' ∧ Inv (j + 1) V' T' U') :
    ∀ (m j : ℕ), j + m = n → ∀ V T U : G, Inv j V T U →
      ∃ kk ∈ Adj, ∃ V' U' : G, V' ∈ Neg ∧ U' ∈ Pos ∧ kk * (V * T * U) * kk⁻¹ = V' * U' := by
  intro m
  induction m with
  | zero =>
    intro j hj V T U hI
    have : j = n := by omega
    subst this
    obtain ⟨hV, hT, hU⟩ := hend V T U hI
    subst hT
    exact ⟨1, one_mem _, V, U, hV, hU, by simp⟩
  | succ m ih =>
    intro j hj V T U hI
    obtain ⟨kk, hkk, V', T', U', he, hI'⟩ := step j (by omega) V T U hI
    obtain ⟨kk2, hkk2, V'', U'', hV'', hU'', he2⟩ := ih (j + 1) (by omega) V' T' U' hI'
    refine ⟨kk2 * kk, mul_mem hkk2 hkk, V'', U'', hV'', hU'', ?_⟩
    rw [← he2, ← he]
    group

end CFSG.LeanEval.Ore.GaussAbstract
