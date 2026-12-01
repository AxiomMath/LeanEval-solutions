module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaMinus.Defs
public import LeanEval.Ore.Lie.POmegaMinus.Embed
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin
public import Mathlib.Data.Matrix.Mul

/-!
# Ω⁻ induction step (sub-lemma 2, skeleton)
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- Induction step: commutators in the smaller group pass to the bigger one. -/
theorem commutator_of_embed {m : ℕ} {K : Type} [Field K] {b c : K}
    (φ : OmegaM m K b c →* OmegaM (m + 1) K b c) {h : OmegaM m K b c}
    (hh : h ∈ commutatorSet (OmegaM m K b c)) : φ h ∈ commutatorSet (OmegaM (m + 1) K b c) := by
  obtain ⟨a, b', hab⟩ := mem_commutatorSet_iff.1 hh
  exact mem_commutatorSet_iff.2 ⟨φ a, φ b', by rw [← map_commutatorElement, hab]⟩

end CFSG.LeanEval.Ore.OmegaMinus
