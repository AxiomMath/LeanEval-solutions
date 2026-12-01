module

public import LeanEval.Ore.Sporadic.B3B.Model

/-!
# B3B model: induction principle for `S = ⟨gS0, gS1⟩` and the invariance of `frm`

`S_induction`: a property closed under products that holds on `1`, the two generators and their inverses holds on `S`.
`S_frm`: every `x ∈ S` satisfies `x * frm * xᵀ = frm` (the row-vector form `v frm wᵀ` is preserved).
-/

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 0

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

abbrev G8 : Type := GL (Fin 8) (ZMod 3)

theorem S_induction {P : G8 → Prop} (h1 : P 1) (hmul : ∀ x y, P x → P y → P (x * y))
    (h0 : P gS0) (h0i : P gS0⁻¹) (h1' : P gS1) (h1i : P gS1⁻¹) : ∀ x ∈ S, P x := by
  intro x hx
  have key : P x ∧ P x⁻¹ := by
    refine Subgroup.closure_induction (p := fun x _ => P x ∧ P x⁻¹) ?_ ⟨h1, by simpa using h1⟩ ?_ ?_ hx
    · intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact ⟨h0, h0i⟩
      · exact ⟨h1', h1i⟩
    · intro y z _ _ hy hz
      refine ⟨hmul _ _ hy.1 hz.1, ?_⟩
      rw [mul_inv_rev]
      exact hmul _ _ hz.2 hy.2
    · intro y _ hy
      exact ⟨hy.2, by simpa using hy.1⟩
  exact key.1

/-- `frm` is preserved by `S` (row-vector action) -/
@[expose] def FrmInv (x : G8) : Prop := (x : Mat8) * frm * (x : Mat8).transpose = frm

theorem S_frm : ∀ x ∈ S, FrmInv x := by
  refine S_induction ?_ ?_ ?_ ?_ ?_ ?_
  · unfold FrmInv; simp
  · intro x y hx hy
    unfold FrmInv at *
    rw [Units.val_mul, Matrix.transpose_mul]
    calc (x : Mat8) * (y : Mat8) * frm * ((y : Mat8).transpose * (x : Mat8).transpose)
        = (x : Mat8) * ((y : Mat8) * frm * (y : Mat8).transpose) * (x : Mat8).transpose := by
          simp only [Matrix.mul_assoc]
      _ = frm := by rw [hy, hx]
  all_goals (unfold FrmInv; decide +kernel)

end CFSG.LeanEval.Ore.B3B
