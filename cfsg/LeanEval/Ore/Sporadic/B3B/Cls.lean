module

public import LeanEval.Ore.Sporadic.B3B.Induct

/-!
# B3B model: certificates "covered by a conjugate of `j0`" and "conjugate to a residual representative"

`covered_of_comm`: `p ∈ S` with a matrix `Jm` that commutes with `p` and is `B j̄0 B⁻¹` (`Jm * B = B * j̄0`, `B` a word)
makes `(0,p)` covered.  `resid_of`: `p * B = B * r` gives a model conjugator from `(0,p)` to `(0,r)`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 400000

public section

namespace CFSG.LeanEval.Ore.B3B.H3a

open scoped Matrix

@[expose] def wordS (w : List ℕ) : S := ⟨wordGL w, wordGL_mem w⟩
@[expose] def Wm (w : List ℕ) : Mat8 := ((wordGL w : G8) : Mat8)

theorem act_zero' (A : S) : act A 0 = 0 := act_zero A

theorem mod_conj_zero (b p : S) : (⟨0, b⟩ : Mod) * ⟨0, p⟩ * (⟨0, b⟩ : Mod)⁻¹ = ⟨0, b * p * b⁻¹⟩ := by
  simp only [Mod.mul_def, Mod.inv_def, act_zero, add_zero, zero_add, neg_zero]

theorem S_ext {a b : S} (h : ((a : G8) : Mat8) = ((b : G8) : Mat8)) : a = b :=
  Subtype.ext (Units.ext h)

theorem covered_of_comm {p : S} {B : List ℕ} {Jm : Mat8}
    (hJ : Jm * Wm B = Wm B * ((j0bar : S) : G8)) (hc : ((p : G8) : Mat8) * Jm = Jm * ((p : G8) : Mat8)) :
    Covered ⟨0, p⟩ := by
  refine ⟨⟨0, wordS B⟩, ?_⟩
  have hj : (⟨0, wordS B⟩ : Mod) * j0 * (⟨0, wordS B⟩ : Mod)⁻¹ = ⟨0, wordS B * j0bar * (wordS B)⁻¹⟩ := by
    unfold j0; exact mod_conj_zero _ _
  rw [hj]
  have hmat : (((wordS B * j0bar * (wordS B)⁻¹ : S) : G8) : Mat8) = Jm := by
    have hB : (((wordS B : S) : G8) : Mat8) = Wm B := rfl
    have hinv : (((wordS B : S) : G8) : Mat8) * ((((wordS B)⁻¹ : S) : G8) : Mat8) = 1 := by
      rw [← Units.val_mul]
      simp
    calc (((wordS B * j0bar * (wordS B)⁻¹ : S) : G8) : Mat8)
        = Wm B * ((j0bar : S) : G8) * ((((wordS B)⁻¹ : S) : G8) : Mat8) := by
          simp only [Subgroup.coe_mul, Units.val_mul]; rfl
      _ = Jm * Wm B * ((((wordS B)⁻¹ : S) : G8) : Mat8) := by rw [hJ]
      _ = Jm := by
          rw [Matrix.mul_assoc]; rw [← hB, hinv, Matrix.mul_one]
  have hcomm : p * (wordS B * j0bar * (wordS B)⁻¹) = (wordS B * j0bar * (wordS B)⁻¹) * p := by
    apply S_ext
    simp only [Subgroup.coe_mul, Units.val_mul] at hmat ⊢
    rw [hmat]
    exact hc
  show Commute (⟨0, p⟩ : Mod) ⟨0, wordS B * j0bar * (wordS B)⁻¹⟩
  unfold Commute SemiconjBy
  simp only [Mod.mul_def, act_zero, add_zero]
  rw [hcomm]

theorem resid_of {p r : S} {B : List ℕ}
    (h : ((p : G8) : Mat8) * Wm B = Wm B * ((r : G8) : Mat8)) :
    ∃ m : Mod, m * ⟨0, p⟩ * m⁻¹ = ⟨0, r⟩ := by
  refine ⟨⟨0, (wordS B)⁻¹⟩, ?_⟩
  have hS : p * wordS B = wordS B * r := by
    apply S_ext
    simp only [Subgroup.coe_mul, Units.val_mul]
    exact h
  have hinv : (⟨0, (wordS B)⁻¹⟩ : Mod)⁻¹ = ⟨0, wordS B⟩ := by
    simp only [Mod.inv_def, act_zero, neg_zero, inv_inv]
  have hc : (wordS B)⁻¹ * p = r * (wordS B)⁻¹ := by
    calc (wordS B)⁻¹ * p = (wordS B)⁻¹ * (p * wordS B) * (wordS B)⁻¹ := by group
      _ = (wordS B)⁻¹ * (wordS B * r) * (wordS B)⁻¹ := by rw [hS]
      _ = r * (wordS B)⁻¹ := by group
  rw [hinv]
  simp only [Mod.mul_def, act_zero, add_zero, zero_add]
  rw [show (wordS B)⁻¹ * p * wordS B = r from by
    calc (wordS B)⁻¹ * p * wordS B = r * (wordS B)⁻¹ * wordS B := by rw [hc]
      _ = r := by group]

end CFSG.LeanEval.Ore.B3B.H3a
