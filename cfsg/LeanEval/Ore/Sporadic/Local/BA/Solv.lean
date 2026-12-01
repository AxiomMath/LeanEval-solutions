module

public import LeanEval.Ore.Sporadic.Local.BA.Tab
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Fin

/-!
# B-A1: the pairing `gT` is nondegenerate (solvability of `cross gT · w = u`)
-/

public section

namespace CFSG.LeanEval.Ore.Sporadic.Local.BA

open CFSG.LeanEval.Ore.Sporadic.Local.XCalc Matrix

@[expose] def gramInvLit : List ℕ := [723488, 225572, 2697498, 4027892, 1072748, 2326747, 397624, 2109992, 478798, 2717073, 3552024, 69909, 3968730, 3688078, 2728730, 4083744, 3558191, 1410403, 1283400, 1110541, 1029144, 128684]

/-- the matrix of `gT` over `F₂` -/
@[expose] def gM : Matrix (Fin 22) (Fin 22) (ZMod 2) := Matrix.of fun i j => if gT i j then 1 else 0

@[expose] def gMi : Matrix (Fin 22) (Fin 22) (ZMod 2) :=
  Matrix.of fun i j => if (gramInvLit.getD i 0).testBit j then 1 else 0

theorem gM_mul_gMi : gM * gMi = 1 := by
  decide +kernel

theorem gMi_mul_gM : gMi * gM = 1 := by
  decide +kernel

theorem cross_cast {n : ℕ} (g : Fin n → Fin n → Bool) (a : Fin n → Bool) (j : Fin n) :
    ∀ l : List (Fin n), ((if cross g l a j then 1 else 0 : ZMod 2)) =
      (l.map fun i => (if a i then 1 else 0 : ZMod 2) * (if g i j then 1 else 0)).sum
  | [] => by simp [cross]
  | i :: l => by
    have e : cross g (i :: l) a j = xor (a i && g i j) (cross g l a j) := rfl
    rw [e, List.map_cons, List.sum_cons, ← cross_cast g a j l]
    cases a i <;> cases g i j <;> cases cross g l a j <;> decide

theorem hsolv_gT (u : Fin 22 → Bool) :
    ∃ w : Fin 22 → Bool, ∀ j, cross gT (List.finRange 22) w j = u j := by
  set u' : Fin 22 → ZMod 2 := fun j => if u j then 1 else 0 with hu'
  set v : Fin 22 → ZMod 2 := u' ᵥ* gMi with hv
  have hc : ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0 : ZMod 2) = x := by decide
  refine ⟨fun i => decide (v i = 1), fun j => ?_⟩
  have h1 : (fun i => (if decide (v i = 1) then 1 else 0 : ZMod 2)) = v := funext fun i => hc _
  have hinv : gMi * gM = 1 := gMi_mul_gM
  have h2 := cross_cast gT (fun i => decide (v i = 1)) j (List.finRange 22)
  rw [← Fin.sum_univ_def] at h2
  have h3 : (∑ i, (if decide (v i = 1) then 1 else 0 : ZMod 2) * (if gT i j then 1 else 0)) =
      (v ᵥ* gM) j := by
    simp only [Matrix.vecMul, dotProduct, gM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]
  have h4 : v ᵥ* gM = u' := by
    rw [hv, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  rw [h3, h4] at h2
  revert h2
  simp only [hu']
  cases u j <;> cases cross gT (List.finRange 22) (fun i => decide (v i = 1)) j <;> decide

end CFSG.LeanEval.Ore.Sporadic.Local.BA
