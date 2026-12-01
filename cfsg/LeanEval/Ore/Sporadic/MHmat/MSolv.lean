module

public import LeanEval.Ore.Sporadic.MHmat.MTab
public import LeanEval.Ore.Sporadic.Local.BA.Solv

/-!
# M H-Hmat: the pairing `gTM` is nondegenerate (solvability of `cross gTM · w = u`)
-/

public section

namespace CFSG.LeanEval.Ore.M

open CFSG.LeanEval.Ore.Sporadic.Local CFSG.LeanEval.Ore.Sporadic.Local.XCalc Matrix

/-- the matrix of `gTM` over `F₂` -/
@[expose] def gMM : Matrix (Fin 24) (Fin 24) (ZMod 2) := Matrix.of fun i j => if gTM i j then 1 else 0

@[expose] def gMiM : Matrix (Fin 24) (Fin 24) (ZMod 2) :=
  Matrix.of fun i j => if (ginvMLit.getD i 0).testBit j then 1 else 0

theorem gMM_mul_gMiM : gMM * gMiM = 1 := by
  decide +kernel

theorem gMiM_mul_gMM : gMiM * gMM = 1 := by
  decide +kernel

theorem hsolv_gTM (u : Fin 24 → Bool) :
    ∃ w : Fin 24 → Bool, ∀ j, cross gTM (List.finRange 24) w j = u j := by
  set u' : Fin 24 → ZMod 2 := fun j => if u j then 1 else 0 with hu'
  set v : Fin 24 → ZMod 2 := u' ᵥ* gMiM with hv
  have hc : ∀ x : ZMod 2, (if decide (x = 1) then 1 else 0 : ZMod 2) = x := by decide
  refine ⟨fun i => decide (v i = 1), fun j => ?_⟩
  have h1 : (fun i => (if decide (v i = 1) then 1 else 0 : ZMod 2)) = v := funext fun i => hc _
  have hinv : gMiM * gMM = 1 := gMiM_mul_gMM
  have h2 := CFSG.LeanEval.Ore.Sporadic.Local.BA.cross_cast gTM (fun i => decide (v i = 1)) j (List.finRange 24)
  rw [← Fin.sum_univ_def] at h2
  have h3 : (∑ i, (if decide (v i = 1) then 1 else 0 : ZMod 2) * (if gTM i j then 1 else 0)) =
      (v ᵥ* gMM) j := by
    simp only [Matrix.vecMul, dotProduct, gMM, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [hc]
  have h4 : v ᵥ* gMM = u' := by
    rw [hv, Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
  rw [h3, h4] at h2
  revert h2
  simp only [hu']
  cases u j <;> cases cross gTM (List.finRange 24) (fun i => decide (v i = 1)) j <;> decide

end CFSG.LeanEval.Ore.M
