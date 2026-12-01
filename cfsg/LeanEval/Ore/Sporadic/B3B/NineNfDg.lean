module

public import LeanEval.Ore.Sporadic.B3B.NineNfDef

/-!
# 9-layer: soundness of the normal-form records
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem dgAdd_ofF (f g : Fin 8 → Fin 8 → ℕ) :
    dgAdd (ofF f) (ofF g) = ofF fun i j => (f i j + g i j) % 3 := by
  unfold dgAdd ofF
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_ofFn]
    apply List.ext_getElem <;> simp

theorem dgAdd_sound {A B : Dg} (hA : WF A) (hB : WF B) :
    WF (dgAdd A B) ∧ toMat (dgAdd A B) = toMat A + toMat B := by
  obtain ⟨f, hf, rfl⟩ := WF_ofF_eq hA
  obtain ⟨g, hg, rfl⟩ := WF_ofF_eq hB
  rw [dgAdd_ofF]
  refine ⟨WF_ofF _ fun i j => Nat.mod_lt _ (by norm_num), ?_⟩
  ext i j
  simp [toMat_ofF, ZMod.natCast_mod]

theorem toMat_idD : toMat idD = 1 := by decide +kernel

/-- the vector of digits of `u` -/
@[expose] def vecOfV (u : V) : Vl := vecF fun i => (u i).val

theorem WFv_vecOfV (u : V) : WFv (vecOfV u) := WFv_vecF _ fun i => ZMod.val_lt _

theorem toVec_vecOfV (u : V) : toVec (vecOfV u) = u := by
  unfold vecOfV
  rw [toVec_vecF]
  funext i
  simp

end CFSG.LeanEval.Ore.B3B
