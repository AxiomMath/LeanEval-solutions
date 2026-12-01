module

public import LeanEval.Ore.Sporadic.CertKitFast.Data

/-!
# CertKitFast: `coverOKL` follows from `decompOKL` (no quadratic check needed)
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

namespace CertData
variable (D : CertData)

theorem coverLevel_of_decompLevel (i : ℕ) (h : D.decompLevel i = true) : D.coverLevel i = true := by
  unfold CertData.decompLevel at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  unfold CertData.coverLevel
  rw [List.all_eq_true]
  intro q hq
  rw [h1] at hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
  rw [List.any_eq_true]
  refine ⟨t, ht, ?_⟩
  rw [Bool.and_eq_true]
  refine ⟨beq_self_eq_true _, ?_⟩
  have := h3 t ht
  simpa [List.all_eq_true] using this

theorem coverOKL_of_decompOKL (h : D.decompOKL = true) : D.coverOKL = true := by
  unfold CertData.decompOKL at h
  rw [Bool.and_eq_true] at h
  unfold CertData.coverOKL
  rw [List.all_eq_true] at h ⊢
  intro i hi
  exact D.coverLevel_of_decompLevel i (h.1 i hi)

end CertData

end CFSG.LeanEval.Ore.CertKitFast
