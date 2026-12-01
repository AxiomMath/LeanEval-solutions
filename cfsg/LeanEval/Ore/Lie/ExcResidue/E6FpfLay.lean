module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfCert
public import LeanEval.Ore.Lie.ExcResidue.E64Lev

/-!
# E6(4): layers, degrees and closure checks (all by `decide +kernel`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem parabolicDegree_E6A5 (α : Fin Tag.E6.rank → ℤ) :
    parabolicDegree Tag.E6 (pathSet nodeE6A5) α = α ⟨1, by decide⟩ := by
  rw [← LJ_E6_eq]
  exact parabolicDegree_LJ α

theorem layer_pos_fin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = 1 ↔ α ∈ L1E6) := by
  decide +kernel
theorem layer_pos_sub : ∀ α ∈ L1E6, α ∈ rootFinset Tag.E6 := by decide +kernel
theorem layer_neg_fin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = -1 ↔ α ∈ L1negE6) := by
  decide +kernel
theorem layer_neg_sub : ∀ α ∈ L1negE6, α ∈ rootFinset Tag.E6 := by decide +kernel
theorem layer_pos2_fin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = 2 ↔ α ∈ L2E6) := by
  decide +kernel
theorem layer_pos2_sub : ∀ α ∈ L2E6, α ∈ rootFinset Tag.E6 := by decide +kernel
theorem layer_neg2_fin : ∀ α ∈ rootFinset Tag.E6, (α ⟨1, by decide⟩ = -2 ↔ α ∈ L2negE6) := by
  decide +kernel
theorem layer_neg2_sub : ∀ α ∈ L2negE6, α ∈ rootFinset Tag.E6 := by decide +kernel

theorem nodup_L1 : L1E6.Nodup := by decide +kernel
theorem nodup_L1neg : L1negE6.Nodup := by decide +kernel
theorem nodup_L2 : L2E6.Nodup := by decide +kernel
theorem nodup_L2neg : L2negE6.Nodup := by decide +kernel

theorem deg_pos : ∀ α ∈ L1E6, 1 ≤ α ⟨1, by decide⟩ := by decide +kernel
theorem deg_neg : ∀ α ∈ L1negE6, 1 ≤ -α ⟨1, by decide⟩ := by decide +kernel
theorem deg_pos2 : ∀ α ∈ L2E6, 1 ≤ α ⟨1, by decide⟩ := by decide +kernel
theorem deg_neg2 : ∀ α ∈ L2negE6, 1 ≤ -α ⟨1, by decide⟩ := by decide +kernel

theorem pr_root : ∀ i k : Fin 6, i ≠ k → pathRoot nodeE6A5 i k ∈ rootFinset Tag.E6 := by
  decide +kernel
theorem pr_lev : ∀ i k : Fin 6, i ≠ k → (pathRoot nodeE6A5 i k) ⟨1, by decide⟩ = 0 := by
  decide +kernel

theorem pr_cl_pos : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L1E6,
    (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L1E6) := by
  decide +kernel
theorem pr_cl_neg : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L1negE6,
    (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L1negE6) := by
  decide +kernel
theorem pr_cl_pos2 : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L2E6,
    (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L2E6) := by
  decide +kernel
theorem pr_cl_neg2 : ∀ i k : Fin 6, i ≠ k → ∀ α ∈ L2negE6,
    (pathRoot nodeE6A5 i k + α ∈ rootFinset Tag.E6 ↔ pathRoot nodeE6A5 i k + α ∈ L2negE6) := by
  decide +kernel

/-- every `pathRoot` appearing in the word is one with `i ≠ k` -/
theorem e6idx_mem {R : Type*} [CommRing R] (c : R) {t : Fin 6 × Fin 6 × R}
    (ht : t ∈ e6idx R c) : t.1 ≠ t.2.1 := by
  simp only [e6idx, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> (dsimp only; decide)

end CFSG.LeanEval.Ore.ExcResidue
