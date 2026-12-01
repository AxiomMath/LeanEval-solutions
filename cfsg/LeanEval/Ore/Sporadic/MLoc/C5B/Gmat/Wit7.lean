module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.WitGlue
public import LeanEval.Ore.Sporadic.MLoc.C5B.Gmat.IdW78

/-!
# B5B-3 witnesses for the class `k = 7`

Explicit pairs `α, β ∈ C(v'')` with `⁅α, β⁆ = gz ^ j * repGm 7` (`j = 1..4`), found in `Co₁`-level search
(`tools/c5bwit`: commutator in `C_{Co₁}(v̄'')`, lifted to `G_x0 = 2^(1+24).Co₁` and corrected along `Q_x0`) and
certified by KDense chains (`KdW7_*`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B.Gmat

open CFSG.Monster CFSG.Monster.AxisCount CFSG.Monster.Existence CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Open CFSG.Monster.Generated CFSG.LeanEval.Ore.M.NonReal
open CFSG.LeanEval.Ore.M.C5B CFSG.LeanEval.Ore.M.C5B.B5B

attribute [local instance] commutatorElement

set_option maxRecDepth 100000

theorem comm_of_eq7 {α β R : Gmat} (h : α * β = R * (β * α)) : ⁅α, β⁆ = R := by
  rw [commutatorElement_def, h]; group

theorem wit_7_1 : ∃ α β : Gmat, α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ 1 * repGm 7 ∨ ⁅α, β⁆ = gz ^ 1 * repGm 7 * gw Id.c5_vpp) := by
  have hA := hwA_7_1; have hB := hwB_7_1; have hC := hwC_7_1
  simp only [prodG_cons, prodG_nil, mul_one] at hA hB hC
  have hz : gz ^ 1 = gw zW := gz_pow 1 (by norm_num)
  have hv : gw Id.c5_vpp = gw vppW := rfl
  refine ⟨gw al7_1W, gw be7_1W, by rw [hv]; exact hA, by rw [hv]; exact hB, ?_⟩
  rw [hz, repGm_eq_7, hv]
  left
  apply comm_of_eq7
  simpa [mul_assoc] using hC

theorem wit_7_2 : ∃ α β : Gmat, α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ 2 * repGm 7 ∨ ⁅α, β⁆ = gz ^ 2 * repGm 7 * gw Id.c5_vpp) := by
  have hA := hwA_7_2; have hB := hwB_7_2; have hC := hwC_7_2
  simp only [prodG_cons, prodG_nil, mul_one] at hA hB hC
  have hz : gz ^ 2 = gw zp2W := gz_pow 2 (by norm_num)
  have hv : gw Id.c5_vpp = gw vppW := rfl
  refine ⟨gw al7_2W, gw be7_2W, by rw [hv]; exact hA, by rw [hv]; exact hB, ?_⟩
  rw [hz, repGm_eq_7, hv]
  left
  apply comm_of_eq7
  simpa [mul_assoc] using hC

theorem wit_7_3 : ∃ α β : Gmat, α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ 3 * repGm 7 ∨ ⁅α, β⁆ = gz ^ 3 * repGm 7 * gw Id.c5_vpp) := by
  have hA := hwA_7_3; have hB := hwB_7_3; have hC := hwC_7_3
  simp only [prodG_cons, prodG_nil, mul_one] at hA hB hC
  have hz : gz ^ 3 = gw zp3W := gz_pow 3 (by norm_num)
  have hv : gw Id.c5_vpp = gw vppW := rfl
  refine ⟨gw al7_3W, gw be7_3W, by rw [hv]; exact hA, by rw [hv]; exact hB, ?_⟩
  rw [hz, repGm_eq_7, hv]
  left
  apply comm_of_eq7
  simpa [mul_assoc] using hC

theorem wit_7_4 : ∃ α β : Gmat, α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ 4 * repGm 7 ∨ ⁅α, β⁆ = gz ^ 4 * repGm 7 * gw Id.c5_vpp) := by
  have hA := hwA_7_4; have hB := hwB_7_4; have hC := hwC_7_4
  simp only [prodG_cons, prodG_nil, mul_one] at hA hB hC
  have hz : gz ^ 4 = gw zp4W := gz_pow 4 (by norm_num)
  have hv : gw Id.c5_vpp = gw vppW := rfl
  refine ⟨gw al7_4W, gw be7_4W, by rw [hv]; exact hA, by rw [hv]; exact hB, ?_⟩
  rw [hz, repGm_eq_7, hv]
  left
  apply comm_of_eq7
  simpa [mul_assoc] using hC

/-- commutator witnesses for the class `7` -/
theorem wit_7 (j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < 5) : ∃ α β : Gmat,
    α * gw Id.c5_vpp = gw Id.c5_vpp * α ∧ β * gw Id.c5_vpp = gw Id.c5_vpp * β ∧
    (⁅α, β⁆ = gz ^ j * repGm 7 ∨ ⁅α, β⁆ = gz ^ j * repGm 7 * gw Id.c5_vpp) := by
  interval_cases j
  · exact wit_7_1
  · exact wit_7_2
  · exact wit_7_3
  · exact wit_7_4

end CFSG.LeanEval.Ore.M.C5B.Gmat
