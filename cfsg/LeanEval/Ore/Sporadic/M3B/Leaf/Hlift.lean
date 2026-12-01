module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.BridgeHolds
public import LeanEval.Ore.Sporadic.M3B.HLift
public import LeanEval.Ore.Sporadic.M3B.StepTM
public import LeanEval.Ore.Sporadic.M3B.Leaf.HliftAbs

/-!
# M-3B leaf `leaf_hlift`

Every element of `rhoH0.range` is the image of an element of `H0` commuting with `zH0` (input of `KerQ.ker_rhoH0`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.Generated

set_option maxRecDepth 100000

theorem QQ_le_H0' : QQ ≤ H0 := by
  rw [QQ, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨QQ_le_tbL (tbq_mem i), mem_centralizer_iff'.2 (tbq_act i)⟩

theorem QQ_odd : ∀ q ∈ QQ, q ^ (2 * 797161 + 1) = 1 := by
  intro q hq
  have h := (orderOf_dvd_iff_pow_eq_one).1 (orderOf_dvd_of_QQ hq)
  rw [show 2 * 797161 + 1 = 3 ^ 13 by norm_num]
  exact h

theorem QQ_comm_gen (z : Gmat) (hz : z ∈ tbL) (hzz : z * z = 1) {x : Gmat} (hx : x ∈ QQ) :
    x * z * x⁻¹ * z ∈ QQ := by
  have hi' : x⁻¹ ∈ Subgroup.closure (Set.range tbq) := Subgroup.inv_mem _ hx
  have h1 : z⁻¹ * x⁻¹ * z ∈ Subgroup.closure (Set.range tbq) := tbL_conj z hz x⁻¹ hi'
  have h2 : z⁻¹ = z := inv_eq_of_mul_eq_one_left hzz
  rw [h2] at h1
  have : x * (z * x⁻¹ * z) ∈ QQ := Subgroup.mul_mem _ hx h1
  simpa [mul_assoc] using this

theorem leaf_hgen : ∀ s ∈ H0gens, s * zH0 * s⁻¹ * zH0 ∈ QQ := by
  intro s hs
  rcases (show s ∈ ({tbb₂, tbb₁ ^ 2, tbb₁ * tbb₂ * tbb₁⁻¹} : Set Gmat) ∪ Set.range tbq from hs) with
    (rfl | rfl | rfl) | ⟨i, rfl⟩
  · exact hq_tbb2
  · simpa [pow_two] using hq_tbb1sq
  · exact hq_tbb1b2b1i
  · exact QQ_comm_gen zH0 (zH0_mem bridge_holds).1 zH0_sq (tbq_mem i)

/-- Every element of `rhoH0.range` is the image of an element of `H0` commuting with `zH0` (input of `KerQ.ker_rhoH0`). -/
theorem leaf_hlift :
    ∀ g ∈ rhoH0.range, ∃ c : H0, c * (⟨zH0, zH0_mem bridge_holds⟩ : H0) =
      (⟨zH0, zH0_mem bridge_holds⟩ : H0) * c ∧ rhoH0 c = g := by
  intro g ⟨y, hy⟩
  have hzH : zH0 ∈ H0 := zH0_mem bridge_holds
  have hmem := lift_to_centralizer (H := H0) (S := H0gens) H0_eq_closure hzH zH0_sq QQ_le_H0' QQ_odd
    rhoH0 (fun q hq hQ => by rw [rhoH0_apply ⟨q, hq⟩ hq.1]; exact rhoL_q q hQ) leaf_hgen y
  obtain ⟨c, hc, h⟩ := hmem
  exact ⟨c, hc, hy ▸ h⟩

end CFSG.LeanEval.Ore.M3B
