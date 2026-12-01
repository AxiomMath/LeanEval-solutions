module

public import LeanEval.Ore.Sporadic.HNCls.Basic
public import LeanEval.Ore.Sporadic.HNCls.Data
public import LeanEval.Ore.Sporadic.HNCls.KW
public import LeanEval.Ore.Sporadic.HNCls.Fix
public import LeanEval.Ore.Sporadic.HNCls.FixAll
public import LeanEval.Ore.Sporadic.HNCls.ConjAll
public import LeanEval.Ore.Sporadic.HNCls.Bridge7
public import LeanEval.Ore.Sporadic.HND.BaseOrd
public import LeanEval.Ore.Sporadic.HNCls.KW

/-!
# HN: interface of the fusion argument (27 classes meeting `K = Stab(x₀) ≅ A₁₂`)

All inputs are proved: `bridge_kW` (A₁₂ ≅ Stab(x₀), Bridge1-7), `hconj_all` (ConjAll), `hkit_all`/`hfix_all`
(FixAll, FixKit) and `hbaseord_all` (HND.BaseOrd). Consequences: centraliser bounds `|C(r_i)| ≤ c_i` and commutator membership
for the 27 classes meeting `A₁₂`.
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix CFSG.LeanEval.Ore.HNA12

theorem jTab_sum : ∀ i, ∑ j ∈ jTab i, (Nat.factorial 12 / 2) / cAj j = fusSumC i := by
  decide +kernel

theorem jTab_nonempty : ∀ i, 0 < fixTabC i → (jTab i).Nonempty := by decide +kernel

theorem fus_pos : ∀ i, 0 < fixTabC i → 0 < ∑ j ∈ jTab i, (Nat.factorial 12 / 2) / cAj j := by
  decide +kernel

theorem fus_num : ∀ i, 0 < fixTabC i →
    fixTabC i * (Nat.factorial 12 / 2) ≤ cTabC i * ∑ j ∈ jTab i, (Nat.factorial 12 / 2) / cAj j := by
  decide +kernel

/-- the point stabiliser is `A₁₂` (Bridge1-7: Local ↔ Faithful models, conjugator `c`, 43 kernel word checks). -/
theorem bridge_kW : Bridge kW := bridge_kW_proof

/-- `hbaseord_all` (kernel order checks, HN-D `HND/BaseOrd.lean`). -/
theorem hbaseord_all : ∀ i, viaBase i = true → wordPerm (rwBase i) ^ ordTabC i = 1 :=
  CFSG.LeanEval.Ore.HND.hbaseord_all'

/-- exact fixed-point numbers of the representatives (derived). -/
theorem hfix_all : ∀ i, Nat.card {x : X // wordPH (repW i) • x = x} = fixTabC i :=
  hfix_of_kit hkit_all hbaseord_all

/-- Exact centraliser bound for the 27 classes meeting `A₁₂`. -/
theorem cent_fusion (i : Fin 54) (h : 0 < fixTabC i) :
    Nat.card (Subgroup.centralizer {wordPH (repW i)}) ≤ cTabC i :=
  cent_le_of_fusion bridge_kW _ (jTab i) (hconj_all i) (fixTabC i) (cTabC i)
    (le_of_eq (hfix_all i)) (fus_pos i h) (fus_num i h)

/-- The representatives of the 27 fusing classes are commutators. -/
theorem comm_fusion (i : Fin 54) (h : 0 < fixTabC i) : wordPH (repW i) ∈ commutatorSet PH := by
  obtain ⟨j, hj⟩ := jTab_nonempty i h
  exact mem_commutatorSet_of_fusion bridge_kW _ j (hconj_all i j hj)

end CFSG.LeanEval.Ore.HNCls
