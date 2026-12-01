module

public import LeanEval.Ore.Sporadic.BD.P3A.SideMissing
public import LeanEval.Ore.Sporadic.BD.P3A.SideMain

/-!
# P3A: `P3ABSide zB` from the B-side kernel facts

The kernel facts, `τ` and the class of `ZB` are in `SideMissing.lean` (sorried: the `B/P3A` pipeline
is currently broken, see there).
-/

public section

namespace CFSG.HardMathSupport.Dickson.I271

open CFSG.Monster.B CFSG.Monster.B.TwoA CFSG.Monster.B.TwoA.Amalgam CFSG.Monster.B.Fischer
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen
  CFSG.LeanEval.Ore.P3A CFSG.LeanEval.Ore.Fi22S CFSG.Blueprint CFSG.Monster.Existence
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

attribute [local instance] commutatorElement

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 4000000

theorem wordProd_commute {G : Type*} [Group G] (s C D : G) (hC : C * s = s * C)
    (hD : D * s = s * D) (w : List (ℕ × Bool)) :
    wordProd (img2 C D) w * s = s * wordProd (img2 C D) w := by
  have := wordProd_mem (K := Subgroup.centralizer {s}) (x := img2 C D) (fun i => by
    unfold img2; split
    · exact Subgroup.mem_centralizer_singleton_iff.2 hC
    · exact Subgroup.mem_centralizer_singleton_iff.2 hD) w
  exact Subgroup.mem_centralizer_singleton_iff.1 this

/-- **The B-side of P3A holds for `zB`**, modulo `side_data`. -/
theorem P3ABSide_zB : P3ABSide CFSG.LeanEval.Ore.Sporadic.Local.BA.zB := by
  obtain ⟨kS, kC, kD, kZ, τ, hK, hT, hZ⟩ := side_data
  obtain ⟨hs3, hs1, hC1, hCs, hDs, hrel, hCa, hCb, hDa, hDb, hwit, y, hy⟩ := hK
  obtain ⟨hτ2, hτc, hτi, hCτ, hDτ⟩ := hT
  obtain ⟨c, hc⟩ := isConj_iff.1 hZ
  refine ⟨kS, τ, kC, kD, hs3, hs1, hτ2, hτc, hτi, ?_, hrel, hC1, hCa, hCb, hDa, hDb, hwit,
    c * y, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hX
    rcases hX with h | h | h <;> rw [h]
    · exact ⟨hCs, hCτ⟩
    · exact ⟨hDs, hDτ⟩
    · refine ⟨?_, ?_⟩
      · with_reducible_and_instances exact wordProd_commute kS kC kD hCs hDs Bw
      · with_reducible_and_instances exact wordProd_commute τ kC kD hCτ hDτ Bw
  · calc c * y * treeQ kC kD (treeSpecs.getD (Fin.last 18 : Fin 19) dTree) ^ 8 * (c * y)⁻¹
        = c * (y * treeQ kC kD (treeSpecs.getD (Fin.last 18 : Fin 19) dTree) ^ 8 * y⁻¹) * c⁻¹ := by
          group
      _ = _ := by rw [hy]; exact hc

/-- **`P3AOuter_input` proved** (modulo `SideMissing.lean`): replaces the sorry in `BD/Inputs.lean`. -/
theorem P3AOuter_input_proved : P3AOuterR CFSG.LeanEval.Ore.Sporadic.Local.BA.zB :=
  P3AOuterR_of_side _ P3ABSide_zB

end CFSG.HardMathSupport.Dickson.I271
