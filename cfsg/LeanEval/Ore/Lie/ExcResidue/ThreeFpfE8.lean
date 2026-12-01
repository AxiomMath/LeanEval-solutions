module

public import LeanEval.Ore.Lie.ExcResidue.ThreeDataE8
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Main
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E8Deg

/-!
# Fixed-point-freeness of `π S₈` on the radicals of E8(3) (WP3)

From the probe certificate `hgr_E8_F3` of the executable `RootModule` model
(`ExcResidue/RootModel/`) via `radical_fpf_of_graded` and its opposite version.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.ThreeData

/-- `lS8` as a word of `(isX, node)` letters. -/
@[expose] def wordOfS8 : List (Bool × ℕ) := lS8.map fun p => (p.2, (nodeE8 p.1 : ℕ))

theorem wordOfS8_eq : wordOfS8 = RM.E8Data.word := by decide +kernel

theorem fpf_E8_F3
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 3) →* ModGL Tag.E8 (ZMod 3)}
    (hx : ∀ i : Fin 7, π (tU (ZMod 3) 7 i) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) 1)
    (hy : ∀ i : Fin 7, π (tD (ZMod 3) 7 i) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) 1) :
    (∀ y ∈ parabolicRadical Tag.E8 (ZMod 3) (pathSet nodeE8),
      π (lw (ZMod 3) 7 lS8) * y = y * π (lw (ZMod 3) 7 lS8) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E8 (ZMod 3) (pathSet nodeE8),
      π (lw (ZMod 3) 7 lS8) * y = y * π (lw (ZMod 3) 7 lS8) → y = 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hlist : ∀ l : List (Fin 7 × Bool), π (lw (ZMod 3) 7 l) =
      RM.cUnit Tag.E8 3 (l.map fun p => (p.2, (nodeE8 p.1 : ℕ))) ∧
      π (lw (ZMod 3) 7 l) ∈ parabolicLevi Tag.E8 (ZMod 3) (pathSet nodeE8) := by
    intro l
    induction l with
    | nil =>
      exact ⟨by simp [lw, RM.cUnit], by simp [lw]⟩
    | cons p l ih =>
      obtain ⟨i, b⟩ := p
      have hj : nodeE8 i ∈ pathSet nodeE8 := ⟨i, rfl⟩
      have hidx : Tag.E8.idx (nodeE8 i : ℕ) = nodeE8 i := RM.idx_val _ _
      cases b
      · have h1 : π (lw (ZMod 3) 7 ((i, false) :: l)) = yUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 *
            π (lw (ZMod 3) 7 l) := by
          rw [← hy i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [RM.cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (yUnit_mem_parabolicLevi hj 1) ih.2
      · have h1 : π (lw (ZMod 3) 7 ((i, true) :: l)) = xUnit Tag.E8 (ZMod 3) (nodeE8 i) 1 *
            π (lw (ZMod 3) 7 l) := by
          rw [← hx i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [RM.cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (xUnit_mem_parabolicLevi hj 1) ih.2
  obtain ⟨hceq, hcL⟩ := hlist lS8
  have hceq' : π (lw (ZMod 3) 7 lS8) = RM.cUnit Tag.E8 3 RM.E8Data.word := by
    rw [hceq, ← wordOfS8_eq]; rfl
  have hm : ∀ α ∈ parabolicRadicalRoots Tag.E8 (pathSet nodeE8),
      parabolicDegree Tag.E8 (pathSet nodeE8) α ≤ (3 : ℕ) := by
    intro α hα
    rw [RM.parabolicDegree_E8]
    exact routePm_aux Tag.E8 α (mem_rootFinset.2 hα.1.1)
  have hcoe : ((π (lw (ZMod 3) 7 lS8) : ModGL Tag.E8 (ZMod 3)) : Module.End (ZMod 3) _) =
      (RM.cUnit Tag.E8 3 RM.E8Data.word).val := by rw [hceq']
  constructor
  · refine radical_fpf_of_graded (pathSet nodeE8) 3 hm _ hcL fun d h1 h2 A hA hAc => ?_
    refine RM.hgr_E8_F3 d (by interval_cases d <;> simp) A hA ?_
    rw [← hcoe]; exact hAc
  · refine oppRadical_fpf_of_graded (pathSet nodeE8) 3 hm _ hcL fun d h1 h2 A hA hAc => ?_
    refine RM.hgr_E8_F3 (-d) (by interval_cases d <;> simp) A hA ?_
    rw [← hcoe]; exact hAc

end CFSG.LeanEval.Ore.ExcResidue
