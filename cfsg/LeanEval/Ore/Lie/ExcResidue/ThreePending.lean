module

public import LeanEval.Ore.Lie.ExcResidue.ThreeData
public import LeanEval.Ore.Lie.ExcSmall.LeviCT5
public import LeanEval.Ore.Lie.ExcSmall.RoutePInst
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Main
public import LeanEval.Ore.Lie.ExcResidue.RootModel.E7Deg

/-!
# Fixed-point-freeness of `π S₇` on the radicals of E7(3) (WP3)

From the probe certificate `hgr_E7_F3` of the executable `RootModule` model
(`ExcResidue/RootModel/`) via `radical_fpf_of_graded` and its opposite version.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue.ThreeData

/-- `lS7` as a word of `(isX, node)` letters. -/
@[expose] def wordOfS7 : List (Bool × ℕ) := lS7.map fun p => (p.2, (nodeE7 p.1 : ℕ))

theorem wordOfS7_eq : wordOfS7 = RM.E7Data.word := by decide +kernel

theorem fpf_E7_F3
    {π : Matrix.SpecialLinearGroup (Fin 7) (ZMod 3) →* ModGL Tag.E7 (ZMod 3)}
    (hx : ∀ i : Fin 6, π (tU (ZMod 3) 6 i) = xUnit Tag.E7 (ZMod 3) (nodeE7 i) 1)
    (hy : ∀ i : Fin 6, π (tD (ZMod 3) 6 i) = yUnit Tag.E7 (ZMod 3) (nodeE7 i) 1) :
    (∀ y ∈ parabolicRadical Tag.E7 (ZMod 3) (pathSet nodeE7),
      π (lw (ZMod 3) 6 lS7) * y = y * π (lw (ZMod 3) 6 lS7) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E7 (ZMod 3) (pathSet nodeE7),
      π (lw (ZMod 3) 6 lS7) * y = y * π (lw (ZMod 3) 6 lS7) → y = 1) := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hlist : ∀ l : List (Fin 6 × Bool), π (lw (ZMod 3) 6 l) =
      RM.cUnit Tag.E7 3 (l.map fun p => (p.2, (nodeE7 p.1 : ℕ))) ∧
      π (lw (ZMod 3) 6 l) ∈ parabolicLevi Tag.E7 (ZMod 3) (pathSet nodeE7) := by
    intro l
    induction l with
    | nil =>
      exact ⟨by simp [lw, RM.cUnit], by simp [lw]⟩
    | cons p l ih =>
      obtain ⟨i, b⟩ := p
      have hj : nodeE7 i ∈ pathSet nodeE7 := ⟨i, rfl⟩
      have hidx : Tag.E7.idx (nodeE7 i : ℕ) = nodeE7 i := RM.idx_val _ _
      cases b
      · have h1 : π (lw (ZMod 3) 6 ((i, false) :: l)) = yUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 *
            π (lw (ZMod 3) 6 l) := by
          rw [← hy i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [RM.cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (yUnit_mem_parabolicLevi hj 1) ih.2
      · have h1 : π (lw (ZMod 3) 6 ((i, true) :: l)) = xUnit Tag.E7 (ZMod 3) (nodeE7 i) 1 *
            π (lw (ZMod 3) 6 l) := by
          rw [← hx i, ← map_mul]; simp [lw]
        refine ⟨?_, ?_⟩
        · rw [h1, ih.1]; simp [RM.cUnit, hidx]
        · rw [h1]; exact Subgroup.mul_mem _ (xUnit_mem_parabolicLevi hj 1) ih.2
  obtain ⟨hceq, hcL⟩ := hlist lS7
  have hceq' : π (lw (ZMod 3) 6 lS7) = RM.cUnit Tag.E7 3 RM.E7Data.word := by
    rw [hceq, ← wordOfS7_eq]; rfl
  have hm : ∀ α ∈ parabolicRadicalRoots Tag.E7 (pathSet nodeE7),
      parabolicDegree Tag.E7 (pathSet nodeE7) α ≤ (2 : ℕ) := by
    intro α hα
    rw [RM.parabolicDegree_E7]
    exact routePm_aux Tag.E7 α (mem_rootFinset.2 hα.1.1)
  have hcoe : ((π (lw (ZMod 3) 6 lS7) : ModGL Tag.E7 (ZMod 3)) : Module.End (ZMod 3) _) =
      (RM.cUnit Tag.E7 3 RM.E7Data.word).val := by rw [hceq']
  constructor
  · refine radical_fpf_of_graded (pathSet nodeE7) 2 hm _ hcL fun d h1 h2 A hA hAc => ?_
    refine RM.hgr_E7_F3 d (by interval_cases d <;> simp) A hA ?_
    rw [← hcoe]; exact hAc
  · refine oppRadical_fpf_of_graded (pathSet nodeE7) 2 hm _ hcL fun d h1 h2 A hA hAc => ?_
    refine RM.hgr_E7_F3 (-d) (by interval_cases d <;> simp) A hA ?_
    rw [← hcoe]; exact hAc

end CFSG.LeanEval.Ore.ExcResidue
