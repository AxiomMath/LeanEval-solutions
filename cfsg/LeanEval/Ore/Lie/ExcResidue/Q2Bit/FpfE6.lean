module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Pending
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.RealF4
public import LeanEval.Ore.Lie.ExcResidue.AdInst
public import LeanEval.Ore.Lie.ExcResidue.TwoFpf
public import LeanEval.Ore.Lie.ExcSmall.RadicalFpfGen

/-!
# `fpf_E6`: fixed-point-freeness of `π (c21, c3)` on the radicals of the `A₄ × A₁` Levi of E6(2)

Layers `α₅ = ±1, ±2` of the radical (dimensions 20 and 5); `Ad(π S) - 1` has a left inverse on each.
GENERATED data (`numerics/exc-residue/e6fpf_q2.json`): folded product matrices and left inverses.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Bit

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue

/-- transvection word of `c21 = c3 ⊕ c7` in `SL₅(2)`. -/
@[expose] def l21 : List (Fin 5 × Fin 5) := [(0, 1), (1, 0), (2, 4), (3, 4), (4, 3), (3, 2), (3, 4)]

@[expose] def dsE6 : List (Fin Tag.E6.rank → ℤ) :=
  l21.map (fun p => pathRoot nodeE6A4 p.1 p.2) ++ lS2.map (fun p => pathRoot nodeE6A1 p.1 p.2)

@[expose] def nd6 : Fin Tag.E6.rank := ⟨4, by decide⟩
@[expose] def J6 : Set (Fin Tag.E6.rank) := pathSet nodeE6A4 ∪ pathSet nodeE6A1

theorem J6_iff : ∀ i : Fin Tag.E6.rank, i ∈ J6 ↔ i ≠ nd6 := by
  intro i
  simp only [J6, pathSet, Set.mem_union, Set.mem_range]
  revert i
  decide

theorem pdeg6 (α : Fin Tag.E6.rank → ℤ) : parabolicDegree Tag.E6 J6 α = α nd6 := by
  classical
  unfold parabolicDegree
  rw [Finset.sum_eq_single nd6]
  · simp [(J6_iff nd6).not.2 (by simp)]
  · intro b _ hb
    have : b ∈ J6 := (J6_iff b).2 hb
    simp [this]
  · simp

theorem hLay6 (d : ℤ) (α : Fin Tag.E6.rank → ℤ) :
    (IsRoot Tag.E6 α ∧ parabolicDegree Tag.E6 J6 α = d) ↔ α ∈ lay Tag.E6 nd6 d := by
  rw [mem_lay_iff, pdeg6]

theorem l21_nd : ∀ p ∈ l21, p.1 ≠ p.2 ∧ pathRoot nodeE6A4 p.1 p.2 nd6 = 0 := by decide +kernel
theorem lS2_nd : ∀ p ∈ lS2, p.1 ≠ p.2 ∧ pathRoot nodeE6A1 p.1 p.2 nd6 = 0 := by decide +kernel

theorem dsE6_ok (d : ℤ) : ∀ δ ∈ dsE6, IsRoot Tag.E6 δ ∧ parabolicDegree Tag.E6 J6 δ = 0 ∧
    ∀ α ∈ lay Tag.E6 nd6 d, (IsRoot Tag.E6 (δ + α) ↔ δ + α ∈ lay Tag.E6 nd6 d) := by
  intro δ hδ
  have key : ∀ (h : IsRoot Tag.E6 δ), δ nd6 = 0 → IsRoot Tag.E6 δ ∧
      parabolicDegree Tag.E6 J6 δ = 0 ∧
      ∀ α ∈ lay Tag.E6 nd6 d, (IsRoot Tag.E6 (δ + α) ↔ δ + α ∈ lay Tag.E6 nd6 d) :=
    fun h h0 => ⟨h, by rw [pdeg6]; exact h0, fun α hα => lay_closure h h0 hα⟩
  rcases List.mem_append.1 hδ with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := l21_nd p hp
    exact key (pathRoot_isRoot isPath_E6A4 h1) h2
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨h1, h2⟩ := lS2_nd p hp
    exact key (pathRoot_isRoot isPath_E6A1 h1) h2

namespace E6Data
@[expose] def p1 : List Nat := [39, 264, 3, 5, 390272, 8, 77952, 2640, 1, 21632, 528, 4224, 42112, 80, 8320, 16, 1152, 655360, 128, 131072]
@[expose] def l1 : List Nat := [270, 295, 45, 299, 297680, 267, 370192, 48256, 14, 320592, 27264, 357520, 376848, 68800, 127040, 264912, 120320, 655360, 310400, 131072]
@[expose] def p2 : List Nat := [3, 1, 12, 16, 4]
@[expose] def l2 : List Nat := [3, 1, 28, 4, 12]
@[expose] def pm1 : List Nat := [32, 256, 34, 36, 262144, 264, 327680, 2048, 39, 278528, 2560, 348160, 294912, 2112, 368640, 2640, 312320, 524288, 390272, 655360]
@[expose] def lm1 : List Nat := [47, 297, 259, 293, 39488, 46, 57936, 306192, 299, 99920, 339648, 306320, 350336, 290496, 73216, 381648, 30784, 524288, 39504, 655360]
@[expose] def pm2 : List Nat := [2, 3, 8, 16, 12]
@[expose] def lm2 : List Nat := [2, 3, 24, 28, 20]
end E6Data

set_option maxRecDepth 100000 in
theorem E6_1_nodup : (lay Tag.E6 nd6 1).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_1_fold : foldBits Tag.E6 (lay Tag.E6 nd6 1) dsE6 = E6Data.p1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_1_chk : adBitMat (lay Tag.E6 nd6 1).length E6Data.l1 *
    (adBitMat (lay Tag.E6 nd6 1).length E6Data.p1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E6_2_nodup : (lay Tag.E6 nd6 2).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_2_fold : foldBits Tag.E6 (lay Tag.E6 nd6 2) dsE6 = E6Data.p2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_2_chk : adBitMat (lay Tag.E6 nd6 2).length E6Data.l2 *
    (adBitMat (lay Tag.E6 nd6 2).length E6Data.p2 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E6_m1_nodup : (lay Tag.E6 nd6 (-1)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_m1_fold : foldBits Tag.E6 (lay Tag.E6 nd6 (-1)) dsE6 = E6Data.pm1 := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_m1_chk : adBitMat (lay Tag.E6 nd6 (-1)).length E6Data.lm1 *
    (adBitMat (lay Tag.E6 nd6 (-1)).length E6Data.pm1 - 1) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem E6_m2_nodup : (lay Tag.E6 nd6 (-2)).Nodup := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_m2_fold : foldBits Tag.E6 (lay Tag.E6 nd6 (-2)) dsE6 = E6Data.pm2 := by decide +kernel
set_option maxRecDepth 100000 in
theorem E6_m2_chk : adBitMat (lay Tag.E6 nd6 (-2)).length E6Data.lm2 *
    (adBitMat (lay Tag.E6 nd6 (-2)).length E6Data.pm2 - 1) = 1 := by decide +kernel

theorem hgrW_E6' (d : ℤ) (hd : d = 1 ∨ d = 2 ∨ d = -1 ∨ d = -2) :
    ∀ A ∈ adGraded Tag.E6 F2 J6 d,
      (pinnedWord Tag.E6 F2 dsE6 : Module.End F2 (RootModule Tag.E6 F2)) * A =
        A * (pinnedWord Tag.E6 F2 dsE6 : Module.End F2 (RootModule Tag.E6 F2)) → A = 0 := by
  rcases hd with rfl | rfl | rfl | rfl
  · exact hgrW_bits (Or.inr (Or.inl rfl)) J6 1 _ E6_1_nodup (hLay6 1) (Or.inl le_rfl) dsE6 (dsE6_ok 1)
      _ _ E6_1_fold E6_1_chk
  · exact hgrW_bits (Or.inr (Or.inl rfl)) J6 2 _ E6_2_nodup (hLay6 2) (Or.inl (by norm_num)) dsE6 (dsE6_ok 2)
      _ _ E6_2_fold E6_2_chk
  · exact hgrW_bits (Or.inr (Or.inl rfl)) J6 (-1) _ E6_m1_nodup (hLay6 _) (Or.inr (by norm_num)) dsE6 (dsE6_ok _)
      _ _ E6_m1_fold E6_m1_chk
  · exact hgrW_bits (Or.inr (Or.inl rfl)) J6 (-2) _ E6_m2_nodup (hLay6 _) (Or.inr (by norm_num)) dsE6 (dsE6_ok _)
      _ _ E6_m2_fold E6_m2_chk

theorem hm6 : ∀ α ∈ parabolicRadicalRoots Tag.E6 J6, parabolicDegree Tag.E6 J6 α ≤ 2 := by
  intro α hα
  rw [pdeg6]
  have hroot : IsRoot Tag.E6 α := hα.1.1
  have : ∀ β ∈ rootFinset Tag.E6, β nd6 ≤ 2 := by decide +kernel
  exact_mod_cast this α (mem_rootFinset.2 hroot)

theorem SE6_eq : SE6 = (twProd F2 4 l21, twProd F2 1 lS2) := by
  refine Prod.ext ?_ twProd_lS2.symm
  apply Subtype.ext
  decide +kernel

theorem fpf_E6' {π : SL 5 × SL 2 →* ModGL Tag.E6 F2} (h : TwoHomSpec nodeE6A4 nodeE6A1 π) :
    (∀ y ∈ parabolicRadical Tag.E6 F2 (pathSet nodeE6A4 ∪ pathSet nodeE6A1),
      π SE6 * y = y * π SE6 → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E6 F2 (pathSet nodeE6A4 ∪ pathSet nodeE6A1),
      π SE6 * y = y * π SE6 → y = 1) := by
  obtain ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ := h
  have hπS : π SE6 = pinnedWord Tag.E6 F2 dsE6 := by
    rw [SE6_eq, hπ]
    have e1 := TwoData.pi_twProd h₁ l21 (fun p hp => (l21_nd p hp).1)
    have e2 := TwoData.pi_twProd h₂ lS2 (fun p hp => (lS2_nd p hp).1)
    rw [e1, e2]
    simp [pinnedWord, dsE6, List.map_append, List.prod_append, List.map_map, Function.comp_def]
  have hc : π SE6 ∈ parabolicLevi Tag.E6 F2 J6 := twoHom_levi_E6 ⟨ε₁, ε₂, π₁, π₂, h₁, h₂, hπ⟩ SE6
  refine ⟨radical_fpf_of_graded J6 2 hm6 _ hc (fun d hd1 hd2 A hA hcomm => ?_),
    oppRadical_fpf_of_graded J6 2 hm6 _ hc (fun d hd1 hd2 A hA hcomm => ?_)⟩
  · rw [hπS] at hcomm
    exact hgrW_E6' d (by omega) A hA hcomm
  · rw [hπS] at hcomm
    exact hgrW_E6' (-d) (by omega) A hA hcomm

end CFSG.LeanEval.Ore.ExcResidue.Q2Bit
