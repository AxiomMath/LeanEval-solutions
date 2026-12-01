module

public import LeanEval.Ore.Lie.ExcSmall.LeviCT2
public import LeanEval.Ore.Lie.ExcSmall.LeviPathNoMult

/-!
# Structure constants along a path and the inductive sign recovery
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley RootOps
  CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups commutatorElement

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

/-- `|C| = 1` for a commutator of two root elements with string length one. -/
theorem comm_unit_of_string_one {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β)
    (hsum : IsRoot τ (α + β))
    (hno : ∀ p ∈ commCandidates, p ≠ (1, 1) → ¬ IsRoot τ (p.1 • α + p.2 • β))
    (hCB : commConstBound τ = 1) :
    ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
      ⁅pinnedX τ K α c, pinnedX τ K β d⁆ = pinnedX τ K (α + β) ((C : K) * (c * d)) := by
  have hne : α ≠ β := by
    intro h
    subst h
    have : IsRoot τ ((2 : ℕ) • α) := by rw [two_nsmul]; exact hsum
    exact absurd (eq_one_of_isRoot_nsmul this) (by norm_num)
  have hne' : α ≠ -β := by
    intro h
    rw [h, neg_add_cancel] at hsum
    exact IsRoot.ne_zero hsum rfl
  obtain ⟨C, hC, hF⟩ := CFSG.HardMathSupport.Foote.Proving.commutator_pinnedX_string_one hα hβ hne
    hne' hsum hno
  rw [hCB] at hC
  refine ⟨C, ?_, fun c d => ?_⟩
  · have : |C| = 1 := le_antisymm (by exact_mod_cast hC.2) (by exact_mod_cast hC.1)
    rcases abs_eq (zero_le_one) |>.1 this with h | h <;> simp [h]
  · rw [commutatorElement_def, pinnedX_neg, pinnedX_neg, hF K c d]
    congr 1
    ring


section HC

variable (hp : IsPath τ m node) (hR : PathRootsOK τ node) (hCB : m ≤ 2 ∨ commConstBound τ = 1)
include hp hR hCB

theorem hC_pos {i j k : Fin (m + 1)} (hij : j.val = i.val + 1) (hjk : j < k) :
    ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
      ⁅pinnedX τ K (pathRoot node i j) c, pinnedX τ K (pathRoot node j k) d⁆ =
        pinnedX τ K (pathRoot node i k) ((C : K) * (c * d)) := by
  have hjk' := Fin.lt_def.1 hjk
  have hkm := k.2
  have hi : i.val < m := by omega
  by_cases hk : k.val = j.val + 1
  · obtain ⟨a', rfl⟩ : ∃ a' : Fin m, i = a'.castSucc := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    have hj' : j = a'.succ := Fin.ext (by simp [hij])
    subst hj'
    have hb : a'.val + 1 < m := by simp at hk hij; omega
    let b' : Fin m := ⟨a'.val + 1, hb⟩
    have hb' : a'.succ = b'.castSucc := Fin.ext rfl
    have hk' : k = b'.succ := Fin.ext (by simp [b'] at hk ⊢; omega)
    subst hk'
    have hadj := hp.adj a' b' rfl
    obtain ⟨s, hs, hsc⟩ := simple_pos_comm (K := K) hadj.1 hadj.2
    refine ⟨s, hs, fun c d => ?_⟩
    have e1 := pathRoot_adj_pos node a'
    have e2 : pathRoot node a'.succ b'.succ = Pi.single (node b') 1 := by
      rw [hb']; exact pathRoot_adj_pos node b'
    have e3 := pathRoot_add node a'.castSucc a'.succ b'.succ
    rw [e1, e2] at e3
    rw [e1, e2, ← e3, pinnedX_single, pinnedX_single, hsc c d, add_comm]
  · have hm3 : commConstBound τ = 1 := by
      rcases hCB with h | h
      · omega
      · exact h
    have hik : i ≠ k := by intro h; subst h; omega
    have hroot : IsRoot τ (pathRoot node i k) := pathRoot_isRoot hp hik
    have hij' : i ≠ j := by intro h; subst h; omega
    have hjk'' : j ≠ k := hjk.ne
    have hsum : IsRoot τ (pathRoot node i j + pathRoot node j k) := by
      rw [pathRoot_add]; exact hroot
    obtain ⟨C, hC, hF⟩ := comm_unit_of_string_one (K := K) (pathRoot_isRoot hp hij')
      (pathRoot_isRoot hp hjk'') hsum
      (path_no_multiples hp hR (Or.inl ⟨Fin.lt_def.2 (by omega), hjk⟩)) hm3
    refine ⟨C, hC, fun c d => ?_⟩
    rw [hF c d, pathRoot_add]

end HC

section Ind

variable {ψ : Matrix.SpecialLinearGroup (Fin (m + 1)) K →* ModGL τ K}

theorem good_pos0 (hψ : ∀ (i : Fin m) (A : SL(2, K)),
    ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A)
    (i k : Fin (m + 1)) (hk : k.val = i.val + 1) : Good ψ node i k := by
  have hi : i.val < m := by have := k.2; omega
  obtain ⟨a', rfl⟩ : ∃ a' : Fin m, i = a'.castSucc := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
  have : k = a'.succ := Fin.ext (by simp at hk ⊢; omega)
  subst this
  exact good_adjU hψ a'

theorem good_neg0 (hψ : ∀ (i : Fin m) (A : SL(2, K)),
    ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A)
    (i k : Fin (m + 1)) (hk : i.val = k.val + 1) : Good ψ node i k := by
  have hk' : k.val < m := by have := i.2; omega
  obtain ⟨a', rfl⟩ : ∃ a' : Fin m, k = a'.castSucc := ⟨⟨k.val, hk'⟩, Fin.ext rfl⟩
  have : i = a'.succ := Fin.ext (by simp at hk ⊢; omega)
  subst this
  exact good_adjD hψ a'

theorem good_pos (hp : IsPath τ m node) (hR : PathRootsOK τ node) (hCB : m ≤ 2 ∨ commConstBound τ = 1)
    (hψ : ∀ (i : Fin m) (A : SL(2, K)),
      ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A) :
    ∀ d : ℕ, ∀ i k : Fin (m + 1), k.val = i.val + d + 1 → Good ψ node i k := by
  intro d
  induction d with
  | zero => intro i k hk; exact good_pos0 hψ i k (by omega)
  | succ d ih =>
    intro i k hk
    have hj : i.val + 1 < m + 1 := by have := k.2; omega
    let j : Fin (m + 1) := ⟨i.val + 1, hj⟩
    have h1 : Good ψ node i j := good_pos0 hψ i j rfl
    have h2 : Good ψ node j k := ih j k (by simp only [j]; omega)
    have hjk : j < k := Fin.lt_def.2 (by simp only [j]; omega)
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this
    have hik : i ≠ k := fun h => by subst h; omega
    exact good_step hij hjk.ne hik h1 h2 (hC_pos hp hR hCB (i := i) (j := j) (k := k) rfl hjk)

theorem good_neg (hp : IsPath τ m node) (hR : PathRootsOK τ node) (hCB : m ≤ 2 ∨ commConstBound τ = 1)
    (hCneg : ∀ {i j k : Fin (m + 1)}, i.val = j.val + 1 → k < j →
      ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
        ⁅pinnedX τ K (pathRoot node i j) c, pinnedX τ K (pathRoot node j k) d⁆ =
          pinnedX τ K (pathRoot node i k) ((C : K) * (c * d)))
    (hψ : ∀ (i : Fin m) (A : SL(2, K)),
      ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A) :
    ∀ d : ℕ, ∀ i k : Fin (m + 1), i.val = k.val + d + 1 → Good ψ node i k := by
  intro d
  induction d with
  | zero => intro i k hk; exact good_neg0 hψ i k (by omega)
  | succ d ih =>
    intro i k hk
    have hj : i.val - 1 < m + 1 := by have := i.2; omega
    let j : Fin (m + 1) := ⟨i.val - 1, hj⟩
    have h1 : Good ψ node i j := good_neg0 hψ i j (by simp only [j]; omega)
    have h2 : Good ψ node j k := ih j k (by simp only [j]; omega)
    have hjk : k < j := Fin.lt_def.2 (by simp only [j]; omega)
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; simp [j] at this; omega
    have hik : i ≠ k := fun h => by subst h; omega
    exact good_step hij hjk.ne' hik h1 h2 (hCneg (i := i) (j := j) (k := k) (by simp only [j]; omega) hjk)

theorem good_all (hp : IsPath τ m node) (hR : PathRootsOK τ node) (hCB : m ≤ 2 ∨ commConstBound τ = 1)
    (hCneg : ∀ {i j k : Fin (m + 1)}, i.val = j.val + 1 → k < j →
      ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
        ⁅pinnedX τ K (pathRoot node i j) c, pinnedX τ K (pathRoot node j k) d⁆ =
          pinnedX τ K (pathRoot node i k) ((C : K) * (c * d)))
    (hψ : ∀ (i : Fin m) (A : SL(2, K)),
      ψ (CFSG.ClassicalInvolution.WeakCT.blockSL2 K m i A) = simpleRootSL2 τ K (node i) A)
    (i k : Fin (m + 1)) : Good ψ node i k := by
  rcases lt_trichotomy i k with h | h | h
  · exact good_pos hp hR hCB hψ (k.val - i.val - 1) i k (by have := Fin.lt_def.1 h; omega)
  · exact fun hik => absurd h hik
  · exact good_neg hp hR hCB hCneg hψ (i.val - k.val - 1) i k (by have := Fin.lt_def.1 h; omega)

end Ind

end CFSG.LeanEval.Ore.ExcSmall
