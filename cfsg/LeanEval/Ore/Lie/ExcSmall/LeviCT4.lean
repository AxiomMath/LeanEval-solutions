module

public import LeanEval.Ore.Lie.ExcSmall.LeviCT3

/-!
# Structure constants along a path, negative mirror of `hC_pos`
-/

public section

namespace CFSG.LeanEval.Ore.ExcSmall

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley RootOps
  CFSG.LocalAnalysis.ComponentInitial CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups commutatorElement

variable {τ : Tag} {K : Type} [Field K] {m : ℕ} {node : Fin m → Fin τ.rank}

section HC

variable (hp : IsPath τ m node) (hR : PathRootsOK τ node) (hCB : m ≤ 2 ∨ commConstBound τ = 1)
include hp hR hCB

theorem hC_neg {i j k : Fin (m + 1)} (hij : i.val = j.val + 1) (hjk : k < j) :
    ∃ C : ℤ, (C = 1 ∨ C = -1) ∧ ∀ c d : K,
      ⁅pinnedX τ K (pathRoot node i j) c, pinnedX τ K (pathRoot node j k) d⁆ =
        pinnedX τ K (pathRoot node i k) ((C : K) * (c * d)) := by
  have hjk' := Fin.lt_def.1 hjk
  have him := i.2
  by_cases hk : j.val = k.val + 1
  · obtain ⟨j', hj'⟩ : ∃ j' : Fin m, j'.val = j.val := ⟨⟨j.val, by omega⟩, rfl⟩
    obtain ⟨k', hk'⟩ : ∃ k' : Fin m, k'.val = k.val := ⟨⟨k.val, by omega⟩, rfl⟩
    have hi1 : i = j'.succ := Fin.ext (by simp [hj']; omega)
    have hj1 : j = j'.castSucc := Fin.ext (by simp [hj'])
    have hj2 : j = k'.succ := Fin.ext (by simp [hk']; omega)
    have hk1 : k = k'.castSucc := Fin.ext (by simp [hk'])
    have hadj := hp.adj k' j' (by omega)
    obtain ⟨s, hs, hsc⟩ := simple_neg_comm (K := K) (a := node j') (b := node k') hadj.2 hadj.1
    refine ⟨s, hs, fun c d => ?_⟩
    have e1 : pathRoot node i j = -Pi.single (node j') 1 := by
      rw [hi1, hj1]; exact pathRoot_adj_neg node j'
    have e2 : pathRoot node j k = -Pi.single (node k') 1 := by
      rw [hj2, hk1]; exact pathRoot_adj_neg node k'
    have e3 := pathRoot_add node i j k
    rw [e1, e2] at e3
    rw [e1, e2, ← e3, pinnedX_neg_single, pinnedX_neg_single, hsc c d, add_comm]
  · have hm3 : commConstBound τ = 1 := by
      rcases hCB with h | h
      · omega
      · exact h
    have hik : i ≠ k := by intro h; subst h; omega
    have hroot : IsRoot τ (pathRoot node i k) := pathRoot_isRoot hp hik
    have hij' : i ≠ j := by intro h; subst h; omega
    have hjk'' : j ≠ k := hjk.ne'
    have hsum : IsRoot τ (pathRoot node i j + pathRoot node j k) := by
      rw [pathRoot_add]; exact hroot
    obtain ⟨C, hC, hF⟩ := comm_unit_of_string_one (K := K) (pathRoot_isRoot hp hij')
      (pathRoot_isRoot hp hjk'') hsum
      (path_no_multiples hp hR (Or.inr ⟨hjk, Fin.lt_def.2 (by omega)⟩)) hm3
    refine ⟨C, hC, fun c d => ?_⟩
    rw [hF c d, pathRoot_add]

end HC

end CFSG.LeanEval.Ore.ExcSmall
