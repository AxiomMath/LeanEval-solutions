module

public import LeanEval.Ore.Sporadic.M3B.PCo2

/-!
# M3B P13: the centralizer bounds in `Co1` for the classes 3A and 3C
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

-- kernel-checked certificate check by `decide`/`simp` over large literal matrix data; default budget too small.
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.M3B

open Matrix Module CFSG.Sporadic.Co1Block CFSG.Monster.SpinLattice CFSG.Blueprint CFSG.LeanEval.Ore.M
  CFSG.LeanEval.Ore.Co1S

local notation "Mt" => Matrix (Fin 24) (Fin 24) (ZMod 2)

/-- the class representative, as an element of the native `Co1` -/
@[expose] noncomputable def repC (i : Fin 101) : NativeSporadic.Co1 := co1Rep i

theorem Xm_rep (i : Fin 101) : Xm (repC i) = bitM24 (repRows i) := co1Rep_matrix i

theorem orderOf_repC (i : Fin 101) : orderOf (repC i) = co1RepOrder i := co1Rep_orderOf i

theorem cent_repC_le (i : Fin 101) :
    Nat.card ↥(Subgroup.centralizer ({repC i} : Set NativeSporadic.Co1)) ≤ (ds.getD i.1 dflt).c :=
  cent_rep_le i

theorem cent_class (c : NativeSporadic.Co1) (h3 : c ^ 3 = 1) (d : ℕ)
    (hd : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm c - 1))) = d) (hd24 : d ≠ 24) :
    ∃ i : Fin 101, co1RepOrder i = 3 ∧
      finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (bitM24 (repRows i) - 1))) = d ∧
      Nat.card ↥(Subgroup.centralizer ({c} : Set NativeSporadic.Co1)) ≤
        Nat.card ↥(Subgroup.centralizer ({repC i} : Set NativeSporadic.Co1)) := by
  obtain ⟨i, hi⟩ := co1_conj_cover c
  have hi' : IsConj (repC i) c := hi
  obtain ⟨g, hg⟩ := isConj_iff.1 hi'
  have hc1 : c ≠ 1 := by
    intro h1
    have : Xm c = 1 := by rw [h1]; unfold Xm; rw [map_one]; rfl
    rw [this, sub_self] at hd
    have h24 : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (0 : Mt))) = 24 := by
      rw [map_zero, LinearMap.ker_zero, finrank_top, finrank_fin_fun]
    exact hd24 (hd.symm.trans h24)
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hord : orderOf c = 3 := orderOf_eq_prime h3 hc1
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [← orderOf_repC, ← (MulAut.conj g).orderOf_eq (repC i)]
    rw [← hord, ← hg]
    rfl
  · rw [← Xm_rep, ← fixdim_cong g, hg, hd]
  · refine Nat.card_le_card_of_injective
      (fun y : Subgroup.centralizer ({c} : Set NativeSporadic.Co1) =>
        (⟨g⁻¹ * y.1 * g, ?_⟩ : Subgroup.centralizer ({repC i} : Set NativeSporadic.Co1))) ?_
    · rw [Subgroup.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      have hy := Subgroup.mem_centralizer_iff.1 y.2 c rfl
      have hy' : g * repC i * g⁻¹ * y.1 = y.1 * (g * repC i * g⁻¹) := by rw [hg]; exact hy
      calc repC i * (g⁻¹ * y.1 * g) = g⁻¹ * (g * repC i * g⁻¹ * y.1) * g := by group
        _ = g⁻¹ * (y.1 * (g * repC i * g⁻¹)) * g := by rw [hy']
        _ = g⁻¹ * y.1 * g * repC i := by group
    · intro a b hab
      apply Subtype.ext
      have := congrArg Subtype.val hab
      simpa using this

theorem order3_cases (i : Fin 101) (h : co1RepOrder i = 3) :
    i.1 = 5 ∨ i.1 = 45 ∨ i.1 = 51 ∨ i.1 = 72 := order3_idx i h

theorem cent_3A (c : NativeSporadic.Co1) (h3 : c ^ 3 = 1)
    (h0 : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm c - 1))) = 0) :
    Nat.card ↥(Subgroup.centralizer ({c} : Set NativeSporadic.Co1)) ≤ 1345036492800 := by
  obtain ⟨i, hord, hfd, hle⟩ := cent_class c h3 0 h0 (by norm_num)
  refine hle.trans ((cent_repC_le i).trans ?_)
  rcases order3_cases i hord with h | h | h | h
  · obtain rfl : i = 5 := Fin.ext (by simp [h])
    rw [repRows_5, fixdim_rep5] at hfd; omega
  · obtain rfl : i = 45 := Fin.ext (by simp [h])
    rw [repRows_45, fixdim_rep45] at hfd; omega
  · obtain rfl : i = 51 := Fin.ext (by simp [h])
    rw [repRows_51, fixdim_rep51] at hfd; omega
  · obtain rfl : i = 72 := Fin.ext (by simp [h])
    decide +kernel

theorem cent_3C (c : NativeSporadic.Co1) (h3 : c ^ 3 = 1)
    (h0 : finrank (ZMod 2) (LinearMap.ker (Matrix.toLin' (Xm c - 1))) = 6) :
    Nat.card ↥(Subgroup.centralizer ({c} : Set NativeSporadic.Co1)) ≤ 12597120 := by
  obtain ⟨i, hord, hfd, hle⟩ := cent_class c h3 6 h0 (by norm_num)
  refine hle.trans ((cent_repC_le i).trans ?_)
  rcases order3_cases i hord with h | h | h | h
  · obtain rfl : i = 5 := Fin.ext (by simp [h])
    rw [repRows_5, fixdim_rep5] at hfd; omega
  · obtain rfl : i = 45 := Fin.ext (by simp [h])
    rw [repRows_45, fixdim_rep45] at hfd; omega
  · obtain rfl : i = 51 := Fin.ext (by simp [h])
    decide +kernel
  · obtain rfl : i = 72 := Fin.ext (by simp [h])
    rw [repRows_72, fixdim_rep72] at hfd; omega

end CFSG.LeanEval.Ore.M3B
