module

public import LeanEval.Ore.Sporadic.LyR3.W33Stage3
public import LeanEval.Ore.Sporadic.LyR3.Class3
public import LeanEval.Ore.Sporadic.McL.Export
public import LeanEval.Ore.Sporadic.LyR3.Ord9Cover

/-!
# Ly stage 3A: the 3-elements `g ∈ C(x1J)` with `x1J ∈ ⟨g⟩` are commutators
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open Subgroup CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.Recognition.LyonsSims

/-- stage 3 for `t3A := x1J`, in the shape of `Stage 3 x1J` (`Inputs.lean`) -/
theorem stage3A_J : ∀ g ∈ Subgroup.centralizer ({x1J} : Set J), x1J ∈ Subgroup.zpowers g →
    Odd (orderOf g) → (∀ q, q.Prime → 3 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g hg hz ho hq
  obtain ⟨s, hs⟩ := x1J_real
  exact W33.stage3A_gen lyons_spec.1 hs lift_order3_J hg hz ho hq

theorem mclOrd_three_pow : ∀ (k : Fin 23) (a : ℕ), McLS.mclOrd k = 3 ^ a → McLS.mclOrd k ∣ 9 := by
  intro k a h
  have hle : McLS.mclOrd k ≤ 30 := (by decide : ∀ k : Fin 23, McLS.mclOrd k ≤ 30) k
  have ha : a ≤ 3 := by
    by_contra hlt
    have : 3 ^ 4 ≤ 3 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  interval_cases a
  · revert h; revert k; decide
  · revert h; revert k; decide
  · revert h; revert k; decide
  · revert h; revert k; decide

/-- 3-elements of a group with the McL class export have 9th power trivial -/
theorem pow9_of_export {Q : Type*} [Group Q] (hE : McLS.ClassExport Q) {x : Q}
    (hx : ∃ a : ℕ, orderOf x = 3 ^ a) : x ^ 9 = 1 := by
  obtain ⟨rep, h1, h2, h3, h4, h5, h6⟩ := hE
  obtain ⟨a, ha⟩ := hx
  rcases h5 x with h | ⟨k, hk⟩
  · rw [h]; simp
  · have hok : McLS.mclOrd k = 3 ^ a := by rw [← h2 k, orderOf_conj_eq hk]; exact ha
    have hd := mclOrd_three_pow k a hok
    have : orderOf x ∣ 9 := by rw [ha, ← hok]; exact hd
    exact orderOf_dvd_iff_pow_eq_one.1 this

/-- the class export transported to `C(x1J)/⟨x1J⟩` -/
theorem centQuot_export : McLS.ClassExport (CentQuot x1J) := by
  obtain ⟨-, -, ⟨e⟩, -⟩ := lyons_spec
  have hE : McLS.ClassExport CFSG.Blueprint.NativeSporadic.McL := McLS.McL_classExport
  have h := McLS.ClassExport.of_equiv (G := CFSG.Blueprint.NativeSporadic.McL)
    (H := CentQuot x1J) e.symm hE
  exact h

/-- Ly has no elements of order 27 -/
theorem no27_J : ∀ g : J, orderOf g ≠ 27 := by
  refine W33.no27_gen lyons_spec.1 (by rw [card_C_x1]; norm_num)
    (by rw [card_J_w33]; norm_num) (Subgroup.card_subgroup_dvd_card _) lift_order3_J ?_
  intro x hx
  exact pow9_of_export centQuot_export hx

/-- stage 3 for `t3B := x1J * x2J`, in the shape of `Stage 3 (x1J * x2J)`, given that all elements of
order 9 are commutators -/
theorem stage3B_of_w9 (w9 : ∀ g : J, orderOf g = 9 → g ∈ commutatorSet J) :
    ∀ g ∈ Subgroup.centralizer ({x1J * x2J} : Set J), x1J * x2J ∈ Subgroup.zpowers g →
      Odd (orderOf g) → (∀ q, q.Prime → 3 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  intro g _ hz ho hq
  obtain ⟨s, hs⟩ := x1x2_real
  exact W33.stage3B_gen order_x1x2_J hs w9 no27_J hz ho hq

/-- **stage 3B**: `Stage 3 (x1J * x2J)` -/
theorem stage3B_J :
    ∀ g ∈ Subgroup.centralizer ({x1J * x2J} : Set J), x1J * x2J ∈ Subgroup.zpowers g →
      Odd (orderOf g) → (∀ q, q.Prime → 3 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J :=
  stage3B_of_w9 w9

end CFSG.LeanEval.Ore.LyR3
