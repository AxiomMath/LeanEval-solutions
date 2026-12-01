module

public import LeanEval.Ore.Sporadic.LyR3.Five.AWit
public import LeanEval.Ore.Sporadic.LyR3.Five.AP3
public import LeanEval.Ore.Sporadic.LyR3.Five.ReduceA
public import LeanEval.Ore.Sporadic.Criteria

/-!
# Ly 5A: the Sylow-3 subgroup `<p1, p2>` of `C(x)` and the twelve-by-... witnesses `x^i p1^a p2^b = [a, b]`
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.LyR3.AB

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.Native CFSG.LeanEval.Ore

/-- the Sylow-3 generators -/
@[irreducible] noncomputable def p1 : J := evJ wp1

@[irreducible] noncomputable def p2 : J := evJ wp2

theorem p1_eq : p1 = evJ wp1 := by unfold p1; rfl

theorem p2_eq : p2 = evJ wp2 := by unfold p2; rfl

theorem VW_wp1 : VW wp1 := by unfold VW; decide
theorem VW_wp2 : VW wp2 := by unfold VW; decide
theorem VW_one : VW [1] := by unfold VW; decide

theorem evJ_one_word : evJ [1] = lyFiveAJ := by simp [evJ, lv]

theorem evJ_x (i : ℕ) : evJ (repW [1] (5 * i)) = lyFiveXJ ^ i := by
  rw [evJ_repW, evJ_one_word, lyFiveXJ, pow_mul]

theorem p1_mem : p1 ∈ Subgroup.centralizer ({lyFiveXJ} : Set J) := by
  rw [Subgroup.mem_centralizer_singleton_iff, p1_eq]
  have h := evJ_eq_of_beq (VW_append VW_wp1 (VW_repW VW_one 5)) (VW_append (VW_repW VW_one 5) VW_wp1)
    p1_comm_x
  rw [evJ_append, evJ_append, evJ_repW, evJ_one_word] at h
  exact h

theorem p2_mem : p2 ∈ Subgroup.centralizer ({lyFiveXJ} : Set J) := by
  rw [Subgroup.mem_centralizer_singleton_iff, p2_eq]
  have h := evJ_eq_of_beq (VW_append VW_wp2 (VW_repW VW_one 5)) (VW_append (VW_repW VW_one 5) VW_wp2)
    p2_comm_x
  rw [evJ_append, evJ_append, evJ_repW, evJ_one_word] at h
  exact h

theorem p1_pow3 : p1 ^ 3 = 1 := by
  rw [p1_eq]
  have h := evJ_eq_of_beq (VW_repW VW_wp1 3) (w₂ := []) (by intro l hl; simp at hl) p1_cube
  rw [evJ_repW, evJ_nil] at h
  exact h

theorem p2_pow3 : p2 ^ 3 = 1 := by
  rw [p2_eq]
  have h := evJ_eq_of_beq (VW_repW VW_wp2 3) (w₂ := []) (by intro l hl; simp at hl) p2_cube
  rw [evJ_repW, evJ_nil] at h
  exact h

theorem p12_commJ : p1 * p2 = p2 * p1 := by
  rw [p1_eq, p2_eq]
  have h := evJ_eq_of_beq (VW_append VW_wp1 VW_wp2) (VW_append VW_wp2 VW_wp1) p12_comm
  rw [evJ_append, evJ_append] at h
  exact h

theorem pne_gen (a b c d : ℕ)
    (h : Bool.not (Nat.beq (evP (repW wp1 a ++ repW wp2 b)) (evP (repW wp1 c ++ repW wp2 d))) = true) :
    p1 ^ a * p2 ^ b ≠ p1 ^ c * p2 ^ d := by
  rw [p1_eq, p2_eq]
  have := evJ_ne_of_beq (VW_append (VW_repW VW_wp1 a) (VW_repW VW_wp2 b))
    (VW_append (VW_repW VW_wp1 c) (VW_repW VW_wp2 d)) h
  rwa [evJ_append, evJ_append, evJ_repW, evJ_repW, evJ_repW, evJ_repW] at this

theorem pne_fin (a b c d : Fin 3) (h : (a, b) ≠ (c, d)) :
    p1 ^ a.val * p2 ^ b.val ≠ p1 ^ c.val * p2 ^ d.val := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    first
    | exact absurd rfl h
    | exact pne_gen _ _ _ _ p_ne_00_01
    | exact (pne_gen _ _ _ _ p_ne_00_01).symm
    | exact pne_gen _ _ _ _ p_ne_00_02
    | exact (pne_gen _ _ _ _ p_ne_00_02).symm
    | exact pne_gen _ _ _ _ p_ne_00_10
    | exact (pne_gen _ _ _ _ p_ne_00_10).symm
    | exact pne_gen _ _ _ _ p_ne_00_11
    | exact (pne_gen _ _ _ _ p_ne_00_11).symm
    | exact pne_gen _ _ _ _ p_ne_00_12
    | exact (pne_gen _ _ _ _ p_ne_00_12).symm
    | exact pne_gen _ _ _ _ p_ne_00_20
    | exact (pne_gen _ _ _ _ p_ne_00_20).symm
    | exact pne_gen _ _ _ _ p_ne_00_21
    | exact (pne_gen _ _ _ _ p_ne_00_21).symm
    | exact pne_gen _ _ _ _ p_ne_00_22
    | exact (pne_gen _ _ _ _ p_ne_00_22).symm
    | exact pne_gen _ _ _ _ p_ne_01_02
    | exact (pne_gen _ _ _ _ p_ne_01_02).symm
    | exact pne_gen _ _ _ _ p_ne_01_10
    | exact (pne_gen _ _ _ _ p_ne_01_10).symm
    | exact pne_gen _ _ _ _ p_ne_01_11
    | exact (pne_gen _ _ _ _ p_ne_01_11).symm
    | exact pne_gen _ _ _ _ p_ne_01_12
    | exact (pne_gen _ _ _ _ p_ne_01_12).symm
    | exact pne_gen _ _ _ _ p_ne_01_20
    | exact (pne_gen _ _ _ _ p_ne_01_20).symm
    | exact pne_gen _ _ _ _ p_ne_01_21
    | exact (pne_gen _ _ _ _ p_ne_01_21).symm
    | exact pne_gen _ _ _ _ p_ne_01_22
    | exact (pne_gen _ _ _ _ p_ne_01_22).symm
    | exact pne_gen _ _ _ _ p_ne_02_10
    | exact (pne_gen _ _ _ _ p_ne_02_10).symm
    | exact pne_gen _ _ _ _ p_ne_02_11
    | exact (pne_gen _ _ _ _ p_ne_02_11).symm
    | exact pne_gen _ _ _ _ p_ne_02_12
    | exact (pne_gen _ _ _ _ p_ne_02_12).symm
    | exact pne_gen _ _ _ _ p_ne_02_20
    | exact (pne_gen _ _ _ _ p_ne_02_20).symm
    | exact pne_gen _ _ _ _ p_ne_02_21
    | exact (pne_gen _ _ _ _ p_ne_02_21).symm
    | exact pne_gen _ _ _ _ p_ne_02_22
    | exact (pne_gen _ _ _ _ p_ne_02_22).symm
    | exact pne_gen _ _ _ _ p_ne_10_11
    | exact (pne_gen _ _ _ _ p_ne_10_11).symm
    | exact pne_gen _ _ _ _ p_ne_10_12
    | exact (pne_gen _ _ _ _ p_ne_10_12).symm
    | exact pne_gen _ _ _ _ p_ne_10_20
    | exact (pne_gen _ _ _ _ p_ne_10_20).symm
    | exact pne_gen _ _ _ _ p_ne_10_21
    | exact (pne_gen _ _ _ _ p_ne_10_21).symm
    | exact pne_gen _ _ _ _ p_ne_10_22
    | exact (pne_gen _ _ _ _ p_ne_10_22).symm
    | exact pne_gen _ _ _ _ p_ne_11_12
    | exact (pne_gen _ _ _ _ p_ne_11_12).symm
    | exact pne_gen _ _ _ _ p_ne_11_20
    | exact (pne_gen _ _ _ _ p_ne_11_20).symm
    | exact pne_gen _ _ _ _ p_ne_11_21
    | exact (pne_gen _ _ _ _ p_ne_11_21).symm
    | exact pne_gen _ _ _ _ p_ne_11_22
    | exact (pne_gen _ _ _ _ p_ne_11_22).symm
    | exact pne_gen _ _ _ _ p_ne_12_20
    | exact (pne_gen _ _ _ _ p_ne_12_20).symm
    | exact pne_gen _ _ _ _ p_ne_12_21
    | exact (pne_gen _ _ _ _ p_ne_12_21).symm
    | exact pne_gen _ _ _ _ p_ne_12_22
    | exact (pne_gen _ _ _ _ p_ne_12_22).symm
    | exact pne_gen _ _ _ _ p_ne_20_21
    | exact (pne_gen _ _ _ _ p_ne_20_21).symm
    | exact pne_gen _ _ _ _ p_ne_20_22
    | exact (pne_gen _ _ _ _ p_ne_20_22).symm
    | exact pne_gen _ _ _ _ p_ne_21_22
    | exact (pne_gen _ _ _ _ p_ne_21_22).symm

theorem card_P3 : Nat.card (Subgroup.closure ({p1, p2} : Set J)) = 9 :=
  @card_closure_pair9 _ _ p1 p2 p12_commJ p1_pow3 p2_pow3 pne_fin

theorem VW_tgt (i a b : ℕ) : VW (tgt i a b) :=
  VW_append (VW_append (VW_repW VW_one _) (VW_repW VW_wp1 _)) (VW_repW VW_wp2 _)

theorem hw_wit {wa wb : List Int} (ha : VW wa) (hb : VW wb) (i a b : ℕ)
    (h : Nat.beq (evP (cwW wa wb)) (evP (tgt i a b)) = true) :
    lyFiveXJ ^ i * (p1 ^ a * p2 ^ b) ∈ commutatorSet J := by
  have h1 := evJ_eq_of_beq (VW_cwW ha hb) (VW_tgt i a b) h
  rw [evJ_cwW ha hb, tgt, evJ_append, evJ_append, evJ_x, evJ_repW, evJ_repW, ← p1_eq, ← p2_eq] at h1
  refine ⟨evJ wa, evJ wb, ?_⟩
  rw [commutatorElement_def, h1]
  rw [mul_assoc]

theorem hw_1_0_1 : lyFiveXJ ^ 1 * (p1 ^ 0 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_0_1

theorem hw_2_0_1 : lyFiveXJ ^ 2 * (p1 ^ 0 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_0_1

theorem hw_3_0_1 : lyFiveXJ ^ 3 * (p1 ^ 0 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_0_1

theorem hw_4_0_1 : lyFiveXJ ^ 4 * (p1 ^ 0 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_0_1

theorem hw_1_0_2 : lyFiveXJ ^ 1 * (p1 ^ 0 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_0_2

theorem hw_2_0_2 : lyFiveXJ ^ 2 * (p1 ^ 0 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_0_2

theorem hw_3_0_2 : lyFiveXJ ^ 3 * (p1 ^ 0 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_0_2

theorem hw_4_0_2 : lyFiveXJ ^ 4 * (p1 ^ 0 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_0_2

theorem hw_1_1_0 : lyFiveXJ ^ 1 * (p1 ^ 1 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_1_0

theorem hw_2_1_0 : lyFiveXJ ^ 2 * (p1 ^ 1 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_1_0

theorem hw_3_1_0 : lyFiveXJ ^ 3 * (p1 ^ 1 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_1_0

theorem hw_4_1_0 : lyFiveXJ ^ 4 * (p1 ^ 1 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_1_0

theorem hw_1_1_1 : lyFiveXJ ^ 1 * (p1 ^ 1 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_1_1

theorem hw_2_1_1 : lyFiveXJ ^ 2 * (p1 ^ 1 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_1_1

theorem hw_3_1_1 : lyFiveXJ ^ 3 * (p1 ^ 1 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_1_1

theorem hw_4_1_1 : lyFiveXJ ^ 4 * (p1 ^ 1 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_1_1

theorem hw_1_1_2 : lyFiveXJ ^ 1 * (p1 ^ 1 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_1_2

theorem hw_2_1_2 : lyFiveXJ ^ 2 * (p1 ^ 1 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_1_2

theorem hw_3_1_2 : lyFiveXJ ^ 3 * (p1 ^ 1 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_1_2

theorem hw_4_1_2 : lyFiveXJ ^ 4 * (p1 ^ 1 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_1_2

theorem hw_1_2_0 : lyFiveXJ ^ 1 * (p1 ^ 2 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_2_0

theorem hw_2_2_0 : lyFiveXJ ^ 2 * (p1 ^ 2 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_2_0

theorem hw_3_2_0 : lyFiveXJ ^ 3 * (p1 ^ 2 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_2_0

theorem hw_4_2_0 : lyFiveXJ ^ 4 * (p1 ^ 2 * p2 ^ 0) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_2_0

theorem hw_1_2_1 : lyFiveXJ ^ 1 * (p1 ^ 2 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_2_1

theorem hw_2_2_1 : lyFiveXJ ^ 2 * (p1 ^ 2 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_2_1

theorem hw_3_2_1 : lyFiveXJ ^ 3 * (p1 ^ 2 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_2_1

theorem hw_4_2_1 : lyFiveXJ ^ 4 * (p1 ^ 2 * p2 ^ 1) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_2_1

theorem hw_1_2_2 : lyFiveXJ ^ 1 * (p1 ^ 2 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_1_2_2

theorem hw_2_2_2 : lyFiveXJ ^ 2 * (p1 ^ 2 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_2_2_2

theorem hw_3_2_2 : lyFiveXJ ^ 3 * (p1 ^ 2 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_3_2_2

theorem hw_4_2_2 : lyFiveXJ ^ 4 * (p1 ^ 2 * p2 ^ 2) ∈ commutatorSet J :=
  hw_wit (by unfold VW; decide) (by unfold VW; decide) _ _ _ wit_4_2_2

theorem hw_all : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ a b : ℕ, a < 3 → b < 3 → (a ≠ 0 ∨ b ≠ 0) →
    lyFiveXJ ^ i * (p1 ^ a * p2 ^ b) ∈ commutatorSet J := by
  intro i h1 h2 a b ha hb hab
  interval_cases i <;> interval_cases a <;> interval_cases b
  · exfalso; simp at hab
  · exact hw_1_0_1
  · exact hw_1_0_2
  · exact hw_1_1_0
  · exact hw_1_1_1
  · exact hw_1_1_2
  · exact hw_1_2_0
  · exact hw_1_2_1
  · exact hw_1_2_2
  · exfalso; simp at hab
  · exact hw_2_0_1
  · exact hw_2_0_2
  · exact hw_2_1_0
  · exact hw_2_1_1
  · exact hw_2_1_2
  · exact hw_2_2_0
  · exact hw_2_2_1
  · exact hw_2_2_2
  · exfalso; simp at hab
  · exact hw_3_0_1
  · exact hw_3_0_2
  · exact hw_3_1_0
  · exact hw_3_1_1
  · exact hw_3_1_2
  · exact hw_3_2_0
  · exact hw_3_2_1
  · exact hw_3_2_2
  · exfalso; simp at hab
  · exact hw_4_0_1
  · exact hw_4_0_2
  · exact hw_4_1_0
  · exact hw_4_1_1
  · exact hw_4_1_2
  · exact hw_4_2_0
  · exact hw_4_2_1
  · exact hw_4_2_2

end CFSG.LeanEval.Ore.LyR3.AB
