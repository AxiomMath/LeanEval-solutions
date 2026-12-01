module

public import LeanEval.Ore.Sporadic.B.P5A.Hodd5AWords2
public import LeanEval.Ore.Sporadic.B.P5A.HS2U1
public import LeanEval.Ore.Sporadic.B.P5A.NormWit
public import LeanEval.Ore.Sporadic.B.P5A.WitReduce
public import LeanEval.Ore.Sporadic.B.P5A.Pinned

/-!
# P5A outer witnesses: reduction to a finite base

The outer representatives of `C_B(sFiveA) = 5 × HS:2` are `Rk k = (evalW … (vWords k)) ^ liftExp k`,
of orders `ordR = [2,2,4,4,4,8,8,14]`.  Every element `t^a · (Rk i)^n` relevant for
`H_P5A_outer_wit2` reduces (`n mod ordR i`, and `a ↦ 1` by conjugating with `nFiveA`, which
normalises `⟨t⟩` by squaring and commutes with `hsAFive, hsBFive, q0B`) to one of the
`38` base elements `t · (Rk k)^n`, `1 ≤ n < ordR k`, listed in `outerBase`.
The witness lemmas `outer_wit_<k>_<n>` live in `OuterW<k>.lean`.
-/

public section

set_option maxRecDepth 100000

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
attribute [local instance] commutatorElement

namespace CFSG.LeanEval.Ore.P5A

open CFSG.Blueprint CFSG.Blueprint.NativeSporadic CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.RankThree.Native CFSG.HardMathSupport.Dickson.I271

/-- The eight outer representatives of `C_B(sFiveA)`. -/
@[expose] noncomputable def Rk (k : Fin 8) : NativeSporadic.B :=
  (evalW hsAFive hsBFive q0B (vWords.getD k [])) ^ liftExp k

/-- Their orders. -/
@[expose] def ordR : Fin 8 → ℕ := ![2, 2, 4, 4, 4, 8, 8, 14]

/-- Base elements `(k, n)`, `1 ≤ n < ordR k`, standing for `sFiveA * (Rk k)^n`. -/
@[expose] def outerBase : List (Fin 8 × ℕ) :=
  (List.finRange 8).flatMap fun k => (List.range (ordR k - 1)).map fun j => (k, j + 1)

theorem mem_outerBase {k : Fin 8} {n : ℕ} : (k, n) ∈ outerBase ↔ 1 ≤ n ∧ n < ordR k := by
  simp only [outerBase, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k', j, hj, rfl, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨k, n - 1, by omega, rfl, by omega⟩

/-- The base statement: `sFiveA * (Rk k)^n` is a commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`. -/
@[expose] def OuterWit (k : Fin 8) (n : ℕ) : Prop :=
  ∃ x y : NativeSporadic.B, ⁅x, y⁆ = sFiveA * Rk k ^ n

/-- **Matrix check.** `nFiveA` commutes with `q0B` (kernel-checked in the 4370-dim module). -/
theorem nFiveA_comm_q0B : CFSG.LeanEval.Ore.P5ANn.nFiveA * q0B = q0B * CFSG.LeanEval.Ore.P5ANn.nFiveA :=
  CFSG.LeanEval.Ore.P5ANn.nFiveA_comm_gTwoM_pow_five

theorem comm_pow_of {G : Type*} [Group G] {n x : G} (h : n * x = x * n) (k : ℕ) :
    n * x ^ k = x ^ k * n :=
  (Commute.pow_right (show Commute n x from h) k).eq

theorem nFiveA_comm_evalW (w : List Letter) :
    CFSG.LeanEval.Ore.P5ANn.nFiveA * evalW hsAFive hsBFive q0B w =
      evalW hsAFive hsBFive q0B w * CFSG.LeanEval.Ore.P5ANn.nFiveA := by
  obtain ⟨e1, e2, e3⟩ := CFSG.LeanEval.Ore.P5ANn.nFiveA_spec
  have := nFiveA_comm_q0B
  refine commute_evalW (G := NativeSporadic.B) CFSG.LeanEval.Ore.P5ANn.nFiveA hsAFive hsBFive q0B
    ?_ ?_ ?_ w
  · exact e2
  · exact e3
  · exact this

theorem nFiveA_comm_pow_evalW (w : List Letter) (l m : ℕ) :
    CFSG.LeanEval.Ore.P5ANn.nFiveA * (evalW hsAFive hsBFive q0B w ^ l) ^ m =
      (evalW hsAFive hsBFive q0B w ^ l) ^ m * CFSG.LeanEval.Ore.P5ANn.nFiveA := by
  rw [← pow_mul]
  refine comm_pow_of (G := NativeSporadic.B) ?_ _
  exact nFiveA_comm_evalW w

/-- Reduction of `H_P5A_outer_wit2` to the finitely many base witnesses. -/
theorem P5A_outer_wit2_of_base (hcov : HS2Cover Rk) (zB : NativeSporadic.B)
    (h : ∀ k n, (k, n) ∈ outerBase → OuterWit k n) : H_P5A_outer_wit2 Rk zB := by
  unfold H_P5A_outer_wit2
  intro i a n ht h3 hK _
  have ho : orderOf (Rk i) = ordR i := hcov.ord i
  have h5 : orderOf sFiveA = 5 := orderOf_sFiveA
  have ht5 : sFiveA ^ 5 = 1 := by rw [← h5]; exact pow_orderOf_eq_one _
  have hpow : Rk i ^ n = Rk i ^ (n % ordR i) := by
    rw [← ho]; exact (pow_mod_orderOf _ _).symm
  have hm0 : n % ordR i ≠ 0 := by
    intro h0
    apply hK
    rw [hpow, h0, pow_zero, mul_one]
    exact Subgroup.mem_sup_left (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _)
  have hlt : n % ordR i < ordR i := Nat.mod_lt _ (by rw [← ho]; exact orderOf_pos _)
  have ha : ¬ 5 ∣ a := by
    intro hdvd
    obtain ⟨c, rfl⟩ := hdvd
    rw [pow_mul, ht5, one_pow, one_mul] at ht
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp ht
    have hRo : (Rk i ^ n) ^ ordR i = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← ho, pow_orderOf_eq_one, one_pow]
    have : sFiveA ^ ordR i = 1 := by
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hRo, one_zpow]
    have h5d : 5 ∣ ordR i := h5 ▸ orderOf_dvd_of_pow_eq_one this
    revert h5d; fin_cases i <;> decide
  obtain ⟨e1, e2, e3⟩ := CFSG.LeanEval.Ore.P5ANn.nFiveA_spec
  have hnr := nFiveA_comm_pow_evalW (vWords.getD i []) (liftExp i) (n % ordR i)
  have hnt : CFSG.LeanEval.Ore.P5ANn.nFiveA * sFiveA * CFSG.LeanEval.Ore.P5ANn.nFiveA⁻¹ =
      sFiveA ^ 2 := by
    rw [mul_inv_eq_iff_eq_mul, e1]
  have hb : sFiveA * Rk i ^ (n % ordR i) ∈ commutatorSet NativeSporadic.B := by
    obtain ⟨x, y, hxy⟩ := h i (n % ordR i) (mem_outerBase.2 ⟨by omega, hlt⟩)
    exact ⟨x, y, hxy⟩
  rw [hpow]
  exact reduce_a _ _ _ ht5 hnt hnr hb a ha

end CFSG.LeanEval.Ore.P5A
