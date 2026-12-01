module

public import LeanEval.Ore.Sporadic.LyR3.Five.Reduce
public import LeanEval.Ore.Sporadic.LyR3.Five.BData
public import LeanEval.Ore.Sporadic.LyR3.Five.BWit
public import LeanEval.Ore.Sporadic.LyR3.Five.BOrd
public import LeanEval.Ore.Sporadic.LyR3.Five.BLink
public import LeanEval.Ore.Sporadic.LyR3.Five.BNo25

/-!
# Ly, stage 5B: `Stage 5 (V0 * V1)`

`y = V0 V1 = τ y' τ⁻¹` for `K`-words `τ = y3W`, `y' = ypW`; an order-3 element `k0' ∈ C(y')` (word `k0W`) and the
twelve witnesses `y'^i k0'^e = [a, b]` (kernel-checked in `BWit`) feed `stage_five_of_witnesses`.
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive CFSG.RankThree.Native
open CFSG.LeanEval.Ore.LyR3.Kit

theorem wd_rep (w : List Int) (n : ℕ) : wd (rep w n) = wd w ^ n := by
  induction n with
  | zero => simp [rep, wd_nil]
  | succ n ih =>
    have : rep w (n + 1) = w ++ rep w n := by simp [rep, List.replicate_succ]
    rw [this, wd_append, ih, pow_succ']

theorem card_J'_five : Nat.card J = 51765179004000000 := by
  rw [← Nat.card_congr (lyEquivJ : CFSG.Blueprint.NativeSporadic.Ly ≃* J).toEquiv]
  exact CFSG.Sporadic.Ly.card_Ly

theorem order_yJ : orderOf (lyFiveVJ 0 * lyFiveVJ 1) = 5 := by
  refine orderOf_eq_prime lyFiveYJ_pow5 ?_
  intro h
  have h1 : Nat.card (Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J)) = Nat.card J := by
    rw [h]; simp [Subgroup.centralizer_eq_top_iff_subset]
  rw [lyFive_card_y, card_J'_five] at h1
  norm_num at h1

theorem witc {a b : List Int} (ha : ∀ l ∈ a, l ≠ 0) (hb : ∀ l ∈ b, l ≠ 0) {i e : ℕ}
    (h : Nat.beq (pk (cwW a b)) (pk (rep ypW i ++ rep k0W e)) = true) :
    wd ypW ^ i * wd k0W ^ e ∈ commutatorSet J := by
  have h1 := wd_eq_of_pk h
  rw [wd_append, wd_rep, wd_rep] at h1
  refine ⟨wd a, wd b, ?_⟩
  rw [← h1]
  simp only [cwW, wd_append, wd_invW a ha, wd_invW b hb, commutatorElement_def, mul_assoc]

theorem nz_y3 : ∀ l ∈ y3W, l ≠ 0 := by decide
theorem nz_yp : ∀ l ∈ ypW, l ≠ 0 := by decide
theorem nz_k0 : ∀ l ∈ k0W, l ≠ 0 := by decide

theorem wits : ∀ i, 1 ≤ i → i ≤ 4 → ∀ e, e ≤ 2 → wd ypW ^ i * wd k0W ^ e ∈ commutatorSet J := by
  intro i h1 h2 e h3
  interval_cases i <;> interval_cases e
  · exact witc (by decide) (by decide) wit_1_0
  · exact witc (by decide) (by decide) wit_1_1
  · exact witc (by decide) (by decide) wit_1_2
  · exact witc (by decide) (by decide) wit_2_0
  · exact witc (by decide) (by decide) wit_2_1
  · exact witc (by decide) (by decide) wit_2_2
  · exact witc (by decide) (by decide) wit_3_0
  · exact witc (by decide) (by decide) wit_3_1
  · exact witc (by decide) (by decide) wit_3_2
  · exact witc (by decide) (by decide) wit_4_0
  · exact witc (by decide) (by decide) wit_4_1
  · exact witc (by decide) (by decide) wit_4_2

theorem stage5B_core : ∀ g ∈ Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J),
    lyFiveVJ 0 * lyFiveVJ 1 ∈ Subgroup.zpowers g → Odd (orderOf g) →
    (∀ q, q.Prime → 5 < q → ¬ q ∣ orderOf g) → g ∈ commutatorSet J := by
  set τ : J := wd y3W with hτ
  have hy : lyFiveVJ 0 * lyFiveVJ 1 = τ * wd ypW * τ⁻¹ := by
    rw [← link_y, wd_append, wd_append, wd_invW _ nz_y3]
  have hk3 : wd k0W ^ 3 = 1 := by
    have := wd_eq_of_pk k0_pow3
    rw [wd_nil] at this
    simpa [← wd_rep, rep] using this
  have hk1 : wd k0W ≠ 1 := by
    have := wd_ne_of_pk k0_ne
    rwa [wd_nil] at this
  have hko : orderOf (wd k0W) = 3 := orderOf_eq_prime hk3 hk1
  have hkc : wd k0W * wd ypW = wd ypW * wd k0W := by
    have := wd_eq_of_pk k0_comm
    simpa [wd_append] using this
  have hk0 : τ * wd k0W * τ⁻¹ ∈ Subgroup.centralizer ({lyFiveVJ 0 * lyFiveVJ 1} : Set J) := by
    rw [Subgroup.mem_centralizer_singleton_iff, hy]
    simp only [mul_assoc, inv_mul_cancel_left]
    rw [← mul_assoc (wd k0W), hkc]; simp [mul_assoc]
  refine stage_five_of_witnesses (lyFiveVJ 0 * lyFiveVJ 1) (τ * wd k0W * τ⁻¹) order_yJ lyFive_card_y
    no25_y hk0 ?_ ?_
  · rw [← hko]
    exact (MulEquiv.orderOf_eq (MulAut.conj τ) (wd k0W))
  · intro i h1 h2 e h3
    have := conj_mem_commutatorSet (wits i h1 h2 e h3) τ
    have e : (lyFiveVJ 0 * lyFiveVJ 1) ^ i * (τ * wd k0W * τ⁻¹) ^ e =
        τ * (wd ypW ^ i * wd k0W ^ e) * τ⁻¹ := by
      rw [hy, conj_pow, conj_pow]; group
    rw [e]; exact this

end CFSG.LeanEval.Ore.LyR3
