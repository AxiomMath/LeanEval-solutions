module

public import Mathlib

/-!
# O2a: counting types

Blueprint node: O2a of `BLUEPRINT-MSForms.md` §3, the bound "`≤ 8^n` `GL`-conjugacy types of centres"
(`exists_glClassReps` in `Orbit2a/Reduce.lean`): the `GL`-type of a commutative reduced algebra
`∏ F_i ⊂ M_n(K)` is the multiset of pairs `(d_i, w_i) = (dim_K F_i, dim_K V_i)` with `1 ≤ d_i ≤ w_i`
and `∑ w_i = n`.

## Main results

* `typeLists n`: all lists of pairs `(d, w)` with `1 ≤ d ≤ w` and weight sum `n`;
* `card_typeLists`: there are at most `4 ^ n` of them (via the identity `sum_bound`);
* `mem_typeLists`: every such list is in `typeLists n`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

/-- All lists of pairs `(d, w)` with `1 ≤ d ≤ w` and weight sum `n`. -/
def typeLists (n : ℕ) : Finset (List (ℕ × ℕ)) :=
  if h : n = 0 then {[]} else
    (Finset.Icc 1 n).biUnion fun w => if hw : 1 ≤ w ∧ w ≤ n then
      (Finset.Icc 1 w).biUnion fun d => (typeLists (n - w)).image (List.cons (d, w)) else ∅
termination_by n
decreasing_by omega

/-- Closed form of the recursion used in the count: `9 * ∑_{w=1}^n w * 4^(n-w) + 3 n + 4 = 4^(n+1)`. -/
theorem sum_bound (n : ℕ) : 9 * ∑ w ∈ Finset.Icc 1 n, w * 4 ^ (n - w) + 3 * n + 4 = 4 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : ∑ w ∈ Finset.Icc 1 n, w * 4 ^ (n + 1 - w) = 4 * ∑ w ∈ Finset.Icc 1 n, w * 4 ^ (n - w) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      have : w ≤ n := (Finset.mem_Icc.1 hw).2
      rw [show n + 1 - w = (n - w) + 1 by omega, pow_succ]; ring
    rw [this, Nat.sub_self, pow_zero, mul_one, pow_succ 4 (n + 1)]
    omega

/-- There are at most `4 ^ n` lists of pairs `(d, w)` with `1 ≤ d ≤ w` and `∑ w = n`. -/
theorem card_typeLists (n : ℕ) : (typeLists n).card ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [typeLists]
    split_ifs with h
    · subst h; simp
    · calc _ ≤ ∑ w ∈ Finset.Icc 1 n, (if hw : 1 ≤ w ∧ w ≤ n then
            (Finset.Icc 1 w).biUnion fun d => (typeLists (n - w)).image (List.cons (d, w))
            else ∅).card := Finset.card_biUnion_le
        _ ≤ ∑ w ∈ Finset.Icc 1 n, w * 4 ^ (n - w) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hw' := Finset.mem_Icc.1 hw
          rw [dif_pos hw']
          calc _ ≤ ∑ d ∈ Finset.Icc 1 w, ((typeLists (n - w)).image (List.cons (d, w))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ d ∈ Finset.Icc 1 w, 4 ^ (n - w) := Finset.sum_le_sum fun d _ =>
                Finset.card_image_le.trans (ih (n - w) (by omega))
            _ = w * 4 ^ (n - w) := by simp
        _ ≤ 4 ^ n := by
          have := sum_bound n
          rw [pow_succ] at this
          omega

/-- A list of pairs `(d, w)` with `1 ≤ d ≤ w` and `∑ w = n` belongs to `typeLists n`. -/
theorem mem_typeLists {n : ℕ} {l : List (ℕ × ℕ)} (hl : ∀ p ∈ l, 1 ≤ p.1 ∧ p.1 ≤ p.2)
    (hs : (l.map Prod.snd).sum = n) : l ∈ typeLists n := by
  induction l generalizing n with
  | nil =>
    simp at hs; subst hs; simp [typeLists]
  | cons p t ih =>
    obtain ⟨d, w⟩ := p
    have hp := hl (d, w) (by simp)
    simp only [List.map_cons, List.sum_cons] at hs
    have hn : n ≠ 0 := by simp at hp; omega
    rw [typeLists, dif_neg hn]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    have hw : 1 ≤ w ∧ w ≤ n := ⟨by omega, by omega⟩
    refine ⟨w, hw, ?_⟩
    rw [dif_pos hw]
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image]
    refine ⟨d, ⟨hp.1, hp.2⟩, t, ?_, rfl⟩
    exact ih (fun q hq => hl q (by simp [hq])) (by omega)

end NikolovSegal.MS.Forms
