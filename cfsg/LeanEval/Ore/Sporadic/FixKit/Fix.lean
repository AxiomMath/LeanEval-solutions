module

public import LeanEval.Ore.Sporadic.FixKit.Core
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public section

/-! # FixKit: popcount of the fixed-point bitset

`count_fixSetK` and `count_fixSetP` identify the popcount of the fixed-point bitsets `fixSetK` /
`fixSetP` (all planes at once, resp. one identity plane at a time) with the cardinality of
`{p < 2^k | compN k Ns p = p}`, under the hypothesis `PopOK k` that the kernel-computable `popcount`
agrees with the digit sum at size `2^k`.
-/

namespace FixKit

open CFSG.KC CFSG.KC.MonsterConv.Perm CFSG.KC.Benes CFSG.KC.YModel
  CFSG.KC.YModel.Sem CFSG.KC.YModel.Sch Finset

/-- Hypothesis for the popcount lemma at size `2^k` (see `gen/gen_popcount.py`). -/
@[expose] def PopOK (k : Nat) : Prop :=
  ∀ x, popcount x (2 ^ k) = ∑ j ∈ range (2 ^ k), x / 2 ^ j % 2

theorem sum_bits' (x N : ℕ) :
    ∑ j ∈ range N, x / 2 ^ j % 2 = #((range N).filter (fun j => x.testBit j = true)) := by
  rw [card_filter]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

theorem testBit_fixedSet' {k : Nat} {f G : Nat → Nat} (hA : Acts k k f G) (p : Nat) :
    (fixedSet k (G (idP k))).testBit p = (decide (p < 2 ^ k) && (f p == p)) := by
  unfold fixedSet
  rw [shl1, nxor, Nat.testBit_xor, testBit_ones']
  have hrec := testBit_orRec (fun b => Nat.land (Nat.xor (Nat.shiftRight (G (idP k))
    (Nat.mul b (2 ^ k))) (idPlane (2 ^ k) b)) (ones (2 ^ k))) p k
  by_cases hp : p < 2 ^ k
  · rw [decide_eq_true hp, Bool.true_and, Bool.true_xor]
    have hpi := hA.1 p hp
    have key : (Nat.rec (motive := fun _ => Nat) 0 (fun b acc => Nat.lor acc
        (Nat.land (Nat.xor (Nat.shiftRight (G (idP k)) (Nat.mul b (2 ^ k))) (idPlane (2 ^ k) b))
          (ones (2 ^ k)))) k).testBit p = true ↔ f p ≠ p := by
      rw [hrec]
      simp only [nland, nxor, nshr, nmul, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        testBit_ones', decide_eq_true hp, Bool.and_true]
      constructor
      · rintro ⟨b, hb, h⟩ e
        rw [show b * 2 ^ k + p = 2 ^ k * b + p by rw [Nat.mul_comm],
          hA.2 (idP k) b hb p hp, testBit_idP hb hpi, e,
          idPlane_testBit hb, decide_eq_true hp, Bool.true_and, Bool.xor_self] at h
        exact Bool.false_ne_true h
      · intro hne
        by_contra hall
        push Not at hall
        apply hne
        apply eq_of_bits hpi hp
        intro b hb
        have h := hall b hb
        rw [show b * 2 ^ k + p = 2 ^ k * b + p by rw [Nat.mul_comm],
          hA.2 (idP k) b hb p hp, testBit_idP hb hpi,
          idPlane_testBit hb, decide_eq_true hp, Bool.true_and] at h
        simpa using h
    by_cases he : f p = p
    · rw [he, beq_self_eq_true]
      have : ¬ (Nat.rec (motive := fun _ => Nat) 0 (fun b acc => Nat.lor acc
        (Nat.land (Nat.xor (Nat.shiftRight (G (idP k)) (Nat.mul b (2 ^ k))) (idPlane (2 ^ k) b))
          (ones (2 ^ k)))) k).testBit p = true := fun h => key.mp h he
      simpa using this
    · rw [key.mpr he, beq_false_of_ne he]
      rfl
  · rw [decide_eq_false hp, Bool.false_and, Bool.false_xor]
    cases h : (Nat.rec (motive := fun _ => Nat) 0 (fun b acc => Nat.lor acc
        (Nat.land (Nat.xor (Nat.shiftRight (G (idP k)) (Nat.mul b (2 ^ k))) (idPlane (2 ^ k) b))
          (ones (2 ^ k)))) k).testBit p
    · rfl
    · obtain ⟨b, -, h⟩ := hrec.mp h
      simp only [nland, Nat.testBit_and, testBit_ones', decide_eq_false hp,
        Bool.and_false] at h
      exact absurd h Bool.false_ne_true

theorem count_fixSetK {k : Nat} (hpop : PopOK k) {Ns : List Nat} (hv : ∀ N ∈ Ns, StagesValid k N) :
    popcount (fixSetK k Ns) (Nat.shiftLeft 1 k) =
      #((range (2 ^ k)).filter fun p => compN k Ns p = p) := by
  rw [shl1, hpop, sum_bits']
  have hA := acts_netsApply (k := k) (P := k) Ns hv
  unfold fixSetK
  rw [shl1]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro j hj
  rw [Finset.mem_range] at hj
  rw [testBit_fixedSet' hA, decide_eq_true hj, Bool.true_and, beq_iff_eq]

theorem testBit_fixAccP {k : Nat} {Ns : List Nat} (hv : ∀ N ∈ Ns, StagesValid k N) (p : Nat) :
    ∀ j, j ≤ k → ((fixAccP k Ns j).testBit p = true ↔
      p < 2 ^ k ∧ ∀ b < j, (compN k Ns p).testBit b = p.testBit b)
  | 0, _ => by
    unfold fixAccP
    show (ones (Nat.shiftLeft 1 k)).testBit p = true ↔ _
    rw [shl1, testBit_ones']
    simp
  | j + 1, hj => by
    have ih := testBit_fixAccP hv p j (by omega)
    have hA' : Acts k 1 (compN k Ns) (netsApply k (2 ^ k) 1 Ns) := by
      have := acts_netsApply (k := k) (P := 1) Ns hv
      rwa [repU_one (Nat.two_pow_pos k)] at this
    change (Nat.land (fixAccP k Ns j) (Nat.xor (ones (Nat.shiftLeft 1 k))
      (Nat.xor (netsApply k (Nat.shiftLeft 1 k) 1 Ns (idPlane (Nat.shiftLeft 1 k) j))
        (idPlane (Nat.shiftLeft 1 k) j)))).testBit p = true ↔ _
    rw [shl1, nland, Nat.testBit_and, nxor, Nat.testBit_xor, nxor, Nat.testBit_xor, testBit_ones']
    by_cases hp : p < 2 ^ k
    · have hpi := hA'.1 p hp
      have hjk : j < k := by omega
      have e1 := hA'.2 (idPlane (2 ^ k) j) 0 (by omega) p hp
      rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add, idPlane_testBit hjk, decide_eq_true hpi,
        Bool.true_and] at e1
      rw [idPlane_testBit hjk, decide_eq_true hp, Bool.true_and, e1]
      simp only [Bool.and_eq_true, ih]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun b hb => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | rfl
        · exact h2 b hb
        · revert h3; cases (compN k Ns p).testBit b <;> cases p.testBit b <;> simp
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun b hb => h2 b (by omega)⟩, ?_⟩
        rw [h2 j (by omega)]; cases p.testBit j <;> simp
    · simp only [Bool.and_eq_true, ih]
      rw [decide_eq_false hp]
      simp [hp]

theorem count_fixSetP {k : Nat} (hpop : PopOK k) {Ns : List Nat} (hv : ∀ N ∈ Ns, StagesValid k N) :
    popcount (fixSetP k Ns) (Nat.shiftLeft 1 k) =
      #((range (2 ^ k)).filter fun p => compN k Ns p = p) := by
  rw [shl1, hpop, sum_bits']
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro j hj
  rw [Finset.mem_range] at hj
  have h := testBit_fixAccP hv j k le_rfl
  have hA := acts_netsApply (k := k) (P := k) Ns hv
  unfold fixSetP
  rw [h]
  constructor
  · rintro ⟨-, h2⟩
    exact eq_of_bits (hA.1 j hj) hj h2
  · intro e
    exact ⟨hj, fun b _ => by rw [e]⟩

end FixKit
