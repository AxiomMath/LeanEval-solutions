module

public import LeanEval.Ore.Sporadic.Fi24Big.Tab

/-!
# Fi24' bulk evaluation, (a)(1): bit utilities

Bitsets are naturals, bit `x` ↔ point `x` (corpus coordinates), `N = 306936`.  `bitList`/`bitListF` read the
set bits (blockwise for kernel speed), `relabelBits` applies the relabelling `piF` (five swaps) to a bitset.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S

/-- the point set as a bitset -/
@[expose] def bitsOfList (l : List ℕ) : ℕ := l.foldl (fun v x => v ||| 2 ^ x) 0

theorem testBit_bitsOfList_aux (l : List ℕ) (v : ℕ) (x : ℕ) :
    (l.foldl (fun v x => v ||| 2 ^ x) v).testBit x = (v.testBit x || decide (x ∈ l)) := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_lor, Nat.testBit_two_pow, List.mem_cons]
    rcases eq_or_ne x a with rfl | h
    · simp
    · simp [h, Ne.symm h, Bool.or_assoc]

theorem testBit_bitsOfList (l : List ℕ) (x : ℕ) : (bitsOfList l).testBit x = decide (x ∈ l) := by
  unfold bitsOfList
  rw [testBit_bitsOfList_aux]; simp

/-- the set bits `< 307200 = 600 * 512` -/
@[expose] def bitList (V : ℕ) : List ℕ := (List.range 307200).filter fun x => V.testBit x

theorem mem_bitList {V x : ℕ} : x ∈ bitList V ↔ x < 307200 ∧ V.testBit x = true := by
  unfold bitList; simp [List.mem_filter]

/-- blockwise reading: 600 blocks of 512 bits -/
@[expose] def bitBlock (V j : ℕ) : List ℕ :=
  let b := (V >>> (512 * j)) % 2 ^ 512
  if b == 0 then [] else
    ((List.range 512).filter fun t => b.testBit t).map fun t => t + 512 * j

@[expose] def bitListF (V : ℕ) : List ℕ := (List.range 600).flatMap (bitBlock V)

theorem mem_bitBlock {V j x : ℕ} : x ∈ bitBlock V j ↔
    512 * j ≤ x ∧ x < 512 * j + 512 ∧ V.testBit x = true := by
  unfold bitBlock
  have key : ∀ t, t < 512 → (((V >>> (512 * j)) % 2 ^ 512).testBit t = V.testBit (t + 512 * j)) := by
    intro t ht
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [ht, Nat.add_comm]
  by_cases hb : ((V >>> (512 * j)) % 2 ^ 512 == 0) = true
  · simp only [hb, if_true, List.not_mem_nil, false_iff]
    intro ⟨h1, h2, h3⟩
    have hz : (V >>> (512 * j)) % 2 ^ 512 = 0 := by simpa using hb
    have := key (x - 512 * j) (by omega)
    rw [hz, Nat.zero_testBit] at this
    have e : x - 512 * j + 512 * j = x := by omega
    rw [e] at this
    simp_all
  · simp only [hb, Bool.false_eq_true, if_false, List.mem_map, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨t, ⟨ht, hv⟩, rfl⟩
      rw [key t ht] at hv
      exact ⟨by omega, by omega, hv⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨x - 512 * j, ⟨by omega, ?_⟩, by omega⟩
      rw [key _ (by omega)]
      have e : x - 512 * j + 512 * j = x := by omega
      rw [e]; exact h3

theorem mem_bitListF {V x : ℕ} : x ∈ bitListF V ↔ x < 307200 ∧ V.testBit x = true := by
  unfold bitListF
  simp only [List.mem_flatMap, List.mem_range, mem_bitBlock]
  constructor
  · rintro ⟨j, hj, h1, h2, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x / 512, by omega, by omega, by omega, h2⟩

/-- exchange the bits `i` and `c` -/
@[expose] def swapBits (V i c : ℕ) : ℕ :=
  if V.testBit i == V.testBit c then V else V ^^^ (2 ^ i ||| 2 ^ c)

theorem testBit_swapBits (V i c x : ℕ) (hic : i ≠ c) :
    (swapBits V i c).testBit x = V.testBit (if x = i then c else if x = c then i else x) := by
  unfold swapBits
  by_cases h : V.testBit i = V.testBit c
  · have h' : (V.testBit i == V.testBit c) = true := by simpa using h
    rw [if_pos h']
    by_cases h1 : x = i
    · subst h1; simp [h]
    · by_cases h2 : x = c
      · subst h2; simp [h1, h]
      · simp [h1, h2]
  · have h' : ¬ (V.testBit i == V.testBit c) = true := by simpa using h
    rw [if_neg h']
    simp only [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow]
    by_cases h1 : x = i
    · subst h1
      cases hv : V.testBit x <;> cases hc : V.testBit c <;> simp_all [hic.symm, hic]
    · by_cases h2 : x = c
      · subst h2
        cases hv : V.testBit i <;> cases hc : V.testBit x <;> simp_all [hic.symm, hic]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]

/-- the relabelling `piI` applied to a bitset (five swaps) -/
@[expose] def relabelBits (V : ℕ) : ℕ :=
  swapBits (swapBits (swapBits (swapBits (swapBits V 1 305530) 2 5604) 3 221549) 4 266275) 5 186844

theorem piF_ite (y : ℕ) : piF y =
    if y = 1 then 305530 else if y = 305530 then 1 else
    if y = 2 then 5604 else if y = 5604 then 2 else
    if y = 3 then 221549 else if y = 221549 then 3 else
    if y = 4 then 266275 else if y = 266275 then 4 else
    if y = 5 then 186844 else if y = 186844 then 5 else y := by
  unfold piF
  simp only [nIf_beq]

/-- one transposition of points -/
@[expose] def pj (i c x : ℕ) : ℕ := if x = i then c else if x = c then i else x

theorem pj_chain (x : ℕ) :
    pj 1 305530 (pj 2 5604 (pj 3 221549 (pj 4 266275 (pj 5 186844 x)))) = piF x := by
  rw [piF_ite]
  rcases (by omega : x = 1 ∨ x = 305530 ∨ x = 2 ∨ x = 5604 ∨ x = 3 ∨ x = 221549 ∨ x = 4 ∨
      x = 266275 ∨ x = 5 ∨ x = 186844 ∨ (x ≠ 1 ∧ x ≠ 305530 ∧ x ≠ 2 ∧ x ≠ 5604 ∧ x ≠ 3 ∧
      x ≠ 221549 ∧ x ≠ 4 ∧ x ≠ 266275 ∧ x ≠ 5 ∧ x ≠ 186844)) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  all_goals first
    | (simp only [pj, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7,
        if_neg h8, if_neg h9, if_neg h10]; done)
    | decide

theorem testBit_relabelBits_piF (V x : ℕ) : (relabelBits V).testBit x = V.testBit (piF x) := by
  unfold relabelBits
  rw [testBit_swapBits _ _ _ _ (by norm_num), testBit_swapBits _ _ _ _ (by norm_num),
    testBit_swapBits _ _ _ _ (by norm_num), testBit_swapBits _ _ _ _ (by norm_num),
    testBit_swapBits _ _ _ _ (by norm_num), ← pj_chain]
  rfl

theorem testBit_relabelBits (V x : ℕ) : (relabelBits V).testBit x = V.testBit (piI x) := by
  rw [testBit_relabelBits_piF, piF_eq]

end CFSG.LeanEval.Ore.Fi24S
