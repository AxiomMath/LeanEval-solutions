module

public import LeanEval.Ore.Lie.GLCore.Split2Greedy
public import Mathlib.Data.Nat.Bitwise

/-!
# split_two, regime C: bitmask vectors over a field with two elements

`vb K N m` is the vector of the low `N` bits of `m`.  XOR of masks is addition of vectors.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

section
variable {K : Type*} [Field K]

@[expose] def vb (K : Type*) [Field K] (N m : ℕ) : Fin N → K := fun i => if m.testBit i then 1 else 0

theorem two_eq_zero_of_card [Finite K] (hK : Nat.card K = 2) : (1 : K) + 1 = 0 := by
  rw [one_add_one_eq_two]; exact card_two_char hK

theorem vb_xor [Finite K] (hK : Nat.card K = 2) (N a b : ℕ) :
    vb K N (a ^^^ b) = vb K N a + vb K N b := by
  have h := two_eq_zero_of_card hK
  funext i
  simp only [vb, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i <;> cases b.testBit i <;> simp [h]

theorem vb_zero (N : ℕ) : vb K N 0 = 0 := by
  funext i; simp [vb]

theorem vb_eq_iff (N a b : ℕ) : vb K N a = vb K N b ↔ a % 2 ^ N = b % 2 ^ N := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hi : i < N
    · have := congrFun h ⟨i, hi⟩
      simp only [vb] at this
      simp only [hi, decide_true, Bool.true_and]
      by_cases ha : a.testBit i <;> by_cases hb : b.testBit i <;> simp_all
    · simp [hi]
  · intro h
    funext ⟨i, hi⟩
    have := congrArg (fun m => m.testBit i) h
    simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and] at this
    simp [vb, this]

theorem vb_eq_zero_iff (N a : ℕ) : vb K N a = 0 ↔ a % 2 ^ N = 0 := by
  rw [← vb_zero (K := K) N, vb_eq_iff]; simp

theorem exists_vb [Finite K] (hK : Nat.card K = 2) (N : ℕ) (v : Fin N → K) :
    ∃ m, v = vb K N m := by
  let f : Fin (2 ^ N) → (Fin N → K) := fun m => vb K N m
  have hinj : Function.Injective f := by
    intro a b h
    have := (vb_eq_iff N a b).1 h
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  have hc : Nat.card (Fin N → K) = Nat.card (Fin (2 ^ N)) := by
    rw [natCard_vec hK, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hbij := hinj.bijective_of_nat_card_le hc.le
  obtain ⟨m, hm⟩ := hbij.2 v
  exact ⟨m, hm.symm⟩

theorem exists_vb' [Finite K] (hK : Nat.card K = 2) (N : ℕ) (v : Fin N → K) :
    ∃ m, m < 2 ^ N ∧ v = vb K N m := by
  obtain ⟨m, hm⟩ := exists_vb hK N v
  refine ⟨m % 2 ^ N, Nat.mod_lt _ (by positivity), ?_⟩
  rw [hm]; exact (vb_eq_iff N _ _).2 (by rw [Nat.mod_mod])

/-- column masks as a matrix. -/
@[expose] def mc (K : Type*) [Field K] (N : ℕ) (cols : List ℕ) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun i j => vb K N (cols.getD j 0) i

/-- apply the matrix given by column masks to a mask. -/
@[expose] def mulB (N : ℕ) (cols : List ℕ) (v : ℕ) : ℕ :=
  (List.range N).foldl (fun acc j => if v.testBit j then acc ^^^ cols.getD j 0 else acc) 0

theorem foldl_mulB [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (v : ℕ) :
    ∀ m acc, vb K N ((List.range m).foldl
      (fun acc j => if v.testBit j then acc ^^^ cols.getD j 0 else acc) acc) =
      vb K N acc + ∑ j ∈ Finset.range m, (if v.testBit j then vb K N (cols.getD j 0) else 0) := by
  intro m
  induction m with
  | zero => intro acc; simp
  | succ m ih =>
    intro acc
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    by_cases hb : v.testBit m
    · simp only [hb, if_true, vb_xor hK]
      rw [ih acc]; abel
    · have := ih acc
      simp only [hb, Bool.false_eq_true, if_false, add_zero]
      exact this

theorem vb_mulB [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (v : ℕ) :
    vb K N (mulB N cols v) = (mc K N cols) *ᵥ (vb K N v) := by
  unfold mulB
  rw [foldl_mulB hK, vb_zero, zero_add,
    ← Fin.sum_univ_eq_sum_range (fun j => (if v.testBit j then vb K N (cols.getD j 0) else 0)) N]
  funext i
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, mc, Matrix.of_apply, vb]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hb : v.testBit j <;> simp [hb, vb]

/-- `A - 1` on masks. -/
@[expose] def tB (N : ℕ) (cols : List ℕ) (v : ℕ) : ℕ := mulB N cols v ^^^ v

theorem vb_tB [Finite K] (hK : Nat.card K = 2) (N : ℕ) (cols : List ℕ) (v : ℕ) :
    vb K N (tB N cols v) = (mc K N cols - 1) *ᵥ (vb K N v) := by
  have h := two_eq_zero_of_card hK
  unfold tB
  rw [vb_xor hK, vb_mulB hK, Matrix.sub_mulVec, Matrix.one_mulVec]
  have : ∀ w : Fin N → K, w + w = 0 := by
    intro w
    have : w + w = (1 + 1 : K) • w := by rw [add_smul, one_smul]
    rw [this, h, zero_smul]
  rw [sub_eq_add_neg]
  have hn : ∀ w : Fin N → K, -w = w := by
    intro w; rw [neg_eq_iff_add_eq_zero]; exact this w
  rw [hn]

/-- parity of the overlap of two masks on the low `N` bits. -/
@[expose] def parB (N a b : ℕ) : Bool :=
  (List.range N).foldl (fun s j => s != (a.testBit j && b.testBit j)) false

theorem foldl_parB [Finite K] (hK : Nat.card K = 2) (a b : ℕ) :
    ∀ m (s : Bool), (if (List.range m).foldl (fun s j => s != (a.testBit j && b.testBit j)) s then (1 : K) else 0) =
      (if s then 1 else 0) + ∑ j ∈ Finset.range m, (if a.testBit j && b.testBit j then (1 : K) else 0) := by
  have h := two_eq_zero_of_card hK
  intro m
  induction m with
  | zero => intro s; cases s <;> simp
  | succ m ih =>
    intro s
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ,
      ← add_assoc, ← ih s]
    cases hf : (List.range m).foldl (fun s j => s != (a.testBit j && b.testBit j)) s <;>
      cases ht : (a.testBit m && b.testBit m) <;> simp [h]

theorem dot_vb [Finite K] (hK : Nat.card K = 2) (N a b : ℕ) :
    vb K N a ⬝ᵥ vb K N b = if parB N a b then 1 else 0 := by
  unfold parB
  rw [foldl_parB hK]
  simp only [Bool.false_eq_true, if_false, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun j => (if a.testBit j && b.testBit j then (1 : K) else 0)) N]
  unfold dotProduct
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [vb]
  by_cases ha : a.testBit j <;> by_cases hb : b.testBit j <;> simp [ha, hb]

end
end CFSG.LeanEval.Ore.GLCore
