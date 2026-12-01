module

public import LeanEval.Ore.Sporadic.HNCls.Basic
public import LeanEval.Ore.Sporadic.HNFix.Link
public import LeanEval.Ore.Sporadic.FixKit.HNInst
public import CFSG.Sporadic.HNSchreier.Separating
public import CFSG.Sporadic.HNSchreier.Sylow3

/-!
# Point evaluation of words in the 1140000-point model

`evalW w x` computes `(wordPerm w) x` on natural numbers from the packed corpus archive `gN`
(`a0 i = (gN >>> 8(12+8i)) % 2^32`, `a1 i = (gN >>> 8(16+8i)) % 2^32`).  Equality of two words in `PH`
follows from equality at the 22 base points (`eq_one_of_fix_base`).
-/

public section

namespace CFSG.LeanEval.Ore.HNCls

open CFSG.Sporadic.HNSchreier _root_.Ore.HNFix

/-- the `c`-th generator (`0 = a0`, `1 = a1`) at the point `x`, read from the archive -/
@[expose] noncomputable def stepC (c x : ℕ) : ℕ := (gN >>> (8 * (12 + 8 * x + 4 * c))) % 2 ^ 32

/-- `bits N a b` : the `b` bits of `N` starting at bit `a` -/
@[expose] def bits (N a b : ℕ) : ℕ := (N >>> a) % 2 ^ b

theorem bits_bits (N a b a' b' : ℕ) (h : b' + a' ≤ b) : bits (bits N a b) a' b' = bits N (a + a') b' := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [bits, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hi : i < b'
  · have h1 : a' + i < b := by omega
    have e : a + a' + i = a + (a' + i) := by omega
    simp [hi, h1, e]
  · simp [hi]

/-- 10000-point slices of the archive -/
@[expose] noncomputable def sl1 (t : ℕ) : ℕ := bits gN (8 * (12 + 80000 * t)) 640000

/-- 100-point slices (`t` = 10000-block, `u` = 100-block inside it) -/
@[expose] noncomputable def sl2 (t u : ℕ) : ℕ := bits (sl1 t) (6400 * u) 6400

/-- strict application: forces `y` to a literal before continuing (so that shared sub-computations hit the kernel cache) -/
@[expose] noncomputable def sN (y : ℕ) (k : ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (k 0) (fun n _ => k (n + 1)) y

theorem sN_eq (y : ℕ) (k : ℕ → ℕ) : sN y k = k y := by
  cases y <;> rfl

/-- the `c`-th generator at `x`, read through the slices (small intermediate numbers) -/
@[expose] noncomputable def stepS (c x : ℕ) : ℕ :=
  sN (x / 10000) fun t => sN (x / 100 % 100) fun u => bits (sl2 t u) (64 * (x % 100) + 32 * c) 32

theorem stepS_eq (c x : ℕ) (hc : c < 2) (hx : x < 1140000) : stepS c x = stepC c x := by
  have h1 : 6400 * (x / 100 % 100) + (64 * (x % 100) + 32 * c) + 32 ≤ 640000 := by omega
  unfold stepS
  rw [sN_eq, sN_eq]
  unfold sl2
  rw [bits_bits _ _ _ _ _ (by omega), sl1, bits_bits _ _ _ _ _ (by omega)]
  unfold stepC bits
  have : 8 * (12 + 80000 * (x / 10000)) + (6400 * (x / 100 % 100) + (64 * (x % 100) + 32 * c)) =
      8 * (12 + 8 * x + 4 * c) := by omega
  rw [this]

theorem a0_val (i : X) : (a0 i : ℕ) = stepC 0 i := by
  have h := (arch_eq_parts i i.isLt).1
  rw [a0_apply, f0_eq i.isLt, ← h, le32_eq _ (by have h2 : (i : ℕ) < 1140000 := i.isLt; omega)]
  simp [stepC]

theorem a1_val (i : X) : (a1 i : ℕ) = stepC 1 i := by
  have h := (arch_eq_parts i i.isLt).2
  rw [a1_apply, f1_eq i.isLt, ← h, le32_eq _ (by have h2 : (i : ℕ) < 1140000 := i.isLt; omega)]
  simp [stepC]

theorem eq_one_of_card_fix (σ : Equiv.Perm X) (h : Nat.card {x : X // σ x = x} = 1140000) : σ = 1 := by
  ext x
  by_contra hx
  have hx' : ¬ σ x = x := fun e => hx (by rw [e]; rfl)
  have := Finite.card_subtype_lt (p := fun x : X => σ x = x) (x := x) hx'
  have hc : Nat.card X = 1140000 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  omega

theorem a0_mul_a0 : a0 * a0 = 1 := by
  have h : Nat.card {x : X // wordPerm [0, 0] x = x} = 1140000 :=
    FixKit.HN.fixP_sound (by decide +kernel)
  have := eq_one_of_card_fix (wordPerm [0, 0]) h
  simpa [wordPerm, letter] using this

theorem a1_pow_three : a1 * a1 * a1 = 1 := by
  have h : Nat.card {x : X // wordPerm [2, 2, 2] x = x} = 1140000 :=
    FixKit.HN.fixP_sound (by decide +kernel)
  have := eq_one_of_card_fix (wordPerm [2, 2, 2]) h
  simpa [wordPerm, letter, mul_assoc] using this

/-- one letter at a natural-number point (`3 = a1⁻¹ = a1²`, `1 = a0⁻¹ = a0`) -/
@[expose] noncomputable def lstep (l y : ℕ) : ℕ :=
  if l = 0 ∨ l = 1 then stepS 0 y else if l = 2 then stepS 1 y
  else if l = 3 then stepS 1 (stepS 1 y) else y

/-- evaluate a word (rightmost letter first, as `wordPerm`) -/
@[expose] noncomputable def evalW : List ℕ → ℕ → ℕ
  | [], x => x
  | l :: w, x => lstep l (evalW w x)

theorem letter_val (l : ℕ) (hl : l < 4) (y : X) : (letter l y : ℕ) = lstep l y := by
  have h0 : a0⁻¹ = a0 := inv_eq_of_mul_eq_one_right a0_mul_a0
  have h1 : a1⁻¹ = a1 * a1 := inv_eq_of_mul_eq_one_right a1_pow_three
  have hy : (y : ℕ) < 1140000 := y.isLt
  have s0 : stepS 0 y = (a0 y : ℕ) := by rw [stepS_eq 0 y (by norm_num) hy, a0_val]
  have s1 : stepS 1 y = (a1 y : ℕ) := by rw [stepS_eq 1 y (by norm_num) hy, a1_val]
  interval_cases l
  · have e : lstep 0 y = stepS 0 y := by simp [lstep]
    rw [e, s0]; rfl
  · have e : lstep 1 y = stepS 0 y := by simp [lstep]
    rw [e, s0]
    show ((a0⁻¹ : Equiv.Perm X) y : ℕ) = _
    rw [h0]
  · have e : lstep 2 y = stepS 1 y := by simp [lstep]
    rw [e, s1]; rfl
  · have e : lstep 3 y = stepS 1 (stepS 1 y) := by simp [lstep]
    have hz : ((a1 y : X) : ℕ) < 1140000 := (a1 y).isLt
    have e2 : stepS 1 (stepS 1 y) = ((a1 (a1 y) : X) : ℕ) := by
      have h3 := stepS_eq 1 ((a1 y : X) : ℕ) (by norm_num) hz
      rw [s1, h3]; exact (a1_val (a1 y)).symm
    rw [e, e2]
    show ((a1⁻¹ : Equiv.Perm X) y : ℕ) = _
    rw [h1, Equiv.Perm.mul_apply]

theorem wordPerm_val (w : List ℕ) (hw : ∀ l ∈ w, l < 4) (x : X) :
    (wordPerm w x : ℕ) = evalW w x := by
  induction w with
  | nil => simp [wordPerm, evalW]
  | cons l w ih =>
    have hl := hw l (by simp)
    have hw' : ∀ l ∈ w, l < 4 := fun l' h => hw l' (by simp [h])
    have e : wordPerm (l :: w) x = letter l (wordPerm w x) := by
      simp [wordPerm, List.prod_cons]
    rw [e, letter_val l hl, ih hw', evalW]

/-- two words are equal in `Perm X` if they agree at the 22 base points (evaluated from the archive) -/
theorem wordPerm_eq_of_eval (u v : List ℕ) (hu : ∀ l ∈ u, l < 4) (hv : ∀ l ∈ v, l < 4)
    (h : ∀ k : Fin 22, evalW u (baseX k).val = evalW v (baseX k).val) :
    wordPerm u = wordPerm v := by
  have hm : (wordPerm u)⁻¹ * wordPerm v ∈ PH :=
    PH.mul_mem (PH.inv_mem (wordPerm_mem u)) (wordPerm_mem v)
  have := eq_one_of_fix_base hm fun k => by
    have e : wordPerm u (baseX k) = wordPerm v (baseX k) :=
      Fin.ext (by rw [wordPerm_val u hu, wordPerm_val v hv]; exact h k)
    rw [Equiv.Perm.mul_apply, ← e]; exact Equiv.symm_apply_apply _ _
  have this : (wordPerm u)⁻¹ * wordPerm v = 1 := this
  exact inv_mul_eq_one.mp (by simpa using this)

theorem baseX_mem_baseList (k : Fin 22) : (baseX k).val ∈ CFSG.Sporadic.HNSchreier.Data.baseList := by
  rw [← baseList_get k]
  have hk : k.val < CFSG.Sporadic.HNSchreier.Data.baseList.length := by rw [base_facts.1]; exact k.isLt
  have e : CFSG.Sporadic.HNSchreier.Data.baseList[k.val]! =
      CFSG.Sporadic.HNSchreier.Data.baseList[k.val]'hk := by
    simp [List.getElem!_eq_getElem?_getD, hk]
  rw [e]
  exact List.getElem_mem hk

/-- a word given as a string of digits (one character per letter) -/
@[expose] def strW (s : String) : List ℕ := s.toList.map fun c => c.toNat - 48

/-- kernel-friendly evaluation: letters are applied from the head of the list (so feed it `w.reverse`) -/
@[expose] noncomputable def evalS (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun x => x) (fun a _ ih x => sN (lstep a x) ih) l

theorem evalS_eq (l : List ℕ) (x : ℕ) : evalS l x = l.foldl (fun y a => lstep a y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => show sN (lstep a x) (evalS l) = _; rw [sN_eq, ih]; rfl

theorem evalS_reverse (w : List ℕ) (x : ℕ) : evalS w.reverse x = evalW w x := by
  rw [evalS_eq, List.foldl_reverse]
  induction w with
  | nil => rfl
  | cons a w ih => simp only [List.foldr_cons, evalW]; rw [← ih]

/-- loop `f (n-1), …, f 0` over a state (strict; the first applied is the highest index) -/
@[expose] noncomputable def loopN (n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun s => s) (fun i ih s => sN (f i s) ih) n

theorem loopN_succ (n : ℕ) (f : ℕ → ℕ → ℕ) (s : ℕ) : loopN (n + 1) f s = loopN n f (f n s) := by
  show sN (f n s) (loopN n f) = _
  rw [sN_eq]

/-- the `i`-th letter of a packed word (2 bits per letter) -/
@[expose] def letterAt (W i : ℕ) : ℕ := (W >>> (2 * i)) % 4

/-- the word of length `n` packed in `W`, leftmost letter = index 0 -/
@[expose] def unpack (W n : ℕ) : List ℕ := (List.range n).map (letterAt W)

/-- evaluation of a packed word at a point -/
@[expose] noncomputable def evalP (W n x : ℕ) : ℕ := loopN n (fun i s => lstep (letterAt W i) s) x

theorem unpack_succ (W n : ℕ) : unpack W (n + 1) = unpack W n ++ [letterAt W n] := by
  simp [unpack, List.range_succ]

theorem evalW_append_single (u : List ℕ) (a x : ℕ) : evalW (u ++ [a]) x = evalW u (lstep a x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append, evalW]; rw [ih]

theorem evalP_eq (W n x : ℕ) : evalP W n x = evalW (unpack W n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    unfold evalP at *
    rw [loopN_succ, ih, unpack_succ, evalW_append_single]

theorem unpack_lt (W n : ℕ) : ∀ l ∈ unpack W n, l < 4 := by
  intro l hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hl
  exact Nat.mod_lt _ (by norm_num)

/-- **Conjugacy check**: `X * K = R * X` in `Perm X`, from agreement at the 22 base points. -/
theorem wordPerm_conj_of_evalP (WX nX WK nK : ℕ) (r : List ℕ) (hr : ∀ l ∈ r, l < 4)
    (h : CFSG.Sporadic.HNSchreier.Data.baseList.all
      (fun b => evalP WX nX (evalP WK nK b) == evalW r (evalP WX nX b)) = true) :
    wordPerm (unpack WX nX ++ unpack WK nK) = wordPerm (r ++ unpack WX nX) := by
  refine wordPerm_eq_of_eval _ _ ?_ ?_ fun k => ?_
  · intro l hl
    rcases List.mem_append.1 hl with h | h <;> exact unpack_lt _ _ l h
  · intro l hl
    rcases List.mem_append.1 hl with h | h
    · exact hr l h
    · exact unpack_lt _ _ l h
  · have := List.all_eq_true.1 h _ (baseX_mem_baseList k)
    simp only [beq_iff_eq] at this
    simp only [evalP_eq] at this
    have e1 : ∀ (u v : List ℕ) (x : ℕ), evalW (u ++ v) x = evalW u (evalW v x) := by
      intro u v x; induction u with
      | nil => rfl
      | cons a u ih => simp only [List.cons_append, evalW]; rw [ih]
    rw [e1, e1]; exact this

end CFSG.LeanEval.Ore.HNCls
