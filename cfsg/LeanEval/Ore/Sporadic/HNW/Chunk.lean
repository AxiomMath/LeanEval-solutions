module

public import LeanEval.Ore.Sporadic.HNW.Engine

/-!
# HN: chunked evaluation of very long words

A long word in the normal form of `Z/2 * Z/3` is a product of blocks `a x₁ a x₂ a x₃ a x₄`
(`xᵢ ∈ {b, b⁻¹}`), i.e. of one of 16 chunk elements, plus a few single letters.  The chunk
matrices `T4 i` are computed once (the kernel caches them), and a word of `n` letters then costs
about `n/8` packed multiplications.  Only positive letters occur (index `l ↦ T4 (l-1)`).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.HNW

open CFSG.KC.Ord CFSG.KS.SporSch.LyM CFSG.Sporadic.He.Native CFSG.Sporadic.HNSchreier
  CFSG.Sporadic.HNSchreier.Native CFSG.Sporadic.LySchreier CFSG.KD.OrdHN

/-- chunk `i < 16`: four blocks `a x`, `x = b` iff the bit is set; `16 = a`, `17 = b`, otherwise `b⁻¹` -/
@[expose] def chunkW (i : ℕ) : List ℤ :=
  if i < 16 then (List.range 4).flatMap (fun j => [1, if i.testBit j then 2 else -2])
  else if i = 16 then [1] else if i = 17 then [2] else [-2]

@[expose] noncomputable def T4 (i : ℕ) : Nat := PW Gab GabI (chunkW i)

@[expose] noncomputable def g4 (i : ℕ) : JH := evalWord CFSG.LeanEval.Ore.HNData.abg (chunkW i)

theorem PR_T4 (i : ℕ) : PR (T4 i) (g4 i) := PR_PW PR_Gab PR_GabI (chunkW i)

/-- packed product of chunk letters (positive integers `l ↦ T4 (l-1)`) -/
@[expose] noncomputable def PWc (w : List Int) : Nat := wordR 5 13 1729 133 9 L H CM RM T4 T4 ONE w

theorem PR_wordR_pos {G GI : ℕ → ℕ} {g : ℕ → JH} (hG : ∀ i, PR (G i) (g i)) :
    ∀ (w : List Int), (∀ l ∈ w, 0 < l) → ∀ {X : Nat} {x : JH}, PR X x →
      PR (wordR 5 13 1729 133 9 L H CM RM G GI X w) (x * evalWord g w)
  | [], _, X, x, h => by
    have : wordR 5 13 1729 133 9 L H CM RM G GI X [] = X := rfl
    rw [this, evalWord_nil, mul_one]; exact h
  | l :: w, hw, X, x, h => by
    have hl : 0 < l := hw l (List.mem_cons_self ..)
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = Int.ofNat (m + 1) := ⟨l.toNat - 1, by simp only [Int.ofNat_eq_natCast]; omega⟩
    have e : wordR 5 13 1729 133 9 L H CM RM G GI X (Int.ofNat (m + 1) :: w) =
        wordR 5 13 1729 133 9 L H CM RM G GI
          (mulR 5 13 1729 133 9 L H CM RM X (letterR G GI (Int.ofNat (m + 1)))) w :=
      strictN_val _ (fun X => wordR 5 13 1729 133 9 L H CM RM G GI X w)
    have hlet : PR (letterR G GI (Int.ofNat (m + 1))) (letterVal g (Int.ofNat (m + 1))) := by
      have e1 : letterR G GI (Int.ofNat (m + 1)) = G m := rfl
      have e2 : letterVal g (Int.ofNat (m + 1)) = g m := by simp [letterVal]
      rw [e1, e2]; exact hG m
    rw [e, evalWord_cons, ← mul_assoc]
    exact PR_wordR_pos hG w (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl')) (h.mul hlet)

theorem PR_PWc (w : List Int) (hw : ∀ l ∈ w, 0 < l) : PR (PWc w) (evalWord g4 w) := by
  have := PR_wordR_pos (G := T4) (GI := T4) PR_T4 w hw PR.one
  rwa [one_mul] at this

end CFSG.LeanEval.Ore.HNW
