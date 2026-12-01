module

public import LeanEval.Ore.Sporadic.MLoc.J3A.Link
public import LeanEval.Ore.Sporadic.MLoc.J3A.Codes
public import LeanEval.Ore.Sporadic.MLoc.J3A.Chunks

/-!
# J3A: chunked evaluation of the chain program (kernel memory)

`okChunk f c w R i` checks the `i`-th block of `c` letters of `w`: the product of the block, times the code
`R (i+1)` of the rest, is `R i`.
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.J3A

open CFSG.KD.BrFi24

/-- product of the codes `f z` of the letters of `w`, followed by `acc` -/
@[expose] noncomputable def wf {α : Type} (f : α → ℕ) (acc : ℕ) (w : List α) : ℕ :=
  w.foldr (fun z a => MUL (f z) a) acc

theorem wf_nil {α : Type} (f : α → ℕ) (acc : ℕ) : wf f acc [] = acc := by
  unfold wf; rw [List.foldr_nil]

theorem wf_append {α : Type} (f : α → ℕ) (acc : ℕ) (u v : List α) :
    wf f acc (u ++ v) = wf f (wf f acc v) u := by
  unfold wf; rw [List.foldr_append]

theorem wcode_eq_wf (L : ℕ → ℕ) (w : List ℤ) : wcode L w = wf (letCode L) ONE w := rfl

theorem wcodeL_eq_wf (L : ℕ → ℕ) (w : List ℕ) : wcodeL L w = wf L ONE w := rfl

@[expose] noncomputable def okChunk {α : Type} (f : α → ℕ) (c : ℕ) (w : List α) (R : ℕ → ℕ) (i : ℕ) : Bool :=
  Nat.beq (wf f (R (i + 1)) ((w.drop (c * i)).take c)) (R i)

theorem wf_of_chunks {α : Type} (f : α → ℕ) (c : ℕ) (w : List α) (n : ℕ) (hn : w.length ≤ c * n)
    (R : ℕ → ℕ) (hRn : R n = ONE) (h : ∀ i < n, okChunk f c w R i = true) :
    R 0 = wf f ONE w := by
  have key : ∀ k, k ≤ n → R (n - k) = wf f ONE (w.drop (c * (n - k))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero, hRn, List.drop_of_length_le hn, wf_nil]
    | succ k ih =>
      intro hk
      have hi : n - (k + 1) < n := by omega
      have h1 := Nat.eq_of_beq_eq_true (h _ hi)
      have e1 : n - (k + 1) + 1 = n - k := by omega
      rw [e1] at h1
      rw [← h1, ih (by omega)]
      have e2 : c * (n - k) = c * (n - (k + 1)) + c := by
        rw [← e1, Nat.mul_succ]
      have e3 : (w.drop (c * (n - (k + 1)))).drop c = w.drop (c * (n - k)) := by
        rw [List.drop_drop, e2]
      rw [← wf_append, ← e3, List.take_append_drop]
  have := key n le_rfl
  rwa [Nat.sub_self, Nat.mul_zero, List.drop_zero] at this

end CFSG.LeanEval.Ore.J3A
