module

public import LeanEval.Ore.Sporadic.Fi24S3.Bridge

/-!
# Fi24' S3: chunked evaluation

The Benes evaluator `apF (letN NW)` costs ~8 MB of kernel cache per letter application, so long words are
evaluated chunk by chunk, each chunk in its own declaration.  `apF_flatten_steps` glues the chunk results.
-/

public section

namespace CFSG.LeanEval.Ore.Fi24S3

open CFSG.KC.Fi24Base CFSG.KC.Fi24NetPt CFSG.Sporadic.Fi24.Native

/-- cut a word into pieces of length `n` -/
@[expose] def chunks (n : ℕ) (w : List ℕ) : List (List ℕ) :=
  (List.range ((w.length + n - 1) / n)).map fun k => (w.drop (k * n)).take n

theorem apF_append (f : ℕ → ℕ → ℕ) (u v : List ℕ) (x : ℕ) :
    apF f (u ++ v) x = apF f u (apF f v x) := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    rw [List.cons_append, CFSG.KS.Fi24Base.apF_cons, CFSG.KS.Fi24Base.apF_cons, ih]

theorem apF_nil (f : ℕ → ℕ → ℕ) (x : ℕ) : apF f [] x = x := rfl

theorem apF_flatten_steps (f : ℕ → ℕ → ℕ) : ∀ (cs : List (List ℕ)) (qs : ℕ → ℕ),
    (∀ k < cs.length, apF f (cs.getD k []) (qs (k + 1)) = qs k) →
    apF f cs.flatten (qs cs.length) = qs 0
  | [], qs, _ => rfl
  | c :: cs, qs, h => by
    rw [List.flatten_cons, apF_append]
    have ih := apF_flatten_steps f cs (fun k => qs (k + 1)) (fun k hk => h (k + 1) (by simpa using hk))
    have e : qs (c :: cs).length = qs (cs.length + 1) := rfl
    rw [e]
    rw [ih]
    exact h 0 (by simp)

theorem eqB_of_six (u v : List ℕ)
    (h0 : apF (letN CFSG.KD.Fi24Net.NW) u 0 = apF (letN CFSG.KD.Fi24Net.NW) v 0)
    (h1 : apF (letN CFSG.KD.Fi24Net.NW) u 305530 = apF (letN CFSG.KD.Fi24Net.NW) v 305530)
    (h2 : apF (letN CFSG.KD.Fi24Net.NW) u 5604 = apF (letN CFSG.KD.Fi24Net.NW) v 5604)
    (h3 : apF (letN CFSG.KD.Fi24Net.NW) u 221549 = apF (letN CFSG.KD.Fi24Net.NW) v 221549)
    (h4 : apF (letN CFSG.KD.Fi24Net.NW) u 266275 = apF (letN CFSG.KD.Fi24Net.NW) v 266275)
    (h5 : apF (letN CFSG.KD.Fi24Net.NW) u 186844 = apF (letN CFSG.KD.Fi24Net.NW) v 186844) :
    eqB (letN CFSG.KD.Fi24Net.NW) u v = true := by
  have hB : chainBase.toList = [0, 305530, 5604, 221549, 266275, 186844] := rfl
  unfold eqB
  rw [CFSG.KS.Fi24Base.eqL_eq, hB]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨h0, h1, h2, h3, h4, h5⟩

end CFSG.LeanEval.Ore.Fi24S3
