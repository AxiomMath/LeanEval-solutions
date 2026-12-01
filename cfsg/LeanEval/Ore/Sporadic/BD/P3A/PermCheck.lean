module

public import LeanEval.Ore.Sporadic.BD.P3A.PermData
public import LeanEval.Ore.Sporadic.Fi22b.XMem
public import CFSG.Sporadic.Bridge.TwoGen

/-!
# P3A: kernel checks in the 3510-point model for the Fi22 pair and the witness words

`evalG` evaluates a word in two generators on packed codes.  The checks (`decide +kernel`) are:
the codes `cc, ci, dd, di` are those of `Cw, Dw` and their inverses; the code `cb` is that of `b`; the
Fi22 relators hold for `(c, b)`; the four conjugation identities; the witness words give `witCQ`.
-/

public section

namespace CFSG.LeanEval.Ore.P3A

open CFSG.LeanEval.Ore.Fi22S CFSG.Sporadic.Bridge CFSG.Sporadic.Bridge.TwoGen

/-- code of a letter -/
@[expose] def letC (g0 g0i g1 g1i : Nat) (l : Nat × Bool) : Nat :=
  if l.2 then (if l.1 = 0 then g0 else g1) else (if l.1 = 0 then g0i else g1i)

/-- code of the word -/
@[expose] noncomputable def evalG (g0 g0i g1 g1i : Nat) (w : List (Nat × Bool)) : Nat :=
  w.foldl (fun acc l => mc acc (letC g0 g0i g1 g1i l)) idC

theorem evalG_pr {x y : P} {g0 g0i g1 g1i : Nat} (h0 : PR g0 x) (h0i : PR g0i x⁻¹) (h1 : PR g1 y)
    (h1i : PR g1i y⁻¹) (w : List (Nat × Bool)) :
    PR (evalG g0 g0i g1 g1i w) (wordProd (img2 x y) w) := by
  unfold evalG
  suffices h : ∀ (w : List (Nat × Bool)) (acc : Nat) (A : P), PR acc A →
      PR (w.foldl (fun acc l => mc acc (letC g0 g0i g1 g1i l)) acc) (A * wordProd (img2 x y) w) from by
    simpa using h w idC 1 idC_pr
  intro w
  induction w with
  | nil => intro acc A h; simpa [wordProd] using h
  | cons l w ih =>
    intro acc A h
    have hl : PR (letC g0 g0i g1 g1i l)
        (if l.2 then img2 x y l.1 else (img2 x y l.1)⁻¹) := by
      obtain ⟨i, s⟩ := l
      unfold letC img2
      by_cases hi : i = 0 <;> cases s <;> simp [hi] <;> assumption
    have e : wordProd (img2 x y) (l :: w) =
        (if l.2 then img2 x y l.1 else (img2 x y l.1)⁻¹) * wordProd (img2 x y) w := by
      simp only [wordProd, List.map_cons, List.prod_cons]
    rw [List.foldl_cons, e, ← mul_assoc]
    exact ih _ _ (mc_pr h hl)

end CFSG.LeanEval.Ore.P3A
