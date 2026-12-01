module

public import LeanEval.Ore.Sporadic.Fi23.BigLab

/-!
# Fi23 × CertKitBig: the computable label

`labC p q = lab0 (τ_p⁻¹ q)` with `lab0 r = [r = 0] + [D₀ r = r]`, `D₀ = ρ d` evaluated as a word in the
generator tables, and `τ_p = τ_{0,k}` the transversal with `τ_p(0) = p` (`k = POSJ 0 p`).
`labC_eq` : `labC = labS` on points.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Fi23S

open Equiv CFSG.LeanEval.Ore.CertKitBig CFSG.Sporadic.Fi23 CFSG.Sporadic.Th CFSG.Sporadic.Th.Native
  CFSG.Perm CFSG.Perm.Native CFSG.KD.Fi23K CFSG.KC.Fi23K CFSG.Sporadic.Fi23.Native CFSG.KS.PEnum

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

/-- pointwise evaluation of `ρ (wordJ w)` through the generator tables -/
@[expose] def wordEv (w : List ℕ) (q : ℕ) : ℕ :=
  w.foldr (fun x q => if x = 0 then tb G 39 q else tb G 40 q) q

/-- `ρ d` pointwise: `d = (word)^7` -/
@[expose] def dEv (r : ℕ) : ℕ := (wordEv dWord)^[7] r

/-- the computable label -/
@[expose] def labC (p q : ℕ) : ℕ :=
  (if tinv 0 (r32 (POSJ 0) p) q = 0 then 1 else 0) +
    (if dEv (tinv 0 (r32 (POSJ 0) p) q) = tinv 0 (r32 (POSJ 0) p) q then 1 else 0)

/-- Evaluating a word on a point below `31671` yields a point below `31671`. -/
theorem wordEv_lt (w : List ℕ) {q : ℕ} (hq : q < 31671) : wordEv w q < 31671 := by
  induction w with
  | nil => exact hq
  | cons x w ih =>
    simp only [wordEv, List.foldr_cons] at ih ⊢
    split_ifs
    · exact rng 39 (by norm_num) _ ih
    · exact rng 40 (by norm_num) _ ih

/-- Evaluating a word on points agrees with the action of the permutation `ρ (wordJ w)` on indices below `31671`. -/
theorem wordEv_eq (w : List ℕ) : ∀ q : ℕ, q < 31671 → wordEv w q = app (ρ (wordJ w)) q := by
  induction w with
  | nil => intro q hq; simp [wordEv, wordJ, app, hq]
  | cons x w ih =>
    intro q hq
    have h1 : wordEv w q < 31671 := wordEv_lt w hq
    have e : wordEv (x :: w) q = (if x = 0 then tb G 39 (wordEv w q) else tb G 40 (wordEv w q)) := rfl
    have e2 : wordJ (x :: w) = (if x = 0 then a else b) * wordJ w := by
      simp [wordJ]
    rw [e, e2, map_mul, app_mul, ← ih q hq]
    by_cases hx : x = 0
    · simp only [hx, if_true]
      have := rep_tb39 (wordEv w q) h1
      simp only [app, h1, dif_pos]
      exact this.symm
    · simp only [hx, if_false]
      have := rep_tb40 (wordEv w q) h1
      simp only [app, h1, dif_pos]
      exact this.symm

/-- The computed image `dEv r` equals the index action `idx 31671 d r` of the involution `d`. -/
theorem dEv_eq (r : ℕ) (hr : r < 31671) : dEv r = idx 31671 d r := by
  have hlt : ∀ k, (wordEv dWord)^[k] r < 31671 := by
    intro k
    induction k with
    | zero => exact hr
    | succ k ih => rw [Function.iterate_succ_apply']; exact wordEv_lt _ ih
  have hpow : ∀ k, (wordEv dWord)^[k] r = app (ρ (wordJ dWord) ^ k) r := by
    intro k
    induction k with
    | zero => simp [app, hr]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, wordEv_eq _ _ (by rw [ih.symm]; exact hlt k), pow_succ',
        app_mul]
  have hd : ρ d = ρ (wordJ dWord) ^ 7 := by unfold d; rw [map_pow]
  unfold dEv
  rw [hpow 7, ← hd]
  simp [app, hr, ρ_val d r hr]

end CFSG.LeanEval.Ore.Fi23S
