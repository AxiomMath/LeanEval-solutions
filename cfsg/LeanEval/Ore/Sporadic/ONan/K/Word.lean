module

public import LeanEval.Ore.Sporadic.ONan.K.Idx
public import LeanEval.Ore.Sporadic.ONan.K.Rep

/-!
# O'Nan, class certificate of `L3(7):2`: words in `ga, gb`

`xl wA wB l` is the `ga, gb`-word of the letter `l ∈ {A, B, A⁻¹, B⁻¹}` (`0..3`), where `A, B` are
the words `wA, wB`; `expand` substitutes.  `ga² = 1`, `gb⁴ = 1` give inverses of words.
-/

public section

namespace CFSG.LeanEval.Ore.ONK

open CFSG.Sporadic.ON CFSG.Sporadic.ON.Native CFSG.LeanEval.Ore.CertKitFast

theorem gw_append (u v : List ℕ) : gw (u ++ v) = gw u * gw v := by
  unfold gw; simp [List.map_append, List.prod_append]

theorem ga_sq : ga * ga = 1 := by
  apply mat_injective
  rw [mat_mul, mat_one, mat_ga]; exact mA_sq

theorem gb_four : gb * gb * gb * gb = 1 := by
  apply mat_injective
  rw [mat_mul, mat_mul, mat_mul, mat_one, mat_gb]
  have := mB_pow
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one] at this
  exact this

/-- the inverse word -/
@[expose] def winv (w : List ℕ) : List ℕ :=
  (w.reverse.map fun l => if l = 0 then [0] else [1, 1, 1]).flatten

theorem gl_zero : gl 0 = ga := by simp [gl]

theorem gl_ne {l : ℕ} (h : l ≠ 0) : gl l = gb := by simp [gl, h]

theorem gl_inv (l : ℕ) : (gl l)⁻¹ = gw (if l = 0 then [0] else [1, 1, 1]) := by
  by_cases h : l = 0
  · subst h
    simp only [if_true, gw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      gl_zero]
    exact inv_eq_of_mul_eq_one_right ga_sq
  · simp only [h, if_false, gw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, gl_ne (show 1 ≠ 0 by norm_num), gl_ne h]
    refine inv_eq_of_mul_eq_one_right ?_
    simpa [mul_assoc] using gb_four

theorem gw_winv (w : List ℕ) : gw (winv w) = (gw w)⁻¹ := by
  induction w with
  | nil => simp [winv, gw]
  | cons l w ih =>
    have e : winv (l :: w) = winv w ++ (if l = 0 then [0] else [1, 1, 1]) := by
      simp [winv, List.reverse_cons, List.map_append]
    rw [e, gw_append, ih]
    have : gw (l :: w) = gl l * gw w := by simp [gw]
    rw [this, mul_inv_rev, gl_inv]

@[expose] def xl (wA wB : List ℕ) (l : ℕ) : List ℕ :=
  if l = 0 then wA else if l = 1 then wB else if l = 2 then winv wA else winv wB

@[expose] def expand (wA wB W : List ℕ) : List ℕ := (W.map (xl wA wB)).flatten

theorem gw_expand (wA wB W : List ℕ) :
    gw (expand wA wB W) = evalG (gw wA) (gw wB) W := by
  induction W with
  | nil => simp [expand, gw, evalG]
  | cons l W ih =>
    have e : expand wA wB (l :: W) = xl wA wB l ++ expand wA wB W := by simp [expand]
    rw [e, gw_append, ih]
    have : evalG (gw wA) (gw wB) (l :: W) = (if l = 0 then gw wA else if l = 1 then gw wB else
        if l = 2 then (gw wA)⁻¹ else (gw wB)⁻¹) * evalG (gw wA) (gw wB) W := by simp [evalG]
    rw [this]
    refine congrArg (· * evalG (gw wA) (gw wB) W) ?_
    by_cases h0 : l = 0
    · subst h0; simp [xl]
    by_cases h1 : l = 1
    · subst h1; simp [xl]
    by_cases h2 : l = 2
    · subst h2; simp [xl, gw_winv]
    · have h3 : xl wA wB l = winv wB := by simp [xl, h0, h1, h2]
      rw [h3, gw_winv]; simp [h0, h1, h2]

end CFSG.LeanEval.Ore.ONK
