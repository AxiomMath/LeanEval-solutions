module

public import LeanEval.Ore.Sporadic.HN5b.OStab
public import LeanEval.Ore.Sporadic.HN5b.KSide

/-!
# HN-5b: `x_conj`

`kev xw` is conjugate to `ev rep5bw` by `ev cw`.  Equality of the two group elements `c x c⁻¹` and `r` is
checked on 133 lanes of `Ω₂` whose key vectors are a basis of `F_5^133` (the matrix of `JH` acts on the keys).
-/

public section

set_option maxRecDepth 400000

namespace HN5b

open CFSG.Sporadic.HNSchreier Matrix

@[expose] def invL (l : ℕ) : ℕ :=
  if l = 0 then 1 else if l = 1 then 0 else if l = 2 then 3 else if l = 3 then 2 else l

@[expose] def invWord (w : List ℕ) : List ℕ := w.reverse.map invL

@[expose] def kexp : ℕ → List ℕ
  | 0 => k1w
  | 1 => invWord k1w
  | 2 => k2w
  | 3 => invWord k2w
  | _ => []

@[expose] def expandK (w : List ℕ) : List ℕ := (w.map kexp).flatten

theorem ev_append (u v : List ℕ) : ev (u ++ v) = ev u * ev v := by
  simp [ev, List.map_append, List.prod_append]

theorem letterJ_invL {l : ℕ} (hl : l < 4) : letterJ (invL l) = (letterJ l)⁻¹ := by
  interval_cases l <;> simp [invL, letterJ]

theorem ev_invWord {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : ev (invWord w) = (ev w)⁻¹ := by
  induction w with
  | nil => simp [ev, invWord]
  | cons l w ih =>
    have hl := hw l (by simp)
    have ih' := ih (fun x hx => hw x (by simp [hx]))
    have : invWord (l :: w) = invWord w ++ [invL l] := by simp [invWord]
    rw [this, ev_append, ih', show ev [invL l] = letterJ (invL l) by simp [ev], letterJ_invL hl]
    have : ev (l :: w) = letterJ l * ev w := by simp [ev]
    rw [this, _root_.mul_inv_rev]

theorem invWord_lt {w : List ℕ} (hw : ∀ l ∈ w, l < 4) : ∀ l ∈ invWord w, l < 4 := by
  intro l hl
  simp only [invWord, List.mem_map, List.mem_reverse] at hl
  obtain ⟨a, ha, rfl⟩ := hl
  have := hw a ha
  interval_cases a <;> simp [invL]

theorem kexp_lt {c : ℕ} (hc : c < 4) : ∀ l ∈ kexp c, l < 4 := by
  have h1 : ∀ l ∈ k1w, l < 4 := by decide
  have h2 : ∀ l ∈ k2w, l < 4 := by decide
  interval_cases c
  · exact h1
  · exact invWord_lt h1
  · exact h2
  · exact invWord_lt h2

theorem expandK_lt {w : List ℕ} (hw : ∀ c ∈ w, c < 4) : ∀ l ∈ expandK w, l < 4 := by
  intro l hl
  simp only [expandK, List.mem_flatten, List.mem_map] at hl
  obtain ⟨_, ⟨c, hc, rfl⟩, hl⟩ := hl
  exact kexp_lt (hw c hc) l hl

theorem kLetter_coe {c : ℕ} (hc : c < 4) : ((kLetter c : Kp) : JH) = ev (kexp c) := by
  have e1 : ev k1w = k1 := rfl
  have e2 : ev k2w = k2 := rfl
  have h1 : ∀ l ∈ k1w, l < 4 := by decide
  have h2 : ∀ l ∈ k2w, l < 4 := by decide
  interval_cases c
  · simp [kLetter, kexp, e1]
  · simp [kLetter, kexp, ev_invWord h1, e1]
  · simp [kLetter, kexp, e2]
  · simp [kLetter, kexp, ev_invWord h2, e2]

theorem kev_coe {w : List ℕ} (hw : ∀ c ∈ w, c < 4) : ((kev w : Kp) : JH) = ev (expandK w) := by
  induction w with
  | nil => simp [kev, expandK, ev]
  | cons c w ih =>
    have hc := hw c (by simp)
    have ih' := ih (fun x hx => hw x (by simp [hx]))
    have e : expandK (c :: w) = kexp c ++ expandK w := by simp [expandK]
    have e2 : kev (c :: w) = kLetter c * kev w := by simp [kev]
    rw [e, ev_append, ← ih', ← kLetter_coe hc, e2]
    rfl

end HN5b
