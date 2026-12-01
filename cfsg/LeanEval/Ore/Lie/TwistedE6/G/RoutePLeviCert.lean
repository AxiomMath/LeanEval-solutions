module

public import Mathlib.Data.List.Range
public import Mathlib.Data.Nat.Basic

/-!
# ²E₆ Levi factor, `SL₃(F₂₅)` part: the parameter certificate (kernel `decide`)

Codes `x < 25` for `F₂₅ = F₅[i]`, `i² = 2`: `x = a + 5 b ↦ a + b i`.  `chk d1 u1 u2 a1` says that
`a1` is admissible for the `L·U` family (`D, Q, u1 - a1 ≠ 0`) and `-(u1 - a1) Q² D²` is a cube
(`x ^ 8 = 1` in `F₂₅^×`).
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6G.LeviMat

@[expose] def cm (x y : ℕ) : ℕ :=
  ((x % 5) * (y % 5) + 2 * (x / 5) * (y / 5)) % 5 + 5 * (((x % 5) * (y / 5) + (x / 5) * (y % 5)) % 5)

@[expose] def cs (x y : ℕ) : ℕ :=
  ((x % 5) + 5 - (y % 5)) % 5 + 5 * (((x / 5) + 5 - (y / 5)) % 5)

@[expose] def c8 (x : ℕ) : ℕ := cm (cm (cm x x) (cm x x)) (cm (cm x x) (cm x x))

@[expose] def chk (d1 u1 u2 a1 : ℕ) : Bool :=
  let D := cs (cm a1 d1) 1
  let Q := cs (cs (cm a1 (cm d1 u2)) a1) u2
  let X := cs u1 a1
  D != 0 && Q != 0 && X != 0 && c8 (cs 0 (cm X (cm (cm Q Q) (cm D D)))) == 1

theorem cert0 : ∀ c < 5, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm (c + 0) (c + 0)) (c + 0)) u1 u2) = true := by decide

theorem cert1 : ∀ c < 5, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm (c + 5) (c + 5)) (c + 5)) u1 u2) = true := by decide

theorem cert2 : ∀ c < 5, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm (c + 10) (c + 10)) (c + 10)) u1 u2) = true := by decide

theorem cert3 : ∀ c < 5, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm (c + 15) (c + 15)) (c + 15)) u1 u2) = true := by decide

theorem cert4 : ∀ c < 5, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm (c + 20) (c + 20)) (c + 20)) u1 u2) = true := by decide

theorem cert : ∀ c < 25, ∀ u1 < 25, ∀ u2 < 25, u1 ≠ 0 → u2 ≠ 0 →
    (List.range 25).any (chk (cs (cm c c) c) u1 u2) = true := by
  intro c hc
  obtain h | h | h | h | h : c < 5 ∨ (5 ≤ c ∧ c < 10) ∨ (10 ≤ c ∧ c < 15) ∨ (15 ≤ c ∧ c < 20) ∨
      (20 ≤ c ∧ c < 25) := by omega
  · exact cert0 c h
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 5 := ⟨c - 5, by omega⟩; exact cert1 e (by omega)
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 10 := ⟨c - 10, by omega⟩; exact cert2 e (by omega)
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 15 := ⟨c - 15, by omega⟩; exact cert3 e (by omega)
  · obtain ⟨e, rfl⟩ : ∃ e, c = e + 20 := ⟨c - 20, by omega⟩; exact cert4 e (by omega)

end CFSG.LeanEval.Ore.TwistedE6G.LeviMat
