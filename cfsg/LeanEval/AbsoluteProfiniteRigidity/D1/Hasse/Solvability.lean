module

public import LeanEval.AbsoluteProfiniteRigidity.D1.CoefficientRings

/-!
# HAS H2: solvability of a x² + b y² = z² over a field

Blueprint node HAS (step H2). Defines `Solv`, `IsNormFrom`; main result `solv_iff`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- `a x² + b y² = z²` has a nontrivial solution over `L`. -/
def Solv {L : Type*} [Field L] (a b : L) : Prop :=
  ∃ x y z : L, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2

/-- `t` is a (nonzero) norm `u² - a w²` from `L(√a)`. -/
def IsNormFrom {L : Type*} [Field L] (a t : L) : Prop := ∃ u w : L, t = u ^ 2 - a * w ^ 2

/-- For nonzero `a, b`, `a x² + b y² = z²` is solvable iff `a` is a square or `b` is a norm from `L(√a)`. -/
theorem solv_iff {L : Type*} [Field L] (a b : L) (ha : a ≠ 0) (hb : b ≠ 0) :
    Solv a b ↔ IsSquare a ∨ IsNormFrom a b := by
  constructor
  · rintro ⟨x, y, z, hne, h⟩
    by_cases hy : y = 0
    · subst hy
      left
      have hx : x ≠ 0 := by
        rcases hne with h1 | h1 | h1
        · exact h1
        · exact absurd rfl h1
        · rintro rfl
          apply h1
          have : z ^ 2 = 0 := by rw [← h]; ring
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
      refine ⟨z / x, ?_⟩
      have h' : a * x ^ 2 = z ^ 2 := by simpa using h
      field_simp
      linear_combination h'
    · right
      refine ⟨z / y, x / y, ?_⟩
      field_simp
      linear_combination h
  · rintro (⟨c, hc⟩ | ⟨u, w, h⟩)
    · exact ⟨1, 0, c, Or.inl one_ne_zero, by rw [hc]; ring⟩
    · exact ⟨w, 1, u, Or.inr (Or.inl one_ne_zero), by rw [h]; ring⟩

/-- Norms from `L(√a)` are closed under multiplication. -/
theorem IsNormFrom.mul {L : Type*} [Field L] {a s t : L} (hs : IsNormFrom a s)
    (ht : IsNormFrom a t) : IsNormFrom a (s * t) := by
  obtain ⟨u, w, rfl⟩ := hs
  obtain ⟨u', w', rfl⟩ := ht
  exact ⟨u * u' + a * w * w', u * w' + u' * w, by ring⟩

/-- Nonzero norms from `L(√a)` are closed under inverses. -/
theorem IsNormFrom.inv {L : Type*} [Field L] {a t : L} (ht : IsNormFrom a t) (h0 : t ≠ 0) :
    IsNormFrom a t⁻¹ := by
  obtain ⟨u, w, h⟩ := ht
  refine ⟨u / t, w / t, ?_⟩
  field_simp
  linear_combination h

/-- H2 transfer: if `b * t` is a norm from `L(√a)` then `(a,b)` is solvable iff `(a,t)` is. -/
theorem solv_congr_norm {L : Type*} [Field L] (a b t : L) (ha : a ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0)
    (hn : IsNormFrom a (b * t)) : Solv a b ↔ Solv a t := by
  rw [solv_iff a b ha hb, solv_iff a t ha ht]
  refine or_congr_right ⟨fun h => ?_, fun h => ?_⟩
  · have := hn.mul (h.inv hb)
    rwa [mul_comm b t, mul_assoc, mul_inv_cancel₀ hb, mul_one] at this
  · have := hn.mul (h.inv ht)
    rwa [mul_assoc, mul_inv_cancel₀ ht, mul_one] at this

/-- Scaling the second coefficient by a nonzero square. -/
theorem solv_mul_sq {L : Type*} [Field L] (a b s : L) (hs : s ≠ 0) :
    Solv a (b * s ^ 2) ↔ Solv a b := by
  constructor
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨x, s * y, z, ?_, by rw [← h]; ring⟩
    rcases hne with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl (mul_ne_zero hs h1))
    · exact Or.inr (Or.inr h1)
  · rintro ⟨x, y, z, hne, h⟩
    refine ⟨x, y / s, z, ?_, ?_⟩
    · rcases hne with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl (div_ne_zero h1 hs))
      · exact Or.inr (Or.inr h1)
    · rw [← h]; field_simp

/-- `Solv a b` is symmetric in `a` and `b`. -/
theorem solv_comm {L : Type*} [Field L] (a b : L) : Solv a b ↔ Solv b a := by
  constructor <;> rintro ⟨x, y, z, hne, h⟩ <;> exact ⟨y, x, z, by tauto, by rw [← h]; ring⟩

end AbsoluteProfiniteRigidity.Submission.D1
