module

public import LeanEval.Ore.Lie.POmegaMinus.Frame.NotNegCW

/-!
# Coordinate calculus for `x = x_e E₀ + x_f F₀ + strip x`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem strip_add (x y : Idx (m + 1) → K) : strip (x + y) = strip x + strip y := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [strip]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [strip]
  · simp [strip, Function.update_apply, h1, h2]

theorem strip_smul (r : K) (x : Idx (m + 1) → K) : strip (r • x) = r • strip x := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [strip]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [strip]
  · simp [strip, Function.update_apply, h1, h2]

theorem strip_neg (x : Idx (m + 1) → K) : strip (-x) = - strip x := by
  have := strip_smul (-1 : K) x
  simpa using this

theorem strip_sub (x y : Idx (m + 1) → K) : strip (x - y) = strip x - strip y := by
  rw [sub_eq_add_neg, strip_add, strip_neg, ← sub_eq_add_neg]

theorem strip_of_isW {u : Idx (m + 1) → K} (hu : IsW u) : strip u = u := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [strip, hu.1]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [strip, hu.2]
  · simp [strip, Function.update_apply, h1, h2]

theorem strip_E0 : strip (E0 m : Idx (m + 1) → K) = 0 := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [strip]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [strip]
  · simp [strip, Function.update_apply, h1, h2, E0, Pi.single_apply]

theorem strip_F0 : strip (F0 m : Idx (m + 1) → K) = 0 := by
  funext i
  by_cases h1 : i = .inl 0
  · subst h1; simp [strip]
  by_cases h2 : i = .inr (.inl 0)
  · subst h2; simp [strip]
  · simp [strip, Function.update_apply, h1, h2, F0, Pi.single_apply]

theorem Bf_decomp (b c : K) (x y : Idx (m + 1) → K) :
    Bf b c x y = x (.inl 0) * y (.inr (.inl 0)) + x (.inr (.inl 0)) * y (.inl 0) +
      Bf b c (strip x) (strip y) := by
  have h := Q_add (b := b) (c := c) x y
  rw [Q_strip b c (x + y), Q_strip b c x, Q_strip b c y, strip_add, Q_add] at h
  simp only [Pi.add_apply] at h
  linear_combination (-1 : K) * h

theorem Bf_W_left (b c : K) {u : Idx (m + 1) → K} (hu : IsW u) (y : Idx (m + 1) → K) :
    Bf b c u y = Bf b c u (strip y) := by
  rw [Bf_decomp, hu.1, hu.2, strip_of_isW hu]; ring

theorem Bf_neg_left' (b c : K) (v w : Idx (m + 1) → K) : Bf b c (-v) w = - Bf b c v w := by
  have := Bf_smul_left (b := b) (c := c) (-1 : K) v w
  simpa using this

theorem eichFun_E0_apply (b c : K) (w x : Idx (m + 1) → K) :
    eichFun b c (E0 m) w x =
      x + x (.inr (.inl 0)) • w - Bf b c x w • E0 m - (Q (m + 1) K b c w * x (.inr (.inl 0))) • E0 m := by
  unfold eichFun
  rw [Bf_E0_right]

theorem eichFun_F0_apply (b c : K) (w x : Idx (m + 1) → K) :
    eichFun b c (F0 m) w x =
      x + x (.inl 0) • w - Bf b c x w • F0 m - (Q (m + 1) K b c w * x (.inl 0)) • F0 m := by
  unfold eichFun
  rw [Bf_F0_right]

theorem comb_e (s t : K) {u : Idx (m + 1) → K} (hu : IsW u) :
    (s • E0 m + t • F0 m + u : Idx (m + 1) → K) (.inl 0) = s := by
  simp [E0, F0, Pi.single_apply, hu.1]

theorem comb_f (s t : K) {u : Idx (m + 1) → K} (hu : IsW u) :
    (s • E0 m + t • F0 m + u : Idx (m + 1) → K) (.inr (.inl 0)) = t := by
  simp [E0, F0, Pi.single_apply, hu.2]

theorem comb_strip (s t : K) {u : Idx (m + 1) → K} (hu : IsW u) :
    strip (s • E0 m + t • F0 m + u : Idx (m + 1) → K) = u := by
  rw [strip_add, strip_add, strip_smul, strip_smul, strip_E0, strip_F0, strip_of_isW hu]; simp

theorem E0_e : (E0 m : Idx (m + 1) → K) (.inl 0) = 1 := by simp [E0]
theorem E0_f : (E0 m : Idx (m + 1) → K) (.inr (.inl 0)) = 0 := by simp [E0]
theorem F0_e : (F0 m : Idx (m + 1) → K) (.inl 0) = 0 := by simp [F0]
theorem F0_f : (F0 m : Idx (m + 1) → K) (.inr (.inl 0)) = 1 := by simp [F0]

end CFSG.LeanEval.Ore.OmegaMinus
