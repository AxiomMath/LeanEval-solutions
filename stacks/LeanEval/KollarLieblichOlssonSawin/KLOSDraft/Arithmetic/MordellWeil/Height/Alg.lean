module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Ring.Basic

set_option maxSynthPendingDepth 3

/-!
# From a quasi-quadratic Northcott function to the height of `exists_height`

Node `H-alg` of `blueprint/B-MWheight.md`.  Pure group theory: a function `h` on an abelian group
with finite sublevel sets, the parallelogram inequality `h(x+y) + h(x-y) ≤ 2h(x) + 2h(y) + c` and
the duplication inequality `4h(x) ≤ h(2x) + c` can be shifted to a nonnegative function with the
four properties required in `KLOS.MordellWeil.exists_height`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Height

/-- A function with finite sublevel sets on a group is bounded below. -/
theorem exists_forall_le_of_finite_sublevel {G : Type*} [Zero G] (h : G → ℝ)
    (hN : ∀ B : ℝ, {x | h x ≤ B}.Finite) : ∃ m : ℝ, ∀ x, m ≤ h x := by
  classical
  have hfin := hN (h 0)
  have hne : (hfin.toFinset).Nonempty := ⟨0, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image hfin.toFinset h hne
  refine ⟨h x₀, fun x => ?_⟩
  by_cases hx : h x ≤ h 0
  · exact hmin x (by simpa using hx)
  · have : h x₀ ≤ h 0 := by simpa using hx₀
    linarith [not_le.mp hx]

/-- **Shifting a quasi-quadratic Northcott function.** -/
theorem exists_height_of_parallelogram {G : Type*} [AddCommGroup G] (h : G → ℝ)
    (hN : ∀ B : ℝ, {x | h x ≤ B}.Finite) (c : ℝ)
    (hpar : ∀ x y, h (x + y) + h (x - y) ≤ 2 * h x + 2 * h y + c)
    (hdup : ∀ x, 4 * h x ≤ h (2 • x) + c) :
    ∃ h' : G → ℝ, (∀ x, 0 ≤ h' x) ∧ (∀ B : ℝ, {x | h' x ≤ B}.Finite) ∧
      (∀ y, ∃ c : ℝ, ∀ x, h' (x + y) ≤ 2 * h' x + c) ∧
      (∃ c : ℝ, ∀ x, 4 * h' x ≤ h' (2 • x) + c) := by
  obtain ⟨m, hm⟩ := exists_forall_le_of_finite_sublevel h hN
  refine ⟨fun x => h x - m, fun x => by linarith [hm x], fun B => ?_, fun y => ?_, ?_⟩
  · have := hN (B + m)
    refine this.subset fun x hx => ?_
    simp only [Set.mem_setOf_eq] at hx ⊢
    linarith
  · refine ⟨2 * h y + c, fun x => ?_⟩
    have := hpar x y
    have := hm (x - y)
    simp only
    linarith
  · refine ⟨c - 3 * m, fun x => ?_⟩
    have := hdup x
    simp only
    linarith

end KLOS.MordellWeil.Height

end
