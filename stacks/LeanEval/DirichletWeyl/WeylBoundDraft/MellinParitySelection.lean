module

public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

@[expose] public section
namespace DirichletWeylBound.MellinParitySelection

/-- The derivative profile is selected precisely when the actual twist parity is negative. -/
noncomputable def odd (ε c : ℂ) : Bool := decide (ε*c≠1)

lemma sign (ε c : ℂ) (hε : ε^2=1) (hc : c^2=1) :
    (if odd ε c then -ε else ε)=c := by
  have hε' : ε=1 ∨ ε=-1 := (sq_eq_one_iff).mp hε
  have hc' : c=1 ∨ c=-1 := (sq_eq_one_iff).mp hc
  rcases hε' with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num [odd]

lemma parity (ε c : ℂ) (hε : ε^2=1) (hc : c^2=1) :
    (if odd ε c then (-1:ℂ) else 1)=ε*c := by
  have hε' : ε=1 ∨ ε=-1 := (sq_eq_one_iff).mp hε
  have hc' : c=1 ∨ c=-1 := (sq_eq_one_iff).mp hc
  rcases hε' with rfl | rfl <;> rcases hc' with rfl | rfl <;> norm_num [odd]

/-- A negative genuine functional equation forces the completed central value to vanish. -/
lemma central_zero {Λ : ℂ → ℂ} (hΛ : ∀ s, Λ (1-s)=-Λ s) : Λ (1/2)=0 := by
  have h := hΛ (1/2)
  rw [show (1:ℂ)-1/2=1/2 by norm_num] at h
  linear_combination (1/2:ℂ)*h

end DirichletWeylBound.MellinParitySelection
