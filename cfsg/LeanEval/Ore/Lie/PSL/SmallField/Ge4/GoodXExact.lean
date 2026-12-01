module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.FieldDivision

/-!
Vectors with exact annihilator `f` under an endomorphism `T`, and the coprime product lemma.
-/

public section

namespace CFSG.LeanEval.Ore

open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `x` has annihilator exactly `(f)` for the `K[X]`-action through `T`. -/
@[expose] def IsExact (T : Module.End K V) (f : K[X]) (x : V) : Prop :=
  aeval T f x = 0 ∧ ∀ g : K[X], aeval T g x = 0 → f ∣ g

theorem aeval_mul_apply (T : Module.End K V) (f g : K[X]) (x : V) :
    aeval T (f * g) x = aeval T f (aeval T g x) := by
  rw [map_mul, Module.End.mul_apply]

theorem aeval_mul_eq_zero_right (T : Module.End K V) {b : K[X]} {x : V} (a : K[X])
    (h : aeval T b x = 0) : aeval T (a * b) x = 0 := by
  rw [aeval_mul_apply, h, map_zero]

theorem aeval_mul_eq_zero_left (T : Module.End K V) {a : K[X]} {x : V} (b : K[X])
    (h : aeval T a x = 0) : aeval T (a * b) x = 0 := by
  rw [mul_comm]; exact aeval_mul_eq_zero_right T b h

theorem isExact_mul (T : Module.End K V) {f g : K[X]} (hfg : IsCoprime f g) {y₁ y₂ : V}
    (h₁ : aeval T f y₁ = 0) (h₂ : aeval T g y₂ = 0) :
    IsExact T (f * g) (y₁ + y₂) ↔ IsExact T f y₁ ∧ IsExact T g y₂ := by
  constructor
  · rintro ⟨h0, hd⟩
    have key : ∀ (a b : K[X]) (u v : V), aeval T a u = 0 → aeval T b v = 0 →
        IsCoprime a b → (∀ h : K[X], aeval T h (u + v) = 0 → a * b ∣ h) → IsExact T a u := by
      intro a b u v hu hv hab hh
      refine ⟨hu, fun h hh' => ?_⟩
      by_cases hb : b = 0
      · subst hb
        have : IsUnit a := isCoprime_zero_right.1 hab
        exact this.dvd
      have : a * b ∣ h * b := hh (h * b) (by
        rw [map_add, aeval_mul_eq_zero_left T b hh', aeval_mul_eq_zero_right T h hv, add_zero])
      exact (mul_dvd_mul_iff_right hb).1 this
    refine ⟨key f g y₁ y₂ h₁ h₂ hfg hd, ?_⟩
    refine key g f y₂ y₁ h₂ h₁ hfg.symm (fun h hh' => ?_)
    rw [mul_comm]
    exact hd h (by rwa [add_comm])
  · rintro ⟨⟨_, hd₁⟩, ⟨_, hd₂⟩⟩
    refine ⟨?_, fun h hh => ?_⟩
    · rw [map_add, aeval_mul_eq_zero_left T g h₁, aeval_mul_eq_zero_right T f h₂, add_zero]
    · have a1 : f ∣ h := by
        have e0 : aeval T (h * g) (y₁ + y₂) = 0 := by
          rw [mul_comm, aeval_mul_apply, hh, map_zero]
        have e2 : aeval T (h * g) y₂ = 0 := aeval_mul_eq_zero_right T h h₂
        rw [map_add, e2, add_zero] at e0
        exact hfg.dvd_of_dvd_mul_right (hd₁ _ e0)
      have a2 : g ∣ h := by
        have e0 : aeval T (h * f) (y₁ + y₂) = 0 := by
          rw [mul_comm, aeval_mul_apply, hh, map_zero]
        have e2 : aeval T (h * f) y₁ = 0 := aeval_mul_eq_zero_right T h h₁
        rw [map_add, e2, zero_add] at e0
        exact hfg.symm.dvd_of_dvd_mul_right (hd₂ _ e0)
      exact hfg.mul_dvd a1 a2

end CFSG.LeanEval.Ore
