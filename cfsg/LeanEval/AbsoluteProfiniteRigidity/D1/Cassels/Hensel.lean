module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Cassels helper: a Hensel step with a parametrised polynomial

If `f` has coefficients in a ring `A` mapping to `ℤ_[p]` by `ε`, and the reduction of `f` at a
specialisation `e : A → ℤ` has a root mod `p` with coprimality witnessed by a Bezout identity whose
constant `N` is a unit mod `p`, then `f^ε` has a root in `ℤ_[p]`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Polynomial

/-- For `x ∈ ℤ_[p]`, the reduction `x mod p` vanishes iff `‖x‖ < 1`. -/
theorem padicInt_toZMod_eq_zero_iff (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    PadicInt.isUnit_iff]
  exact ⟨fun h => lt_of_le_of_ne x.norm_le_one h, fun h => h.ne⟩

/-- Hensel step: if the integer specialisation of `f` has a root mod `p` and the Bezout constant `N` is a `p`-adic unit, then `f` has a root in `ℤ_[p]` under `ε`. -/
theorem exists_root_of_hensel (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A]
    (ε : A →+* ℤ_[p]) (e : A →+* ℤ) (hc : ∀ a, PadicInt.toZMod (ε a) = ((e a : ℤ) : ZMod p))
    (f U V : A[X]) (N : A) (hb : U * f + V * derivative f = C N) (hN : ¬ (p : ℤ) ∣ e N)
    (n : ℤ) (hn : (p : ℤ) ∣ (f.map e).eval n) :
    ∃ ρ : ℤ_[p], (f.map ε).eval ρ = 0 := by
  have hcomp : ∀ q : A[X], PadicInt.toZMod ((q.map ε).eval (n : ℤ_[p])) =
      (((q.map e).eval n : ℤ) : ZMod p) := by
    intro q
    have h1 : (PadicInt.toZMod : ℤ_[p] →+* ZMod p).comp ε = (Int.castRingHom (ZMod p)).comp e :=
      RingHom.ext hc
    rw [eval_map, eval_map, Polynomial.hom_eval₂, h1, map_intCast PadicInt.toZMod n]
    have := Polynomial.hom_eval₂ q e (Int.castRingHom (ZMod p)) n
    simpa using this.symm
  have hsmall : ‖(f.map ε).eval (n : ℤ_[p])‖ < 1 := by
    rw [← padicInt_toZMod_eq_zero_iff, hcomp, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hn
  have hunit : ‖(derivative (f.map ε)).eval (n : ℤ_[p])‖ = 1 := by
    rw [← PadicInt.isUnit_iff]
    by_contra hnu
    have h0 : PadicInt.toZMod ((derivative (f.map ε)).eval (n : ℤ_[p])) = 0 := by
      rw [padicInt_toZMod_eq_zero_iff]
      exact lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hnu (PadicInt.isUnit_iff.2 h))
    have hb' := congrArg (fun q : A[X] => PadicInt.toZMod ((q.map ε).eval (n : ℤ_[p]))) hb
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, map_add, map_mul,
      Polynomial.map_C, eval_C, ← Polynomial.derivative_map, h0, mul_zero, add_zero,
      (padicInt_toZMod_eq_zero_iff p _).2 hsmall] at hb'
    rw [hc, eq_comm, ZMod.intCast_zmod_eq_zero_iff_dvd] at hb'
    exact hN (by exact_mod_cast hb')
  letI : Algebra A ℤ_[p] := ε.toAlgebra
  have h1 : ∀ (q : A[X]) (x : ℤ_[p]), Polynomial.aeval x q = (q.map ε).eval x := fun q x => by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; rfl
  have key := hensels_lemma (p := p) (F := f) (a := (n : ℤ_[p])) (by
    rw [h1, h1, ← Polynomial.derivative_map, hunit]
    simpa using hsmall)
  obtain ⟨z, hz, -⟩ := key
  exact ⟨z, by rwa [h1] at hz⟩

end AbsoluteProfiniteRigidity.Submission.D1
