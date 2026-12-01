module
public import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.EvenPeriodicReflection
open Complex ZMod
open scoped FourierTransform

lemma gammaReal_ne_zero {s : ℂ} (hs : s.im ≠ 0) : Gammaℝ s ≠ 0 := by
  intro hz
  obtain ⟨n,hn⟩ := Gammaℝ_eq_zero_iff.mp hz
  exact hs (by simpa using congrArg Complex.im hn)

lemma completed_eq_product (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A) {s : ℂ}
    (hs : s.im ≠ 0) : ZMod.completedLFunction A s=Gammaℝ s*ZMod.LFunction A s := by
  have hs0 : s ≠ 0 := by intro he; exact hs (by simp [he])
  have h := (eq_div_iff (gammaReal_ne_zero hs)).mp (ZMod.LFunction_eq_completed_div_gammaFactor_even hA s (.inl hs0))
  simpa only [mul_comm] using h.symm

/-- Exact even periodic functional equation in the actual scattering numerator convention. -/
lemma reflected_numerator (q : ℕ+) (A : ZMod q → ℂ) (hA : Function.Even A) {s : ℂ}
    (hs : s.im ≠ 0) :
    Gammaℝ (2*s-1)*ZMod.LFunction A (2*s-1)=
      (q:ℂ)^(1-2*s)*(Gammaℝ (2-2*s)*ZMod.LFunction (ZMod.dft A) (2-2*s)) := by
  have hi : (2*s-1).im ≠ 0 := by simpa using mul_ne_zero (by norm_num : (2:ℝ)≠0) hs
  have hj : (2-2*s).im ≠ 0 := by simpa using neg_ne_zero.mpr (mul_ne_zero (by norm_num : (2:ℝ)≠0) hs)
  have hz0 : 2-2*s ≠ 0 := by intro he; exact hj (by simp [he])
  have hz1 : 2-2*s ≠ 1 := by intro he; exact hj (by simp [he])
  have H := ZMod.completedLFunction_one_sub_even hA (2-2*s) (.inl hz0) (.inl hz1)
  rw [show 1-(2-2*s)=2*s-1 by ring,show (2-2*s)-1=1-2*s by ring,
    completed_eq_product q A hA hi,completed_eq_product q (ZMod.dft A) (ZMod.dft_even_iff.mpr hA) hj] at H
  exact H

end DirichletWeylBound.EvenPeriodicReflection
