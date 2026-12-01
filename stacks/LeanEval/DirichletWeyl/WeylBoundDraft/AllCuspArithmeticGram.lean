module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnArithmeticDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspArithmeticGram
open Classical Complex AllCuspLogPackets AllCuspCellCode
open AllCuspColumnArithmeticNormalization AllCuspColumnBesselCoefficient
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Original physical all-cusp Gram, with first-slot conjugation. -/
def value (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) : ℂ :=
  ∑ j : SingularCusp χ, conj (amplitude χ j s n hn)*amplitude χ j s m hm

/-- Critical-line mode phase; the absolute value retains reflected modes. -/
def mode (t : ℝ) (n : ℤ) : ℂ := (↑|n|:ℂ)^(I*t)

/-- The actual arithmetic cusp Gram has a width weight and physical negative frequencies. -/
def arithmetic (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) : ℂ :=
  ∑ j : SingularCusp χ, (width χ j:ℂ)*
    arithmeticSum χ j (conj s) (-n) (neg_ne_zero.mpr hn)*
    conj (arithmeticSum χ j (conj s) (-m) (neg_ne_zero.mpr hm))

lemma prefactor_mode (j : SingularCusp χ) (t : ℝ) (n : ℤ) :
    prefactor χ j ((1/2:ℂ)+I*t) n=
      prefactor χ j ((1/2:ℂ)+I*t) 1*mode t n := by
  simp only [prefactor,mode,abs_one,Int.cast_one,one_cpow]
  rw [show (1/2:ℂ)+I*t-1/2=I*t by ring]
  ring

lemma prefactor_cross (j : SingularCusp χ) (t : ℝ) (n m : ℤ) :
    conj (prefactor χ j ((1/2:ℂ)+I*t) n)*prefactor χ j ((1/2:ℂ)+I*t) m=
      (((width χ j:ℝ)/(q:ℝ)^2*Real.cosh (Real.pi*t):ℝ):ℂ)*
        conj (mode t n)*mode t m := by
  rw [prefactor_mode χ j t n,prefactor_mode χ j t m,map_mul]
  calc
    _=(conj (prefactor χ j ((1/2:ℂ)+I*t) 1)*prefactor χ j ((1/2:ℂ)+I*t) 1)*
        conj (mode t n)*mode t m := by ring
    _=_ := by
      rw [Complex.conj_mul',←Complex.ofReal_pow,
        AllCuspColumnArithmeticDensity.norm_sq_prefactor χ j t (by decide : (1:ℤ)≠0)]

/-- All complex parameters: no Gamma or L-function nonvanishing is assumed. -/
lemma expand (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    value χ s n m hn hm=∑ j : SingularCusp χ,
      conj (prefactor χ j s n)*prefactor χ j s m*
      arithmeticSum χ j (conj s) (-n) (neg_ne_zero.mpr hn)*
      conj (arithmeticSum χ j (conj s) (-m) (neg_ne_zero.mpr hm)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [conjugate_amplitude,amplitude_eq]
  ring

/-- Exact q, width, archimedean and mode-phase normalization of the original Gram. -/
lemma critical (t : ℝ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    value χ ((1/2:ℂ)+I*t) n m hn hm=
      ((Real.cosh (Real.pi*t):ℂ)/(q:ℂ)^2)*conj (mode t n)*mode t m*
        arithmetic χ ((1/2:ℂ)+I*t) n m hn hm := by
  rw [expand,arithmetic,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [prefactor_cross]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

lemma conjugate (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    conj (value χ s n m hn hm)=value χ s m n hm hn := by
  simp only [value,map_sum,map_mul,conj_conj]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- AFE coefficients conjugate the physical amplitude, reversing the Gram indices. -/
lemma reversed (s : ℂ) (n m : ℤ) (hn : n≠0) (hm : m≠0) :
    (∑ j : SingularCusp χ, amplitude χ j s n hn*conj (amplitude χ j s m hm))=
      value χ s m n hm hn := by
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

end DirichletWeylBound.AllCuspArithmeticGram
