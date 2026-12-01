module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PeriodicPoisson
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.Logic.Equiv.Fin.Basic

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.CharacterPoisson

open Complex MeasureTheory FourierTransform PeriodicPoisson
open scoped SchwartzMap

/-- Absolute summability of an actual character-twisted Schwartz sequence. -/
theorem summable_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ => χ (n : ZMod q) * f (n : ℝ)) := by
  apply Summable.of_norm_bounded (summable_int f).norm
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

/-- Exact division-with-remainder decomposition; includes all negative integers. -/
theorem twist_eq_residue_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (f : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, χ (n : ZMod q) * f (n : ℝ)) =
      ∑ a : Fin q, χ (a.val : ZMod q) * ∑' n : ℤ, f ((a.val : ℝ) + (q : ℝ)*n) := by
  classical
  let e : ℤ ≃ Fin q × ℤ := (Int.divModEquiv q).trans (Equiv.prodComm ℤ (Fin q))
  let F : ℤ → ℂ := fun n => χ (n : ZMod q) * f (n : ℝ)
  have hs : Summable (F ∘ e.symm) := e.symm.summable_iff.mpr (summable_twist χ f)
  have hs' : Summable (fun p : Fin q × ℤ => F (e.symm p)) := hs
  rw [← e.symm.tsum_eq F, hs'.tsum_prod, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a _
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [F, e, Equiv.symm_trans_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Int.divModEquiv_symm_apply]
  push_cast
  simp only [ZMod.natCast_self, mul_zero, zero_add]
  congr 2
  ring

/-- The lattice phase is exactly the standard additive character on the residue ring. -/
theorem phase_eq_stdAddChar {q : ℕ} [NeZero q] (m : ℤ) (a : Fin q) :
    Complex.exp (2 * Real.pi * I * m * ((a.val : ℝ)/(q : ℝ))) =
      ZMod.stdAddChar ((m : ZMod q) * (a.val : ZMod q)) := by
  have he : (m : ZMod q) * (a.val : ZMod q) = ((m * (a.val : ℤ) : ℤ) : ZMod q) := by push_cast; rfl
  rw [he, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

/-- The finite Fourier coefficient of a primitive character, with positive Poisson phase. -/
theorem finite_twist_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (m : ℤ) :
    (∑ a : Fin q, χ (a.val : ZMod q) *
      Complex.exp (2 * Real.pi * I * m * ((a.val : ℝ)/(q : ℝ)))) =
        gaussSum χ ZMod.stdAddChar * χ⁻¹ (m : ZMod q) := by
  simp_rw [phase_eq_stdAddChar]
  have h := hχ.fourierTransform_eq_inv_mul_gaussSum (-(m : ZMod q))
  have he (a : Fin q) : ZMod.finEquiv q a = (a.val : ZMod q) := by
    cases q with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      apply ZMod.val_injective
      change a.val = a.val % (n+1)
      exact (Nat.mod_eq_of_lt a.isLt).symm
  calc
    _ = ∑ a : ZMod q, χ a * ZMod.stdAddChar ((m : ZMod q)*a) := by
      apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
      intro a
      change χ (a.val : ZMod q) * ZMod.stdAddChar ((m : ZMod q)*(a.val : ZMod q)) =
        χ (ZMod.finEquiv q a) * ZMod.stdAddChar ((m : ZMod q)*ZMod.finEquiv q a)
      rw [he]
    _ = _ := by
      simpa only [ZMod.dft_apply, mul_neg, neg_neg, smul_eq_mul, mul_comm] using h

/-- Actual primitive character Poisson summation, for every nonzero composite modulus as well. -/
theorem primitive_poisson {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (f : 𝓢(ℝ, ℂ)) :
    (∑' n : ℤ, χ (n : ZMod q) * f (n : ℝ)) =
      (gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
        ∑' m : ℤ, χ⁻¹ (m : ZMod q) * fourier f ((m : ℝ)/(q : ℝ)) := by
  rw [twist_eq_residue_sum]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  rw [finite_poisson f hq]
  simp_rw [finite_twist_fourier χ hχ]
  calc
    _ = (q : ℂ)⁻¹ * ∑' m : ℤ, gaussSum χ ZMod.stdAddChar *
        (χ⁻¹ (m : ZMod q) * fourier f ((m : ℝ)/(q : ℝ))) := by
      congr 1
      apply tsum_congr
      intro m
      ring
    _ = _ := by rw [tsum_mul_left]; ring

end DirichletWeylBound.CharacterPoisson
