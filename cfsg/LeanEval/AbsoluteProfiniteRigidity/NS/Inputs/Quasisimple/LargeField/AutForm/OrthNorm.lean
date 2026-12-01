module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Values of an anisotropic binary quadratic form over a finite field (node `lf-autform`)
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

/-- An anisotropic binary form `u² + b u v + c v²` over a finite field takes every nonzero value
(it is the norm form of the quadratic extension `K[X]/(X² - bX + c)`). -/
theorem af_binary_norm_surj {K : Type} [Field K] [Finite K] (b c : K)
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (μ : Kˣ) :
    ∃ u v : K, u ^ 2 + b * u * v + c * v ^ 2 = μ := by
  classical
  have hnorm : ∀ z : QuadraticAlgebra K (-c) b,
      QuadraticAlgebra.norm z = z.re ^ 2 + b * z.re * z.im + c * z.im ^ 2 := by
    intro z; rw [QuadraticAlgebra.norm_def]; ring
  have hfield : ∀ z : QuadraticAlgebra K (-c) b, IsUnit z ∨ z = 0 := by
    intro z
    by_cases hz : z = 0
    · exact Or.inr hz
    · left
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
      refine IsUnit.mk0 _ ?_
      intro h0
      rw [hnorm] at h0
      by_cases him : z.im = 0
      · rw [him] at h0
        have hre : z.re = 0 := by
          have : z.re ^ 2 = 0 := by linear_combination h0
          exact pow_eq_zero_iff (two_ne_zero) |>.1 this
        exact hz (QuadraticAlgebra.ext hre him)
      · apply hirr (z.re / z.im)
        have : z.im ^ 2 * ((z.re / z.im) ^ 2 + b * (z.re / z.im) + c) = 0 := by
          field_simp
          linear_combination h0
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) him
        · exact h
  letI : Field (QuadraticAlgebra K (-c) b) := Field.ofIsUnitOrEqZero hfield
  haveI : Finite (QuadraticAlgebra K (-c) b) :=
    Finite.of_equiv (K × K) (QuadraticAlgebra.equivProd (-c) b).symm
  obtain ⟨z, hz⟩ := FiniteField.unitsMap_norm_surjective K (QuadraticAlgebra K (-c) b) μ
  have h1 : Algebra.norm K (z : QuadraticAlgebra K (-c) b) = μ := congrArg Units.val hz
  have h2 : Algebra.norm K (z : QuadraticAlgebra K (-c) b) =
      QuadraticAlgebra.norm (z : QuadraticAlgebra K (-c) b) := by
    change (DistribSMul.toLinearMap K (QuadraticAlgebra K (-c) b) (z : QuadraticAlgebra K (-c) b)).det = _
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  exact ⟨(z : QuadraticAlgebra K (-c) b).re, (z : QuadraticAlgebra K (-c) b).im, by
    rw [← hnorm, ← h2, h1]⟩

end NikolovSegal.Quasisimple.LargeField.AutForm
