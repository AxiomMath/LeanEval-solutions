module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.LargeField.AutForm.OrthAssembly

/-!
# Determinant of an orthogonal similarity

If `A` is a similarity of a nondegenerate quadratic form with multiplier `μ` on `K^d`, then
`det A ^ 2 = μ ^ d` (`af_det_sq_eq_pow`); the odd-dimensional case is `af_odd_mult_sq`.
Part of the automorphism-form analysis for orthogonal groups (Nikolov–Segal, Annals 2007, §6).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open Matrix LinearMap

variable {K : Type} [Field K] {d : ℕ}

/-- A similitude `A` of a nondegenerate quadratic form satisfies `det A ^ 2 = μ ^ d`. -/
theorem af_det_sq_eq_pow (Q : QuadraticForm K (Fin d → K)) 
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (A : Matrix (Fin d) (Fin d) K) (μ : K) (hA : ∀ w, Q (A *ᵥ w) = μ * Q w) :
    A.det ^ 2 = μ ^ d := by
  set B := QuadraticMap.polarBilin Q with hB
  set b := Pi.basisFun K (Fin d)
  have hdet := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).1 hQ
  set f : (Fin d → K) →ₗ[K] (Fin d → K) := Matrix.toLin' A with hf
  have hpol : ∀ u w, QuadraticMap.polar Q (A *ᵥ u) (A *ᵥ w) = μ * QuadraticMap.polar Q u w := by
    intro u w
    unfold QuadraticMap.polar
    rw [← Matrix.mulVec_add, hA, hA, hA]
    ring
  have hcomp : LinearMap.BilinForm.comp B f f = μ • B := by
    refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.smul_apply, Matrix.toLin'_apply, hf, hB,
      QuadraticMap.polarBilin_apply_apply, smul_eq_mul]
    exact hpol u w
  have h1 := LinearMap.BilinForm.toMatrix_comp b b B f f
  rw [hcomp, map_smul, hf, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at h1
  have h2 := congrArg Matrix.det h1
  rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Fintype.card_fin] at h2
  have h3 : A.det ^ 2 * (LinearMap.BilinForm.toMatrix b B).det =
      μ ^ d * (LinearMap.BilinForm.toMatrix b B).det := by
    rw [sq]; linear_combination -h2
  exact mul_right_cancel₀ hdet h3


/-- In odd dimension the multiplier of a similitude is a square. -/
theorem af_odd_mult_sq {n : ℕ} (Q : QuadraticForm K (Fin (2 * n + 1) → K))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (A : GL (Fin (2 * n + 1)) K) (μ : Kˣ)
    (hA : ∀ w, Q (A.val *ᵥ w) = μ * Q w) : ∃ ν : Kˣ, μ = ν ^ 2 := by
  have h := af_det_sq_eq_pow Q hQ A.val μ hA
  have hu : (Matrix.GeneralLinearGroup.det A) ^ 2 = μ ^ (2 * n + 1) :=
    Units.ext (by simpa [Matrix.GeneralLinearGroup.val_det_apply] using h)
  refine ⟨Matrix.GeneralLinearGroup.det A * (μ ^ n)⁻¹, ?_⟩
  rw [mul_pow, hu, inv_pow, ← pow_mul]
  rw [show 2 * n + 1 = n * 2 + 1 by ring, pow_succ]
  simp [pow_mul]

end NikolovSegal.Quasisimple.LargeField.AutForm
