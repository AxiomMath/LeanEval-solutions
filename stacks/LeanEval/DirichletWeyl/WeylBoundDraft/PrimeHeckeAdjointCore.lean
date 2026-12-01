module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalL2Unfolding
public import LeanEval.DirichletWeyl.WeylBoundDraft.TransportedSmoothSeed
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeightedTestForm
public import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeAdjointCore
open MeasureTheory UpperHalfPlane WeightedGradientL2 WeightedTestForm
open CompactQuotientL2 CuspidalZeroMode EffectiveNebentypus
open PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction
open scoped ComplexConjugate
variable (p : ℕ) [Fact p.Prime] {q : ℕ} [NeZero q] (hpq : p.Coprime q)

lemma inverse_det_pos (i : Index p) : 0 < ((real p i)⁻¹).val.det := by
  change 0 < (((real p i)⁻¹).det : ℝˣ).val
  rw [map_inv, Units.val_inv_eq_inv_val]
  exact inv_pos.mpr (real_det_pos p i)

/-- The explicit original compact smooth seed for the Hilbert adjoint. -/
def seed (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) : SmoothSeed :=
  (Real.sqrt p : ℂ)⁻¹ • ∑ i : Index p,
    conj (weight p χ i) •
      TransportedSmoothSeed.seed (real p i)⁻¹ (inverse_det_pos p i) φ

omit [NeZero q] in
lemma branch_pair_integrable (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (φ : SmoothSeed) (i : Index p) :
    Integrable (fun z : ℍ => φ.val z * conj (representative χ F (real p i • z))) := by
  have h := (measurePreserving_smul (real p i) (volume : Measure ℍ)).integrable_comp_of_integrable
    (OriginalL2Unfolding.seed_pair_integrable χ F
      (TransportedSmoothSeed.seed (real p i)⁻¹ (inverse_det_pos p i) φ))
  change Integrable (fun z : ℍ =>
    (TransportedSmoothSeed.seed (real p i)⁻¹ (inverse_det_pos p i) φ).val
      (real p i • z : ℍ) * conj (representative χ F (real p i • z))) at h
  simpa only [TransportedSmoothSeed.seed_coe, inv_smul_smul] using h

/-- Adjoint preservation of the genuine compact Poincare core, independently of a
finite-correspondence formula expressing the adjoint as a scalar times Hecke. -/
theorem adjoint_value (χ : DirichletCharacter ℂ q) (φ : SmoothSeed) :
    (PrimeHeckeL2.operator p hpq χ).adjoint
      (value (character χ) (norm_character χ) φ) =
      value (character χ) (norm_character χ) (seed p χ φ) := by
  apply ext_inner_left ℂ
  intro F
  rw [ContinuousLinearMap.adjoint_inner_right, OriginalL2Unfolding.inner_value]
  calc
    _ = ∫ z : ℍ, φ.val z * conj (PrimeHeckeSection.transformed p χ F z) := by
      apply integral_congr_ae
      filter_upwards [OriginalPrimeHecke.representative_operator p hpq χ F] with z hz
      rw [hz]
    _ = (Real.sqrt p : ℂ)⁻¹ * ∑ i : Index p, conj (weight p χ i) *
        ∫ z : ℍ, φ.val z * conj (representative χ F (real p i • z)) := by
      simp only [PrimeHeckeSection.transformed, PrimeHeckeAction.apply,
        PrimeHeckeAction.sum, map_mul, map_inv₀, map_sum, Complex.conj_ofReal]
      simp_rw [mul_left_comm (φ.val _) (Real.sqrt p : ℂ)⁻¹, Finset.mul_sum,
        mul_left_comm (φ.val _) (conj (weight p χ _))]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · intro i hi
        exact ((branch_pair_integrable p χ F φ i).const_mul _).const_mul _
    _ = inner ℂ F (value (character χ) (norm_character χ) (seed p χ φ)) := by
      change _ = inner ℂ F (valueLinear (character χ) (norm_character χ) (seed p χ φ))
      simp only [seed, map_smul, map_sum, inner_smul_right, inner_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      change _ = inner ℂ F (value (character χ) (norm_character χ)
        (TransportedSmoothSeed.seed (real p i)⁻¹ (inverse_det_pos p i) φ))
      rw [OriginalL2Unfolding.inner_value]
      simpa only [inv_inv, starRingEnd_apply] using
        (TransportedSmoothSeed.pair_integral (real p i)⁻¹
          (inverse_det_pos p i) φ (representative χ F)).symm

end DirichletWeylBound.PrimeHeckeAdjointCore
