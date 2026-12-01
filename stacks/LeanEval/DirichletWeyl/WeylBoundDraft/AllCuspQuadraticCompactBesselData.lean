module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspCompactBesselData
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspQuadraticNoncompactAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspQuadraticCompactBesselData
open Classical Complex Set MeasureTheory Filter Topology AllCuspLogPackets AllCuspCompactBesselData
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

variable (hχ : χ^2=1)

lemma compact_ae (j : SingularCusp χ) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    (((AllCuspQuadraticNoncompactAdjoint.compactData χ hχ n hn φ hφ k) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k φ) else 0 := by
  have H := AllCuspQuadraticParabolicAdjoint.data_ae χ hχ (n:ℤ)
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)) j
  simpa only [AllCuspQuadraticNoncompactAdjoint.compactData,
    AllCuspQuadraticParabolicAdjoint.coefficient,AllCuspColumnBesselPair.parabolic_coefficient χ j (n:=(n:ℤ)) (by exact_mod_cast hn.ne') _
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)),
    PoincareBesselScaling.transform_eq _ n hn, factor,mul_assoc] using H

lemma compact_even_ae (j : SingularCusp χ) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    (((AllCuspQuadraticNoncompactAdjoint.compactEvenData χ hχ n hn φ hφ k) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then evenFactor χ j n hn t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k φ) else 0 := by
  have H := AllCuspQuadraticParabolicAdjoint.data_ae χ hχ (-(n:ℤ))
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)) j
  simp only [AllCuspQuadraticParabolicAdjoint.coefficient,AllCuspColumnBesselPair.parabolic_coefficient χ j (n:=-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) _
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)),
    transform_neg,PoincareBesselScaling.transform_eq _ n hn] at H
  have hs := smul_ae χ (1/2:ℂ) _ j _ (add_ae χ _ _ j _ _ (compact_ae χ hχ j n hn φ hφ k) H)
  filter_upwards [hs] with t ht
  change ((AllCuspQuadraticNoncompactAdjoint.compactEvenData χ hχ n hn φ hφ k) j).val t=_ at ht ⊢
  rw [ht]
  by_cases hp : 0<t <;> simp only [hp,ite_true,ite_false,evenFactor,factor] <;> ring

end DirichletWeylBound.AllCuspQuadraticCompactBesselData
