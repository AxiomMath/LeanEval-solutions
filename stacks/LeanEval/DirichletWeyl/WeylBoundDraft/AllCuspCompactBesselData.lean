module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspColumnBesselPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspNoncompactAdjoint

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompactBesselData
open Classical Complex Set MeasureTheory Filter Topology AllCuspLogPackets
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The original physical column normalization, with no simplification of its arithmetic amplitude. -/
def factor (j : SingularCusp χ) (n : ℤ) (hn : n≠0) (t : ℝ) : ℂ :=
  (Real.sqrt (2*Real.pi):ℂ)⁻¹ *
    conj (AllCuspColumnBesselCoefficient.amplitude χ j
      (EisensteinCriticalDomain.criticalPoint t) n hn)

/-- Both signs use the very same positively scaled seed under geometric reflection. -/
def evenFactor (j : SingularCusp χ) (n : ℕ) (hn : 0<n) (t : ℝ) : ℂ :=
  (1/2:ℂ)*(factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t+
    factor χ j (-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) t)

lemma transform_neg (ν : ℂ) (n : ℤ) (φ : ℝ→ℂ) :
    OriginalPoincareBessel.transform ν (-n) φ=OriginalPoincareBessel.transform ν n φ := by
  simp only [OriginalPoincareBessel.transform,OriginalPoincareBessel.profile,Int.cast_neg,abs_neg]

lemma coordinate_tendsto (F : ℕ→AllCuspPositiveL2Data.H χ) (G : AllCuspPositiveL2Data.H χ)
    (h : Tendsto F atTop (𝓝 G)) (j : SingularCusp χ) :
    Tendsto (fun k=>(F k j).val) atTop (𝓝 (G j).val) := by
  have hc : Continuous (fun X : AllCuspPositiveL2Data.H χ=>(X j).val) :=
    continuous_subtype_val.comp (PiLp.continuous_apply 2 _ j)
  exact hc.continuousAt.tendsto.comp h

lemma smul_ae (c : ℂ) (F : AllCuspPositiveL2Data.H χ) (j : SingularCusp χ)
    (f : ℝ→ℂ) (hf : ((F j).val : ℝ→ℂ)=ᵐ[volume] f) :
    (((c • F) j).val : ℝ→ℂ)=ᵐ[volume] fun t=>c*f t := by
  change (c • (F j).val : PositiveHalfLineL2.H)=ᵐ[volume] _
  filter_upwards [Lp.coeFn_smul c (F j).val,hf] with t hs ht
  simp only [hs,Pi.smul_apply,ht,smul_eq_mul]

lemma add_ae (F G : AllCuspPositiveL2Data.H χ) (j : SingularCusp χ)
    (f g : ℝ→ℂ) (hf : ((F j).val : ℝ→ℂ)=ᵐ[volume] f)
    (hg : ((G j).val : ℝ→ℂ)=ᵐ[volume] g) :
    (((F+G) j).val : ℝ→ℂ)=ᵐ[volume] fun t=>f t+g t := by
  change ((F j).val+(G j).val : PositiveHalfLineL2.H)=ᵐ[volume] _
  filter_upwards [Lp.coeFn_add (F j).val (G j).val,hf,hg] with t hs ht hu
  simp only [hs,Pi.add_apply,ht,hu]

variable (hχ : χ^2≠1)

lemma compact_ae (j : SingularCusp χ) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    (((AllCuspNoncompactAdjoint.compactData χ hχ n hn φ hφ k) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then factor χ j (n:ℤ) (by exact_mod_cast hn.ne') t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k φ) else 0 := by
  have H := AllCuspParabolicAdjoint.data_ae χ hχ (n:ℤ)
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)) j
  simpa only [AllCuspNoncompactAdjoint.compactData,
    AllCuspColumnBesselPair.parabolic_coefficient χ j (n:=(n:ℤ)) (by exact_mod_cast hn.ne') _
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)),
    PoincareBesselScaling.transform_eq _ n hn, factor,mul_assoc] using H

lemma compact_even_ae (j : SingularCusp χ) (n : ℕ) (hn : 0<n)
    (φ : ℝ→ℂ) (hφ : ContinuousOn φ (Ioi 0)) (k : ℕ) :
    (((AllCuspNoncompactAdjoint.compactEvenData χ hχ n hn φ hφ k) j).val : ℝ→ℂ)=ᵐ[volume]
      fun t=>if 0<t then evenFactor χ j n hn t*
        OriginalPoincareBessel.transform (I*(t:ℂ)) 1 (PositiveSeedApproximation.approximation k φ) else 0 := by
  have H := AllCuspParabolicAdjoint.data_ae χ hχ (-(n:ℤ))
    (PoincareBesselScaling.seed n (PositiveSeedApproximation.approximation k φ))
    (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
    (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
    (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)) j
  simp only [AllCuspColumnBesselPair.parabolic_coefficient χ j (n:=-(n:ℤ)) (neg_ne_zero.mpr (by exact_mod_cast hn.ne')) _
      (PoincareBesselScaling.continuous n _ (PositiveSeedApproximation.continuous k hφ))
      (div_pos (one_div_pos.mpr (PositiveHeightCutoff.radius_pos k)) (by exact_mod_cast hn))
      (PoincareBesselScaling.support n hn _ (PositiveSeedApproximation.support k φ)),
    transform_neg,PoincareBesselScaling.transform_eq _ n hn] at H
  have hs := smul_ae χ (1/2:ℂ) _ j _ (add_ae χ _ _ j _ _ (compact_ae χ hχ j n hn φ hφ k) H)
  filter_upwards [hs] with t ht
  change ((AllCuspNoncompactAdjoint.compactEvenData χ hχ n hn φ hφ k) j).val t=_ at ht ⊢
  rw [ht]
  by_cases hp : 0<t <;> simp only [hp,ite_true,ite_false,evenFactor,factor] <;> ring

end DirichletWeylBound.AllCuspCompactBesselData
