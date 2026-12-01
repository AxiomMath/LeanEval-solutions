module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXCount

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedAmplitudeBound
open Complex Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

lemma scale_lower (k : Index 4) (i : Fin 4) : (1/2:ℝ)≤scales k i := by
  have h : (1:ℝ)≤(2:ℝ)^(k i) := one_le_pow₀ (by norm_num)
  dsimp [scales]
  linarith

/-- The original reciprocal modulus normalization is uniformly bounded on every
physical packet, including the smallest dyadic coordinate. -/
lemma normalization_le {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(k : Index 4) :
    ‖AdmissibleShortHProfile.normalization χ false (base (scales k))‖≤4 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hL := scale_lower k 3
  have hq0 : (0:ℝ)<q := by linarith
  have hL0 := scales_pos k 3
  have hqL : 1/2≤(q:ℝ)*scales k 3 := hL.trans (le_mul_of_one_le_left hL0.le hq)
  have hsq : 1/4≤((q:ℝ)*scales k 3)^2 := by nlinarith
  have hden : 1/4≤(q:ℝ)*((q:ℝ)*scales k 3)^2 :=
    hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hq)
  have hden0 : 0<(q:ℝ)*((q:ℝ)*scales k 3)^2 := by positivity
  simp only [AdmissibleShortHProfile.normalization,AdmissibleShortHArithmetic.multiplier,
    Bool.false_eq_true,ite_false,base,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq0.le,abs_of_nonneg hL0.le]
  apply (div_le_iff₀ hden0).mpr
  have hn := χ.norm_le_one (-1)
  nlinarith

/-- True amplitude bound, retaining the original arithmetic coefficient so its
harmonic outer sum can be used without counting the arbitrary packet truncation. -/
theorem amplitude_le {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hT : 1≤T)(hΔ : 1≤Δ)(hDT : Δ^2≤T)(hQ : 2≤(q:ℝ)*T)
    {v : DyadicTailSummation.Index}(hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))
    (k : Index 4) :
    ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v (scales k)‖≤
      (4/Real.pi)*‖AdmissibleShortHFullFamily.coefficient q v‖*((q:ℝ)*T)^7 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT0 : 0≤T := by linarith
  have hΔ0 : 0≤Δ := by linarith
  have hΔT : Δ≤T := by nlinarith
  have hTQ : T≤(q:ℝ)*T := le_mul_of_one_le_left hT0 hq
  have hΔQ : Δ≤(q:ℝ)*T := hΔT.trans hTQ
  have hprod : Δ*T≤((q:ℝ)*T)^2 := by nlinarith
  have hdiv : Δ*T/Real.pi≤((q:ℝ)*T)^2/Real.pi := div_le_div_of_nonneg_right hprod Real.pi_pos.le
  have hvolume := AdmissibleShortSmallXCount.volume_bound hQ hv
  have hn := normalization_le χ k
  have hscalar : 0≤Δ*T/Real.pi := by positivity
  simp only [AdmissibleShortRetainedHProfile.amplitude,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hscalar]
  calc
    _ ≤ ‖AdmissibleShortHFullFamily.coefficient q v‖*4*((q:ℝ)*T)^5*(((q:ℝ)*T)^2/Real.pi) := by
      gcongr
    _ = _ := by ring

end DirichletWeylBound.AdmissibleShortRetainedAmplitudeBound
