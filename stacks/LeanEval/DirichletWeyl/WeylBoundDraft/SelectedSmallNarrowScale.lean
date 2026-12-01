module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedSmallRightNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalSmallUNarrow

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedSmallNarrowScale
open Real PhysicalProfileDyadic AdmissibleShortHGaussianNormalized

/-- Genuine narrow AFE volume and physical small-U control the remaining right-line half-power. -/
lemma scalar {q T H L ρ θ : ℝ} (hq : 1≤q) (hT : 1≤T) (hH : 0<H) (hL : 0<L)
    (hvol : H^2≤(q*T)^(3+2*ρ)) (hphys : T^2≤(q*T)^θ*(H/(q*L))) :
    Real.sqrt (H*L)/q^(3/2:ℝ)≤T*(q*T)^(ρ+θ/2) := by
  have hq0 : 0<q := by linarith
  have hT0 : 0<T := by linarith
  have hQ0 : 0<q*T := mul_pos hq0 hT0
  have hphys' : T^2*(q*L)≤(q*T)^θ*H := by
    apply (le_div_iff₀ (mul_pos hq0 hL)).mp
    simpa only [mul_div_assoc] using hphys
  have hmul := mul_le_mul_of_nonneg_right hphys' hH.le
  have hvol' := mul_le_mul_of_nonneg_left hvol (Real.rpow_nonneg hQ0.le θ)
  have hp : (q*T)^θ*(q*T)^(3+2*ρ)=q^3*T^3*(q*T)^(2*ρ+θ) := by
    rw [←Real.rpow_add hQ0,←mul_pow,←Real.rpow_ofNat,←Real.rpow_add hQ0]
    congr 1
    ring
  have hmain : H*L≤q^2*T*(q*T)^(2*ρ+θ) := by
    apply (mul_le_mul_iff_right₀ (mul_pos hq0 (sq_pos_of_pos hT0))).mp
    calc
      _ ≤ (q*T)^θ*H^2 := by nlinarith [hmul]
      _ ≤ (q*T)^θ*(q*T)^(3+2*ρ) := hvol'
      _ = _ := by rw [hp];ring
  have hbig : q^2*T≤q^3*T^2 := by
    have hh : 1≤q*T := one_le_mul_of_one_le_of_one_le hq hT
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0≤q^2*T by positivity)]
  have hqp : (q^(3/2:ℝ))^2=q^3 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hq0.le]
    norm_num
  have hQp : ((q*T)^(ρ+θ/2))^2=(q*T)^(2*ρ+θ) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul hQ0.le]
    congr 1
    norm_num
    ring
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hq0 (3/2:ℝ))).mpr
  apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ q^2*T*(q*T)^(2*ρ+θ) := hmain
    _ ≤ q^3*T^2*(q*T)^(2*ρ+θ) := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = _ := by rw [mul_pow,mul_pow,hqp,hQp];ring

/-- The half-power estimate applies to the actual selected narrow dyadic profile. -/
lemma actual {q : ℕ} [NeZero q] {T ρ θ : ℝ} (hT : 1≤T)
    (v : DyadicTailSummation.Index) (k : Index 4)
    (hv : v∈AdmissibleShortZeroNarrow.indices ((q:ℝ)*T) ρ)
    (hU : T^2/center q v.2 (scales k)≤((q:ℝ)*T)^θ) :
    Real.sqrt (TriplePhaseStationaryDyadic.heightScale v.2*scales k 3)/(q:ℝ)^(3/2:ℝ)≤
      T*((q:ℝ)*T)^(ρ+θ/2) := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by linarith
  have hT0 : 0<T := by linarith
  have hvb := PrincipalSmallUNarrow.volume_bound (mul_pos hq0 hT0) hv
  have hX := center_pos q v.2 (scales k) (scales_pos k)
  apply scalar hq hT (TriplePhaseStationaryDyadic.heightScale_pos v.2) (scales_pos k 3)
  · simpa only [TriplePhaseStationaryDyadic.heightScale_sq,NormalizedMinusEstimate.volumeScale,Fin.prod_univ_three] using hvb
  · have hh := (div_le_iff₀ hX).mp hU
    simpa only [center,AdmissibleShortHGaussianGeometry.height,base] using hh

end DirichletWeylBound.SelectedSmallNarrowScale
