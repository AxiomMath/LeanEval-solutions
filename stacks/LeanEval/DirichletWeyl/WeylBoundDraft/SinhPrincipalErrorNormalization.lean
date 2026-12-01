module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalHalfScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHScaleBounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SinhPrincipalErrorNormalization
open Real PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized

lemma scale_bound {q : ℕ}[NeZero q]{T σ r c : ℝ}{v : DyadicTailSummation.Index}
    {e : Signs}{k : Index 4}(hT : 64*Real.pi≤T)(hσ : σ^2=1)(hr : 0<r)(hr1 : r≤1/2)
    (hv : v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T))(ha : SinhHSupportGeometry.active σ v.2 e (scales k) r)
    (hX : T/(64*Real.pi)≤center q v.2 (scales k))(hc : 0≤c)(hc2 : c≤1/2) :
    CompactMellinScaleEnvelope.scale (scales k) (1-c) (1+c)≤
      (2*SinhHScaleBounds.constant)^4*((q:ℝ)*T)^20*Real.sqrt (∏i,scales k i) := by
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hQ : 1≤(q:ℝ)*T := by nlinarith [Real.pi_gt_three]
  have hD : 1≤SinhHScaleBounds.constant*((q:ℝ)*T)^5 :=
    one_le_mul_of_one_le_of_one_le SinhHScaleBounds.constant_one (one_le_pow₀ hQ)
  exact (SinhPrincipalHalfScale.product (scales k) (scales_pos k) hD
    (fun i=>SinhHScaleBounds.scales_le hT hσ hr hr1 hv ha hX i) hc hc2).trans_eq (by ring)

/-- The exact physical half normalization controls the full closed-rectangle
principal envelope without inverse small-frequency factors. -/
theorem exists_bound : ∃C : ℝ,0<C ∧ ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)
    (T Δ σ r U c ε : ℝ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(M A : ℕ),
    64*Real.pi≤T → 0≤Δ → σ^2=1 → 0<r → r≤1/2 → 1≤U → 0≤c → c≤1/2 → 0≤ε → ε≤1 →
    v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T) → SinhHSupportGeometry.active σ v.2 e (scales k) r →
    T/(64*Real.pi)≤center q v.2 (scales k) →
    ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*(q:ℝ)^(c+ε)*
      CompactMellinScaleEnvelope.scale (scales k) (1-c) (1+c)*r*
      (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/(1+Δ*r/2)^M/Real.sqrt U/(T*r)^A≤
    C*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/(1+Δ*r/2)^M*((q:ℝ)*T)^20/(T*r)^A := by
  refine ⟨(2*SinhHScaleBounds.constant)^4*Real.sqrt (SinhHScaleBounds.constant^3)/Real.pi,
    by positivity [SinhHScaleBounds.constant_pos],?_⟩
  intro q _ χ T Δ σ r U c ε v e k M A hT hΔ hσ hr hr1 hU hc hc2 hε hε1 hv ha hX
  have hT0 : 0<T := lt_of_lt_of_le (by positivity) hT
  have hq1 : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hqp : (q:ℝ)^(c+ε)≤(q:ℝ)^(3/2:ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith only [hc2,hε1])
  have hsqrt : 1≤Real.sqrt U := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hU
  have hs := scale_bound hT hσ hr hr1 hv ha hX hc hc2
  have hmass := SinhHHalfNormalization.half_mass χ hT0.le hΔ hσ hr v e k (SinhHSupportGeometry.stationary_pos hr ha)
  have hprod := (CompactMellinScaleEnvelope.scale_pos (scales k) (scales_pos k) (1-c) (1+c)).le
  calc
    _ ≤ ‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*(q:ℝ)^(3/2:ℝ)*
      ((2*SinhHScaleBounds.constant)^4*((q:ℝ)*T)^20*Real.sqrt (∏i,scales k i))*r*
      (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/(1+Δ*r/2)^M/1/(T*r)^A := by
        gcongr
    _ = (‖AdmissibleShortSinhHProfile.amplitude χ T Δ v (scales k)‖*r*
      (Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)*Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ))*
      ((2*SinhHScaleBounds.constant)^4*((q:ℝ)*T)^20)/(1+Δ*r/2)^M/(T*r)^A := by ring
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/Real.pi*Real.sqrt (SinhHHalfNormalization.shellProduct σ v e k r))*
      ((2*SinhHScaleBounds.constant)^4*((q:ℝ)*T)^20)/(1+Δ*r/2)^M/(T*r)^A := by rw [hmass]
    _ ≤ (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/Real.pi*Real.sqrt (SinhHScaleBounds.constant^3))*
      ((2*SinhHScaleBounds.constant)^4*((q:ℝ)*T)^20)/(1+Δ*r/2)^M/(T*r)^A := by
        gcongr
        exact SinhHScaleBounds.shellProduct_le ha
    _ = _ := by ring

end DirichletWeylBound.SinhPrincipalErrorNormalization
