module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellLeftPrincipal
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPrincipalScaling

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhLeftPrincipal
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart AdmissibleShortSinhPrincipalTerms

/-- The literal original one-carrier left principal has its normalized shell width.
The fixed cutoff K may be the exact decomposition cutoff, without changing original R. -/
theorem exists_bound (K : ℝ)(hK : 1≤K)(c ε B : ℝ)(hc : 0<c)(hc2 : c<1/2)
    (hε : 0<ε)(hε1 : ε≤1)(hB : 1≤B)(N : ℕ) :
    ∃C R₀ : ℝ,0<C ∧ 4≤R₀ ∧ ∀{q : ℕ}[NeZero q],q.IsCubeFree' →
    ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b r R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4),
    σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
    T/(64*Real.pi)≤center q v.2 (PhysicalProfileDyadic.scales k) →
    center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ‖left χ T Δ R r K M v e k σ b c (B*(T*r))‖≤
      C*r*(Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)))^(-3/2:ℝ)/
        (1+Δ*r/2)^N*(T*r)^ε*(∏i,PhysicalProfileDyadic.scales k i^(1-c))*(q:ℝ)^(c+ε) := by
  obtain ⟨C,hC,hleft⟩ := SinhShellLeftPrincipal.exists_bound BroadUniformLogProfile.family K hK c ε hc hc2 hε hε1 N 0 0 0
  obtain ⟨D,hD,hDb⟩ := SinhShellScaleSupport.exists_compact_bounds BroadUniformLogProfile.family.compact
  obtain ⟨H,hH,hHb⟩ := SinhShellArithmeticScale.exists_comparison BroadUniformLogProfile.family.compact
  have hH0 : 0<H := lt_of_lt_of_le zero_lt_one hH
  refine ⟨Real.sqrt H*B^(1+ε)*C,8192*D,by positivity,by nlinarith only [hD],?_⟩
  intro q iq hq χ hχ T Δ σ b r R M v e k hσ hΔ hDT hbt hr hr1 hR hXlo hXT
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let u := Real.log (X*r)
  let x := phaseScale q v.2 e L σ
  let U := x/r^2
  let a := shellParameters σ v.2 e L r
  let p := (AdmissibleShortHFullFamily.cutoffs q T M,k)
  have hX : 0<X := center_pos q v.2 L (PhysicalProfileDyadic.scales_pos k)
  have hex : Real.exp u=X*r := Real.exp_log (mul_pos hX hr)
  have hR4 : 4≤R := by nlinarith only [hD,hR]
  have hxscale : x=X*r^3*(a 0*a 1*a 2) := AdmissibleShortSinhHZero.phaseScale_eq q v.2 e L σ hr
  have hUeq : U=Real.exp u*(a 0*a 1*a 2) := SinhShellPhaseScale.phase_scale hr.ne' hxscale hex
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  by_cases hhas : ∃z : Space 4,z∈BroadUniformLogProfile.family.supportSet ∧
      GaussianTransverseChart.scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)
  · obtain ⟨z,hz,ha,hh⟩ := hhas
    obtain ⟨hTr,hU⟩ := SinhShellScaleSupport.scales_of_support hD hR hX hr hXT hex hUeq (hDb z hz) ha hh
    have hTr0 : 0<T*r := mul_pos hT hr
    have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU
    have hx : 0<x := AdmissibleShortSinhHZero.positive_of_parameters v.2 e L (PhysicalProfileDyadic.scales_pos k) σ hr z ha
    have hcmp := hHb z hz a ha T X r x hT hr hXlo hXT hx hxscale
    have hratio := CubicShellScale.sqrt_ratio hU0 hH0 hcmp.1.1
    have hmain := hleft p hq χ hχ L (PhysicalProfileDyadic.scales_pos k) σ (-1) T Δ b
      (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2) u r R U a
      hσ (by norm_num) hΔ hDT hbt hr hr1 hR4 hTr hU (B*(T*r)) (one_le_mul_of_one_le_of_one_le hB hTr)
    have hprod : 0≤∏i,L i^(1-c) := Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
    exact hmain.trans ((SinhShellPrincipalScaling.bound (by positivity) hprod (by positivity)
      (zero_le_one.trans hB) hTr0 hU0 hratio).trans_eq (by ring))
  · obtain ⟨ho,hf⟩ := SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family p
      (PositiveIntervalCutoff.cutoff (1/K) K) χ 0 0 0 σ (-1) T Δ b (firstScale q v.2)
      (secondScale q ((v.1+1:ℕ):ℝ) v.2) u x U hr hr1 (by linarith only [hR4]) a hhas
    have hcoef : coefficient χ T Δ R r K M v e k σ b=0 := funext (fun z=>funext (hf z))
    simp only [left,amplitude,hcoef,PhysicalPrincipalZero.amplitude,PhysicalPrincipalZero.principal,norm_zero]
    have hprod : 0≤∏i,PhysicalProfileDyadic.scales k i^(1-c) :=
      Finset.prod_nonneg (fun i _=>Real.rpow_nonneg (PhysicalProfileDyadic.scales_pos k i).le _)
    positivity

end DirichletWeylBound.AdmissibleShortSinhLeftPrincipal
