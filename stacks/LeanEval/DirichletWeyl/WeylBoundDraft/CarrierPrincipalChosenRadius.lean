module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CarrierPrincipalCoarseRemainder
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourLargeSaving
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourGeometry
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourAbsorption

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.CarrierPrincipalChosenRadius
open ProductMellin AnisotropicHMellin AdmissibleShortHGaussianNormalized

/-- Actual contour remainder at a genuine packet-dependent radius has arbitrary
conductor saving under the explicit upper width. Both large and bounded U are covered. -/
theorem exists_bound (c B θ E : ℝ) (hc : 0<c) (hc2 : c<1/2) (hB : 0≤B) (hθ : 0<θ)
    {d D : ℝ} (hd : 0<d) (hdD : d≤D) : ∃τ : ℝ,0<τ ∧ ∃C : ℝ,0<C ∧
    ∀{q : ℕ} [NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b : ℝ) (M K : ℕ) (v : DyadicTailSummation.Index)
      (e : HOctantPoisson.Signs) (k : PhysicalProfileDyadic.Index 4),
    64*Real.pi≤T → 1≤Δ → Δ^2≤T → σ^2=1 → |b|=T → Δ≤T^(θ/2) →
    k∈AdmissibleShortRetainedHSelection.selected q T K v e σ →
    ((q:ℝ)*T)^θ≤T^2/center q v.2 (PhysicalProfileDyadic.scales k) →
    let L := PhysicalProfileDyadic.scales k
    let U := T^2/center q v.2 L
    ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c
      (PrincipalContourRadius.radius τ U) B‖≤
      C*CompactMellinScaleEnvelope.scale L (1-c) (1+c)*
        ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖*((q:ℝ)*T)^(-E) := by
  obtain ⟨N,A,hsave⟩ := PrincipalContourLargeSaving.exists_bound θ (E+2) hθ
  obtain ⟨τ,hτ,Cr,hCr,hr⟩ := CarrierPrincipalContourRemainder.exists_bound c 1 hc hc2 (by norm_num) hd hdD N A
  obtain ⟨Cs,hCs,hsave⟩ := hsave B (32*Real.pi) τ hB (by positivity) hτ
  obtain ⟨Cc,hCc,hcoarse⟩ := CarrierPrincipalCoarseRemainder.exists_bound c hc hc2 hd hdD
  let G := CarrierSelectedRemainderBudget.constant
  let H := 2/τ
  let V := (1+B*H)^9
  let CL := Cr*Cs*G
  let CS := Cc*G*V*H^(max 0 (E+16)/θ)
  have hG : 0<G := CarrierSelectedRemainderBudget.constant_pos
  have hH : 0<H := by dsimp [H];positivity
  have hV : 0<V := by dsimp [V];positivity
  have hCL : 0<CL := by dsimp [CL];positivity
  have hCS : 0<CS := by dsimp [CS];positivity
  refine ⟨τ,hτ,CL+CS,by positivity,?_⟩
  intro q iq hq χ hχ T Δ σ b M K v e k hT hΔ hDT hσ hbt hwidth hk hU
  dsimp only
  let Q : ℝ := (q:ℝ)*T
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let U := T^2/X
  let S := CompactMellinScaleEnvelope.scale L (1-c) (1+c)
  let P := ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (NeZero.one_le : 1≤q)
  have hT1 : 1≤T := by nlinarith only [Real.pi_gt_three,hT]
  have hT0 : 0<T := lt_of_lt_of_le zero_lt_one hT1
  have hQ1 : 1≤Q := one_le_mul_of_one_le_of_one_le hq1 hT1
  have hQ0 : 0<Q := lt_of_lt_of_le zero_lt_one hQ1
  have hTQ : T≤Q := by dsimp only [Q];nlinarith only [hq1,hT0]
  have hqQ : (q:ℝ)≤Q := by dsimp only [Q];nlinarith only [hq1,hT1]
  have hX : 0<X := center_pos q v.2 _ (PhysicalProfileDyadic.scales_pos k)
  have hU1 : 1≤U := (Real.one_le_rpow hQ1 hθ.le).trans hU
  have hU0 : 0<U := lt_of_lt_of_le zero_lt_one hU1
  have hS : 0≤S := (CompactMellinScaleEnvelope.scale_pos L (PhysicalProfileDyadic.scales_pos k) (1-c) (1+c)).le
  have hP : 0≤P := norm_nonneg _
  have hcenter : T/(32*Real.pi)≤X := AdmissibleShortRetainedHGeometry.center_lower hk
  have hgeom : X^(-3/2:ℝ)/T≤G := PrincipalContourGeometry.prefactor_le hT1 hX hcenter hU1
  have hfreq : U≤(32*Real.pi)*Q := PrincipalContourGeometry.frequency_le hT0.le hX hcenter hTQ
  have hqp : (q:ℝ)^(c+1)≤Q^2 := PrincipalContourGeometry.conductor_le hq1 hqQ (by linarith only [hc2])
  have hΔ0 : 0≤Δ := le_trans zero_le_one hΔ
  have hΔQ : Δ≤Q := by nlinarith only [hΔ,hDT,hTQ]
  have hwidthQ : Δ≤Q^(θ/2) := PrincipalContourGeometry.width_le hT0.le hTQ hθ.le hwidth
  have hbound : ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c
      (PrincipalContourRadius.radius τ U) B‖≤(CL+CS)*S*P*Q^(-E) := by
    have hR0 : 0≤PrincipalContourRadius.radius τ U := PrincipalContourRadius.nonneg τ U
    by_cases hlarge : 2≤τ*U
    · have hm := hsave Q U Δ hQ1 hΔ0 hΔQ hwidthQ hU hfreq hlarge
      have herr := hr hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ.le hU
        (PrincipalContourRadius.radius τ U) B (PrincipalContourRadius.one_le τ U) hB (PrincipalContourRadius.separated hlarge)
      have hsum : 0≤Δ^(14+N)*(B*U)*(1+B*U)^8/(PrincipalContourRadius.radius τ U)^N+Δ^13*U^(-(A:ℝ)) := by positivity
      have hfinish : ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c
          (PrincipalContourRadius.radius τ U) B‖≤CL*S*P*Q^(-E) :=
        herr.trans (PrincipalContourAbsorption.large hQ0 hCr.le hS hP (by positivity) (by positivity)
          hT0 hsum hG.le hCs.le hqp hgeom hm)
      exact hfinish.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCS.le) hS) hP) (by positivity))
    · have hus : U≤H := (le_div_iff₀ hτ).mpr (by simpa only [mul_comm] using (le_of_not_ge hlarge))
      have hrad : PrincipalContourRadius.radius τ U=1 := PrincipalContourRadius.of_small (le_of_not_ge hlarge)
      have hy : (1+B*U)^9≤V := pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hus hB)) _
      rw [hrad]
      have herr := hcoarse hq χ hχ T Δ σ b θ M K v e k hT hΔ hDT hσ hbt hk hθ.le hU B hB
      have hfinish : ‖CarrierPrincipalContourRemainder.term χ T Δ M v e k σ b d D c 1 B‖≤CS*S*P*Q^(-E) :=
        herr.trans (PrincipalContourAbsorption.small hQ1 hθ hCc.le hS hP (by positivity) (by positivity)
          hT0 hG.le hΔ0 (by positivity) hV.le hqp hgeom hΔQ hy (hU.trans hus))
      exact hfinish.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCL.le) hS) hP) (by positivity))
  exact hbound

end DirichletWeylBound.CarrierPrincipalChosenRadius
