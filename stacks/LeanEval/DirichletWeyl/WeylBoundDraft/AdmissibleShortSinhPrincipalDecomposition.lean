module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalTerms

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhPrincipalDecomposition
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart AdmissibleShortSinhPrincipalTerms

/-- One fixed scalar cutoff and one original-radius threshold give the exact full
one-carrier decomposition on every original octant, including empty theta support. -/
theorem exists_carrier_decomposition : ∃K R₀ : ℝ,1≤K ∧ 4≤R₀ ∧
    ∀{q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ b r R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4),
    σ^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → R₀≤R →
    center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ∀c Z Y : ℝ,0<c → c<1/2 → 0≤Z → 0≤Y →
    AnisotropicPrincipalProfile.error χ (full χ T Δ R r M v e k σ b (fun _=>1+c)) (fun _=>1+c)=
      left χ T Δ R r K M v e k σ b c Y+contour χ T Δ R r K M v e k σ b c Z Y+
        tail χ T Δ R r K M v e k σ b c Y := by
  obtain ⟨K,hK,hdec⟩ := SinhShellPrincipalTruncation.exists_decomposition BroadUniformLogProfile.family
  obtain ⟨D,hD,hDb⟩ := SinhShellScaleSupport.exists_compact_bounds BroadUniformLogProfile.family.compact
  refine ⟨K,8192*D,hK,by nlinarith only [hD],?_⟩
  intro q iq hq χ hχ T Δ σ b r R M v e k hσ hΔ hDT hbt hr hr1 hR hXT c Z Y hc hc2 hZ hY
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
  have hxU : x=U*r^2 := by dsimp only [U];field_simp
  by_cases hhas : ∃z : Space 4,z∈BroadUniformLogProfile.family.supportSet ∧
      GaussianTransverseChart.scaled a z∈AdmissibleShortSinhShellSupport.parameterBox ∧ R/2≤Real.exp (u+z 3)
  · obtain ⟨z,hz,ha,hh⟩ := hhas
    obtain ⟨hTr,hU⟩ := SinhShellScaleSupport.scales_of_support hD hR hX hr hXT hex hUeq (hDb z hz) ha hh
    exact hdec p hq χ hχ L (PhysicalProfileDyadic.scales_pos k) 0 0 0 σ (-1) T Δ b
      (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2) u r R x U a
      hσ (by norm_num) hΔ hDT hbt hr hr1 hR4 hTr hU hxU c Z Y hc hc2 hZ hY
  · obtain ⟨ho,hf⟩ := SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family p
      (PositiveIntervalCutoff.cutoff (1/K) K) χ 0 0 0 σ (-1) T Δ b (firstScale q v.2)
      (secondScale q ((v.1+1:ℕ):ℝ) v.2) u x U hr hr1 (by linarith only [hR4]) a hhas
    have hcoef : coefficient χ T Δ R r K M v e k σ b=0 := funext (fun z=>funext (hf z))
    dsimp only [p,u,X,L,x,a] at ho
    have hfull : full χ T Δ R r M v e k σ b (fun _=>1+c)=0 := by
      funext t
      unfold full SinhShellPhysicalSpectrum.spectrum CompactLogMellin.transform
      simp only [ho,mul_zero,integral_zero,Pi.zero_apply]
    simp only [left,contour,tail,amplitude,hcoef,PhysicalPrincipalZero.amplitude,
      PhysicalPrincipalZero.principal,PhysicalPrincipalZero.remainder,PhysicalPrincipalZero.tail,hfull,
      AnisotropicPrincipalProfile.error,PhysicalSpectrumRestriction.spectrum,Pi.zero_apply,zero_mul,mul_zero,integral_zero,add_zero]

/-- The complete original MINUS principal functional splits into the finite left,
literal contour remainder and actual omitted-y spectrum with both carriers and exact amplitude. -/
theorem exists_decomposition : ∃K R₀ : ℝ,1≤K ∧ 4≤R₀ ∧
    ∀{q : ℕ}[NeZero q],q.IsCubeFree' → ∀χ : DirichletCharacter ℂ q,χ.IsPrimitive →
    ∀(T Δ σ r R : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4),
    σ^2=1 → 1≤Δ → Δ^2≤T → 0<r → r≤1/2 → R₀≤R →
    center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    ∀c Z Y : ℝ,0<c → c<1/2 → 0≤Z → 0≤Y →
    AdmissibleShortSinhPrincipalResidue.principal χ T Δ R r M v e k σ c=
      AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
        ((left χ T Δ R r K M v e k σ T c Y+left χ T Δ R r K M v e k σ (-T) c Y)+
         (contour χ T Δ R r K M v e k σ T c Z Y+contour χ T Δ R r K M v e k σ (-T) c Z Y)+
         (tail χ T Δ R r K M v e k σ T c Y+tail χ T Δ R r K M v e k σ (-T) c Y)) := by
  obtain ⟨K,R₀,hK,hR₀,hdec⟩ := exists_carrier_decomposition
  refine ⟨K,R₀,hK,hR₀,?_⟩
  intro q iq hq χ hχ T Δ σ r R M v e k hσ hΔ hDT hr hr1 hR hXT c Z Y hc hc2 hZ hY
  have hT : 0<T := by nlinarith only [hΔ,hDT]
  have hΔT : Δ≤T := by nlinarith only [hΔ,hDT]
  have hRpos : 0<R := by linarith only [hR₀,hR]
  rw [AdmissibleShortSinhPrincipalResidue.pair_eq hq χ hχ hΔ hΔT hσ hr hRpos hc M v e k]
  change AdmissibleShortSinhHProfile.amplitude χ T Δ v (PhysicalProfileDyadic.scales k)*
    (AnisotropicPrincipalProfile.error χ (full χ T Δ R r M v e k σ T (fun _=>1+c)) (fun _=>1+c)+
      AnisotropicPrincipalProfile.error χ (full χ T Δ R r M v e k σ (-T) (fun _=>1+c)) (fun _=>1+c))=_
  rw [hdec hq χ hχ T Δ σ T r R M v e k hσ hΔ hDT (abs_of_pos hT) hr hr1 hR hXT c Z Y hc hc2 hZ hY,
    hdec hq χ hχ T Δ σ (-T) r R M v e k hσ hΔ hDT (by rw [abs_neg,abs_of_pos hT]) hr hr1 hR hXT c Z Y hc hc2 hZ hY]
  ring

end DirichletWeylBound.AdmissibleShortSinhPrincipalDecomposition
