module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhPrincipalOriginalSupport
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhPrincipalTerms
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHSupportGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhPrincipalSupport
open Real Set ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhHChart
open AdmissibleShortSinhPrincipalTerms

def active (q : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)
    (σ r R : ℝ) : Prop :=
  ∃z : Space 4,z∈BroadUniformLogProfile.family.supportSet ∧
    GaussianTransverseChart.scaled (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) z∈
      AdmissibleShortSinhShellSupport.parameterBox ∧
    R/2≤Real.exp (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r)+z 3)

lemma coefficient_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ b K : ℝ){r R : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)(hn : ¬active q v e k σ r R) :
    coefficient χ T Δ R r K M v e k σ b=0 := by
  obtain ⟨_,hf⟩ := SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family
    (AdmissibleShortHFullFamily.cutoffs q T M,k) (PositiveIntervalCutoff.cutoff (1/K) K)
    χ 0 0 0 σ (-1) T Δ b (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
    (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ)
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2) hr hr1 hR
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) hn
  exact funext (fun z=>funext (hf z))

/-- A single genuine broad-support constant controls the actual original scales,
including the unchanged retained height radius. -/
theorem exists_bounds : ∃D : ℝ,1≤D ∧ ∀(q : ℕ)[NeZero q](T σ r R K : ℝ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4),
    1≤K → 0<r → 8192*D+64*D*K≤R → center q v.2 (PhysicalProfileDyadic.scales k)≤16*T →
    active q v e k σ r R →
    2*K≤T*r ∧ 1≤phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ/r^2 ∧
    R≤32*D*(T*r) ∧ SinhHSupportGeometry.active σ v.2 e (PhysicalProfileDyadic.scales k) r := by
  obtain ⟨D,hD,hb⟩ := SinhShellScaleSupport.exists_compact_bounds BroadUniformLogProfile.family.compact
  refine ⟨D,hD,?_⟩
  intro q _ T σ r R K v e k hK hr hR hXT ha
  obtain ⟨z,hz,ha,hh⟩ := ha
  let L := PhysicalProfileDyadic.scales k
  let X := center q v.2 L
  let u := Real.log (X*r)
  let x := phaseScale q v.2 e L σ
  let a := shellParameters σ v.2 e L r
  have hX : 0<X := center_pos q v.2 L (PhysicalProfileDyadic.scales_pos k)
  have he : Real.exp u=X*r := Real.exp_log (mul_pos hX hr)
  have hx : x=X*r^3*(a 0*a 1*a 2) := AdmissibleShortSinhHZero.phaseScale_eq q v.2 e L σ hr
  have hU : x/r^2=Real.exp u*(a 0*a 1*a 2) := SinhShellPhaseScale.phase_scale hr.ne' hx he
  have hs := SinhPrincipalOriginalSupport.bounds hD hK hR hX hr hXT he hU (hb z hz) ha hh
  exact ⟨hs.1,hs.2.1,hs.2.2,⟨z,hz,ha⟩⟩

end DirichletWeylBound.AdmissibleShortSinhPrincipalSupport
