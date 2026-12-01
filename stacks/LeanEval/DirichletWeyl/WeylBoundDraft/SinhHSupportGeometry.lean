module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHSupportGeometry
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHSpectrum

/-- Original common broad and moving-theta support, without any auxiliary spectral truncation. -/
def active (σ : ℝ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(r : ℝ) : Prop :=
  ∃z : Space 4,z∈BroadLogCutoffFamily.box ∧
    GaussianTransverseChart.scaled (shellParameters σ n e L r) z∈AdmissibleShortSinhShellSupport.parameterBox

lemma parameter_bounds {σ r : ℝ}{n : DyadicSeries.Scale}{e : Signs}{L : Fin 4→ℝ}
    (h : active σ n e L r)(i : Fin 3) :
    1/32≤shellParameters σ n e L r i ∧ shellParameters σ n e L r i≤32*Real.cosh 1 := by
  obtain ⟨z,hz,ha⟩ := h
  have he := AdmissibleShortRetainedHGeometry.coordinates hz i.castSucc
  have hb₁ := ha.1 i
  have hb₂ := ha.2 i
  change 1/16≤shellParameters σ n e L r i*expPoint z i.castSucc at hb₁
  change shellParameters σ n e L r i*expPoint z i.castSucc≤16*Real.cosh 1 at hb₂
  have hp : 0<shellParameters σ n e L r i :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/16) hb₁) (Real.exp_pos _).le
  constructor <;> nlinarith only [he.1,he.2,hb₁,hb₂,hp]

lemma stationary_pos {σ r : ℝ}{n : DyadicSeries.Scale}{e : Signs}{L : Fin 4→ℝ}
    (hr : 0<r)(h : active σ n e L r)(i : Fin 3) : 0<stationary σ n e L i := by
  have hp : 0<shellParameters σ n e L r i := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/32) (parameter_bounds h i).1
  exact (div_pos_iff.mp hp).resolve_right (fun h=>not_lt_of_ge hr.le h.2) |>.1

lemma carrier_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ b : ℝ){r R : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)
    (hn : ¬active σ v.2 e (PhysicalProfileDyadic.scales k) r)(z : Space 4) :
    carrier χ T Δ R r b M v e k σ z=0 := by
  apply (SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family
    (AdmissibleShortHFullFamily.cutoffs q T M,k) (fun _=>0) χ 0 0 0 σ (-1) T Δ b
    (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
    (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ) 0 hr hr1 hR
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) ?_).1 z
  rintro ⟨z,hz,ha,hh⟩
  exact hn ⟨z,hz,ha⟩

end DirichletWeylBound.SinhHSupportGeometry
