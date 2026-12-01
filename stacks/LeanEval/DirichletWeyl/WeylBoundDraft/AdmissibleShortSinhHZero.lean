module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellResonancePacket

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortSinhHZero
open ProductMellin HOctantPoisson DyadicRescale AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHSpectrum

lemma phaseScale_eq (q : ℕ)(n : DyadicSeries.Scale)(e : Signs)(L : Fin 4→ℝ)(σ : ℝ)
    {r : ℝ}(hr : 0<r) :
    phaseScale q n e L σ=AdmissibleShortHGaussianNormalized.center q n L*r^3*
      (shellParameters σ n e L r 0*shellParameters σ n e L r 1*shellParameters σ n e L r 2) := by
  unfold phaseScale shellParameters
  field_simp

lemma positive_of_parameters {q : ℕ}[NeZero q](n : DyadicSeries.Scale)(e : Signs)
    (L : Fin 4→ℝ)(hL : ∀i,0<L i)(σ : ℝ){r : ℝ}(hr : 0<r)(z : Space 4)
    (ha : GaussianTransverseChart.scaled (shellParameters σ n e L r) z∈AdmissibleShortSinhShellSupport.parameterBox) :
    0<phaseScale q n e L σ := by
  have hp (i : Fin 3) : 0<shellParameters σ n e L r i := by
    have hh : 0<GaussianTransverseChart.scaled (shellParameters σ n e L r) z i := by
      have h := ha.1 i
      linarith only [h]
    exact pos_of_mul_pos_left hh (Real.exp_pos _).le
  rw [phaseScale_eq q n e L σ hr]
  exact mul_pos (mul_pos (center_pos q n L hL) (pow_pos hr 3)) (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2))

/-- Forbidden original octants force empty theta support, not an assumed positive phase scale. -/
lemma carrier_zero {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ b : ℝ){r R : ℝ}
    (hr : 0<r)(hr1 : r≤1/2)(hR : 0<R)(M : ℕ)(v : DyadicTailSummation.Index)
    (e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)
    (hx : phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ≤0)(z : Space 4) :
    carrier χ T Δ R r b M v e k σ z=0 := by
  apply (SinhShellResonancePacket.zero_of_no_support BroadUniformLogProfile.family
    (AdmissibleShortHFullFamily.cutoffs q T M,k) (fun _=>0) χ 0 0 0 σ (-1) T Δ b
    (firstScale q v.2) (secondScale q ((v.1+1:ℕ):ℝ) v.2)
    (Real.log (center q v.2 (PhysicalProfileDyadic.scales k)*r))
    (phaseScale q v.2 e (PhysicalProfileDyadic.scales k) σ) 0 hr hr1 hR
    (shellParameters σ v.2 e (PhysicalProfileDyadic.scales k) r) ?_).1 z
  rintro ⟨z,hz,ha,hh⟩
  exact (not_lt_of_ge hx) (positive_of_parameters v.2 e _ (PhysicalProfileDyadic.scales_pos k) σ hr z ha)

end DirichletWeylBound.AdmissibleShortSinhHZero
