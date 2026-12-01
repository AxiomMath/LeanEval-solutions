module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearCubicScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhHHalfNormalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearHalfScalar

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearHalfNormalization
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearCompactIdentity

lemma cubic_abs {q : ℕ} [NeZero q] (e : Signs) (L : Fin 4→ℝ) (hL : ∀i,0<L i) :
    |cubicScale q e L|=L 0*L 1*L 2/((q:ℝ)*L 3) := by
  have hs (i : Fin 3) : |HActualMellin.realSigns e i|=1 := by
    cases he : e i <;> simp [HActualMellin.realSigns,SignedPoissonMellin.sign,he]
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  simp only [cubicScale,AdmissibleShortHProfile.phaseSign,ite_true,HActualMellin.phaseSign,
    abs_div,abs_mul,abs_neg,hs,abs_of_pos (hL _),abs_of_pos hq,one_mul,mul_one]

lemma amplitude_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hT : 0≤T) (hΔ : 0≤Δ) (hR : 0<R) (v : DyadicTailSummation.Index)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) :
    ‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v L‖=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi*(q:ℝ)^2*L 3) := by
  have hX := center_pos q v.2 L hL
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  have hc := SelectedCoreAmplitude.center_mul (q:=q) v.2 L (hL 3)
  have hd : 0≤Δ*T*R/(2*Real.pi*center q v.2 L) := div_nonneg
    (mul_nonneg (mul_nonneg hΔ hT) hR.le) (by positivity)
  simp only [AdmissibleShortSinhNearHChart.amplitude,norm_mul,
    SinhHHalfNormalization.normalization_norm χ L (hL 3),Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hd]
  change _*_*TriplePhaseStationaryDyadic.heightScale v.2*_= _
  rw [←hc]
  field_simp

/-- The genuine half-contour amplitude is exactly the square root of the original cubic
coefficient. This equality retains the small physical R factor. -/
lemma half_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hT : 0≤T) (hΔ : 0≤Δ) (hR : 0<R) (v : DyadicTailSummation.Index)
    (e : Signs) (L : Fin 4→ℝ) (hL : ∀i,0<L i) :
    ‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v L‖*
      Real.sqrt (∏i,L i)*(q:ℝ)^(3/2:ℝ)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi)*Real.sqrt |cubicScale q e L| := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hprod : (∏i,L i)=|cubicScale q e L| *(q:ℝ)*(L 3)^2 := by
    rw [cubic_abs e L hL]
    simp only [Fin.prod_univ_four]
    field_simp
  have hc := SinhNearHalfScalar.cancel hq (hL 3) (abs_nonneg (cubicScale q e L)) hprod
  rw [amplitude_norm χ hT hΔ hR v L hL]
  calc
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi))*
      (1/((q:ℝ)^2*L 3)*Real.sqrt (∏i,L i)*(q:ℝ)^(3/2:ℝ)) := by ring
    _ = _ := by rw [hc]

/-- The shifted contour leaves exactly the original physical scale product to a small
power. No support, phase cancellation or arithmetic mass is presumed. -/
lemma shifted_mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R : ℝ}
    (hT : 0≤T) (hΔ : 0≤Δ) (hR : 0<R) (v : DyadicTailSummation.Index)
    (e : Signs) (L : Fin 4→ℝ) (hL : ∀i,0<L i) (ε : ℝ) :
    ‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v L‖*
      (∏i,L i^(1/2+ε))*(q:ℝ)^(3/2+ε)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*R/(2*Real.pi)*Real.sqrt |cubicScale q e L| *
        ((∏i,L i)*(q:ℝ))^ε := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hP : 0<(∏i,L i) := Finset.prod_pos (fun i _=>hL i)
  rw [SelectedCoreHalfCancellation.product_shift L hL,Real.rpow_add hq,Real.mul_rpow hP.le hq.le]
  calc
    _ = (‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v L‖*
      Real.sqrt (∏i,L i)*(q:ℝ)^(3/2:ℝ))*((∏i,L i)^ε*(q:ℝ)^ε) := by ring
    _ = _ := by rw [half_mass χ hT hΔ hR v e L hL]
end DirichletWeylBound.AdmissibleShortSinhNearHalfNormalization
