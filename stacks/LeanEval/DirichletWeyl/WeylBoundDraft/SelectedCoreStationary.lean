module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreStationary
open Complex Real AdmissibleShortHGaussianNormalized TriplePhaseStationaryDyadic

lemma stationary_abs {σ : ℝ} (hσ : σ^2=1) (n : DyadicSeries.Scale)
    (e : HOctantPoisson.Signs) (L : Fin 4 → ℝ) (hL : ∀i,0<L i) (i : Fin 3) :
    |stationary σ n e L i|=L i.castSucc*DyadicPoisson.scales n i/heightScale n := by
  have hs : |σ|=1 := by nlinarith [sq_abs σ,abs_nonneg σ]
  have he : |HActualMellin.realSigns e i|=1 := by
    unfold HActualMellin.realSigns SignedPoissonMellin.sign
    split_ifs <;> norm_num
  simp only [stationary,AdmissibleShortHGaussianGeometry.parameters,
    frequencyParameters,AdmissibleShortHGaussianGeometry.frequency,base,
    abs_div,abs_mul,hs,he,abs_of_pos (hL i.castSucc),
    abs_of_pos (DyadicPoisson.scales_pos n i),abs_of_pos (heightScale_pos n),one_mul]

lemma coordinate_eq {σ : ℝ} (hσ : σ^2=1) (n : DyadicSeries.Scale)
    (e : HOctantPoisson.Signs) (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (ha : ∀i,0<stationary σ n e L i) (i : Fin 3) :
    L i.castSucc=stationary σ n e L i*heightScale n/DyadicPoisson.scales n i := by
  have h := stationary_abs hσ n e L hL i
  rw [abs_of_pos (ha i)] at h
  rw [h]
  field_simp [(heightScale_pos n).ne',(DyadicPoisson.scales_pos n i).ne']

/-- Three true stationary frequencies have product equal to stationary parameter product times
sqrt(original spatial volume); the physical frequencies are not independent. -/
lemma spatial_product {σ : ℝ} (hσ : σ^2=1) (n : DyadicSeries.Scale)
    (e : HOctantPoisson.Signs) (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (ha : ∀i,0<stationary σ n e L i) :
    L 0*L 1*L 2=(stationary σ n e L 0*stationary σ n e L 1*stationary σ n e L 2)*heightScale n := by
  have h0 := coordinate_eq hσ n e L hL ha 0
  have h1 := coordinate_eq hσ n e L hL ha 1
  have h2 := coordinate_eq hσ n e L hL ha 2
  change L 0=_ at h0
  change L 1=_ at h1
  change L 2=_ at h2
  rw [h0,h1,h2]
  have hH := heightScale_sq n
  unfold NormalizedMinusEstimate.volumeScale at hH
  field_simp [(DyadicPoisson.scales_pos n 0).ne',(DyadicPoisson.scales_pos n 1).ne',
    (DyadicPoisson.scales_pos n 2).ne']
  linear_combination (stationary σ n e L 0*stationary σ n e L 1*stationary σ n e L 2*heightScale n)*hH

/-- Exact product of all four physical H scales in the stationary regime. -/
lemma product_eq {q : ℕ} [NeZero q] {σ : ℝ} (hσ : σ^2=1) (n : DyadicSeries.Scale)
    (e : HOctantPoisson.Signs) (L : Fin 4 → ℝ) (hL : ∀i,0<L i)
    (ha : ∀i,0<stationary σ n e L i) :
    (∏i,L i)=(stationary σ n e L 0*stationary σ n e L 1*stationary σ n e L 2)*
      (q:ℝ)*center q n L*(L 3)^2 := by
  have hP := spatial_product hσ n e L hL ha
  have hX := SelectedCoreAmplitude.center_mul (q:=q) n L (hL 3)
  calc
    (∏i,L i)=(L 0*L 1*L 2)*L 3 := by simp [Fin.prod_univ_succ];ring
    _ = _ := by rw [hP,←hX];ring

end DirichletWeylBound.SelectedCoreStationary
