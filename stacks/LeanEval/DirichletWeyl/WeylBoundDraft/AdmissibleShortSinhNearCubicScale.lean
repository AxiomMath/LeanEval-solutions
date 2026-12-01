module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearCubicScale
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearCompactIdentity
open AdmissibleShortSinhNearHProfile

/-- Exact original cubic compensation coefficient in normalized physical frequencies. -/
lemma cubic_eq {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) (e : Signs)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) :
    cubicScale q e L= -(normalizedFrequency q n e (base L) 0*
      normalizedFrequency q n e (base L) 1*normalizedFrequency q n e (base L) 2)/(center q n L)^2 := by
  have hq : (q:ℝ)≠0 := by exact_mod_cast NeZero.ne q
  have hs := Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos n).le
  have hN : NormalizedMinusEstimate.volumeScale n≠0 := (NormalizedMinusEstimate.volumeScale_pos n).ne'
  simp only [cubicScale,AdmissibleShortHProfile.phaseSign,ite_true,HActualMellin.phaseSign,
    normalizedFrequency,realFrequency,base,AdmissibleShortHGaussianNormalized.center,AdmissibleShortHGaussianGeometry.height,
    TriplePhaseStationaryDyadic.heightScale,div_pow,hs]
  field_simp [hq,(hL 3).ne',hN]
  have h2 : (2:Fin 3).castSucc=(2:Fin 4) := rfl
  simp only [NormalizedMinusEstimate.volumeScale,Fin.castSucc_zero,Fin.castSucc_one,h2]
  ring

/-- Middle support and a bounded actual low-frequency vector control the original cubic
coefficient uniformly in all physical/arithmetic scales. -/
lemma cubic_bound {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) (e : Signs)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) {T U : ℝ} (hT : 1≤T) (hU : 0<U)
    (hX : T/(64*Real.pi)≤center q n L)
    (hm : ∀i,|normalizedFrequency q n e (base L) i|≤8*U) :
    |cubicScale q e L|≤(64*Real.pi)^2*(8*U)^3 := by
  let X := center q n L
  have hX0 : 0<X := center_pos q n L hL
  have hsmall : 1/(64*Real.pi)≤X := (div_le_div_of_nonneg_right hT (by positivity)).trans hX
  have hinv : 1/X≤64*Real.pi := (div_le_iff₀ hX0).mpr (by
    have hh := (div_le_iff₀ (by positivity : (0:ℝ)<64*Real.pi)).mp hsmall
    nlinarith)
  rw [cubic_eq n e L hL,abs_div,abs_neg,abs_pow,abs_of_pos hX0,abs_mul,abs_mul]
  change (_*_*_)/X^2≤_
  calc
    _ = (|normalizedFrequency q n e (base L) 0| *|normalizedFrequency q n e (base L) 1| *
      |normalizedFrequency q n e (base L) 2|)*(1/X)^2 := by ring
    _ ≤ ((8*U)*(8*U)*(8*U))*(64*Real.pi)^2 := by gcongr <;> exact hm _
    _ = _ := by ring

/-- Explicit polynomial loss of the genuine original phase on an active low packet. -/
def bound (R U : ℝ) : ℝ := 2+3*R+48*U+(64*Real.pi)^2*(8*U)^3

lemma size_le {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) (e : Signs)
    (k : PhysicalProfileDyadic.Index 4) {T R U : ℝ} (hT : 1≤T) (hU : 0<U)
    (hX : T/(64*Real.pi)≤center q n (PhysicalProfileDyadic.scales k))
    (hm : ∀i,|normalizedFrequency q n e (base (PhysicalProfileDyadic.scales k)) i|≤8*U) :
    AdmissibleShortSinhNearHMellin.size q n R e k≤bound R U := by
  have hc := cubic_bound n e (PhysicalProfileDyadic.scales k) (PhysicalProfileDyadic.scales_pos k) hT hU hX hm
  have hsum : (∑i,|normalizedFrequency q n e (base (PhysicalProfileDyadic.scales k)) i|)≤24*U := by
    calc
      _ ≤ ∑_i : Fin 3,8*U := Finset.sum_le_sum (fun i _=>hm i)
      _ = 24*U := by simp;ring
  unfold AdmissibleShortSinhNearHMellin.size SinhNearPhaseCoefficients.scale bound
  linarith

lemma bound_pos {R U : ℝ} (hR : 0<R) (hU : 0<U) : 0<bound R U := by
  unfold bound
  positivity

/-- The crude original-phase loss is cubic in the chosen small radii. -/
lemma bound_le {R U : ℝ} (hR : 0<R) (hU : 0<U) :
    bound R U≤(53+512*(64*Real.pi)^2)*(1+R+U)^3 := by
  have hS : 1≤1+R+U := by linarith
  have h1 : (1:ℝ)≤(1+R+U)^3 := one_le_pow₀ hS
  have hR1 : R≤1+R+U := by linarith
  have hU1 : U≤1+R+U := by linarith
  have hS3 : 1+R+U≤(1+R+U)^3 := by
    calc
      _ = (1+R+U)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hS (by omega)
  have hR3 := hR1.trans hS3
  have hU3 := hU1.trans hS3
  have hcube : U^3≤(1+R+U)^3 := by gcongr
  unfold bound
  nlinarith [mul_le_mul_of_nonneg_left hcube (sq_nonneg (64*Real.pi))]
end DirichletWeylBound.AdmissibleShortSinhNearCubicScale
