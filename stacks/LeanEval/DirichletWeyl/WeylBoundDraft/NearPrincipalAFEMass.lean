module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AFEParameterDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.TriplePhaseStationaryDyadic
public import LeanEval.DirichletWeyl.WeylBoundDraft.DyadicTailSummation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NearPrincipalAFEMass
open Real AFEParameterDecay

lemma factor_mass {T Y : ℝ} (hT : 0<T) (hY : 0<Y) (j : ℕ) :
    factor 1 j T Y*Y≤T^j := by
  unfold factor
  rw [Real.rpow_neg_one]
  have hp : 0<T^j := pow_pos hT j
  have hd : 0<1+Y/T^j := by positivity
  rw [inv_mul_eq_div,div_le_iff₀ hd]
  have he : T^j*(1+Y/T^j)=T^j+Y := by field_simp
  rw [he]
  linarith

lemma pair_mass {T Y₁ Y₂ : ℝ} (hT : 0<T) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂) :
    pair 1 T Y₁ Y₂*(Y₁*Y₂)≤T^3 := by
  have h1 := factor_mass hT hY₁ 1
  have h2 := factor_mass hT hY₂ 2
  have hp := mul_le_mul h1 h2 (mul_nonneg (factor_pos 1 2 hT hY₂.le).le hY₂.le) (pow_nonneg hT.le 1)
  have e1 : pair 1 T Y₁ Y₂*(Y₁*Y₂) = factor 1 1 T Y₁ * Y₁ * (factor 1 2 T Y₂ * Y₂) := by
    simp only [pair, pow_one]; ring
  have e2 : T ^ 1 * T ^ 2 = T ^ 3 := by ring
  rw [e1, ← e2]
  exact hp

/-- Original AFE decay exactly absorbs the spatial volume at a harmless conductor cost. -/
lemma scalar {T q d H Y₁ Y₂ : ℝ} (hT : 1≤T) (hq : 1≤q) (hd : 1≤d)
    (hH : 0≤H) (hY₁ : 0<Y₁) (hY₂ : 0<Y₂)
    (he : Y₁*Y₂*q^3=d^2*H^2) :
    H*Real.sqrt (pair 1 T Y₁ Y₂)≤q^2*T^2 := by
  have hT0 : 0<T := by linarith
  have hq0 : 0<q := by linarith
  have hP := (pair_pos 1 hT0 hY₁.le hY₂.le).le
  have hmass := pair_mass hT0 hY₁ hY₂
  have hH2 : H^2≤Y₁*Y₂*q^3 := by nlinarith [sq_nonneg H,mul_nonneg (show 0≤d^2-1 by nlinarith) (sq_nonneg H)]
  have hs : (H*Real.sqrt (pair 1 T Y₁ Y₂))^2≤q^3*T^3 := by
    rw [mul_pow,Real.sq_sqrt hP]
    calc
      _ ≤ (Y₁*Y₂*q^3)*pair 1 T Y₁ Y₂ := mul_le_mul_of_nonneg_right hH2 hP
      _ = q^3*(pair 1 T Y₁ Y₂*(Y₁*Y₂)) := by ring
      _ ≤ q^3*T^3 := mul_le_mul_of_nonneg_left hmass (by positivity)
  have htq : q^3*T^3≤(q^2*T^2)^2 := by
    calc
      _ ≤ q^4*T^4 := mul_le_mul (pow_le_pow_right₀ hq (by omega)) (pow_le_pow_right₀ hT (by omega)) (by positivity) (by positivity)
      _ = _ := by ring
  exact (sq_le_sq₀ (mul_nonneg hH (Real.sqrt_nonneg _)) (by positivity)).mp (hs.trans htq)

lemma original {q : ℕ} [NeZero q] {T : ℝ} (hT : 1≤T) (v : DyadicTailSummation.Index) :
    TriplePhaseStationaryDyadic.heightScale v.2 * Real.sqrt
      (pair 1 T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))≤(q:ℝ)^2*T^2 := by
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.one_le
  have hq0 : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have h1 : 0<DyadicRescale.firstScale q v.2 := div_pos (DyadicPoisson.scales_pos _ _) hq0
  have h2 : 0<DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2 := by
    unfold DyadicRescale.secondScale
    have hN1 := DyadicPoisson.scales_pos v.2 1
    have hN2 := DyadicPoisson.scales_pos v.2 2
    positivity
  apply scalar hT hq (show (1:ℝ)≤((v.1+1:ℕ):ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _))
    (TriplePhaseStationaryDyadic.heightScale_pos v.2).le h1 h2
  simp only [DyadicRescale.firstScale,DyadicRescale.secondScale,TriplePhaseStationaryDyadic.heightScale,
    NormalizedMinusEstimate.volumeScale]
  field_simp
  have hs := Real.sq_sqrt (NormalizedMinusEstimate.volumeScale_pos v.2).le
  dsimp [NormalizedMinusEstimate.volumeScale] at hs
  nlinarith only [hs]

end DirichletWeylBound.NearPrincipalAFEMass
