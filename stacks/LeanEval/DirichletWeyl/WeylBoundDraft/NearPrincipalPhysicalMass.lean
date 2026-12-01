module

public import LeanEval.DirichletWeyl.WeylBoundDraft.NearPrincipalAFEMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhNearHalfNormalization

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.NearPrincipalPhysicalMass
open Complex Real Set ProductMellin HOctantPoisson AFEParameterDecay
open AdmissibleShortHGaussianNormalized AdmissibleShortSinhNearCompactIdentity AdmissibleShortSinhNearHProfile

lemma frequency_product {q : ℕ} [NeZero q] (n : DyadicSeries.Scale) (e : Signs)
    (L : Fin 4→ℝ) (hL : ∀i,0<L i) :
    (L 0*L 1*L 2)*(center q n L)^3=
      |normalizedFrequency q n e (base L) 0*normalizedFrequency q n e (base L) 1*
        normalizedFrequency q n e (base L) 2| * TriplePhaseStationaryDyadic.heightScale n := by
  have hX := center_pos q n L hL
  have hc := congrArg (fun x : ℝ=>|x|) (AdmissibleShortSinhNearCubicScale.cubic_eq (q:=q) n e L hL)
  rw [AdmissibleShortSinhNearHalfNormalization.cubic_abs (q:=q) e L hL,abs_div,abs_neg,abs_pow,abs_of_pos hX] at hc
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have he := (div_eq_div_iff (mul_ne_zero hq.ne' (hL 3).ne') (pow_ne_zero _ hX.ne')).mp hc
  rw [←SelectedCoreAmplitude.center_mul (q:=q) n L (hL 3)]
  nlinarith only [congrArg (fun x : ℝ=>x*center q n L) he]

lemma scalar {F S T q X H U G : ℝ} (hF : 0≤F) (hS : 0≤S) (hT : 0<T)
    (_hq : 0≤q) (_hX : 0<X) (hU : 0≤U) (hG : 0≤G)
    (hTX : T≤G*X) (hfreq : F*X^3≤(8*U)^3*H) (hafe : H*S≤q^2*T^2) :
    T*F*S≤512*G^3*U^3*q^2 := by
  have hx3 : T^3≤G^3*X^3 := by simpa only [mul_pow] using pow_le_pow_left₀ hT.le hTX 3
  have hh : (T*F*S)*T^2≤(512*G^3*U^3*q^2)*T^2 := by
    calc
      _ = (F*S)*T^3 := by ring
      _ ≤ (F*S)*(G^3*X^3) := mul_le_mul_of_nonneg_left hx3 (mul_nonneg hF hS)
      _ = G^3*((F*X^3)*S) := by ring
      _ ≤ G^3*(((8*U)^3*H)*S) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hfreq hS) (pow_nonneg hG _)
      _ = (G^3*(8*U)^3)*(H*S) := by ring
      _ ≤ (G^3*(8*U)^3)*(q^2*T^2) := mul_le_mul_of_nonneg_left hafe (by positivity)
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_right (pow_pos hT 2)).mp hh

/-- The genuine principal right-line physical mass loses only Delta, R and three low-frequency powers. -/
theorem mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T Δ R U : ℝ}
    (hT : 1≤T) (hΔ : 0≤Δ) (hR : 0<R) (hU : 0<U)
    (v : DyadicTailSummation.Index) (e : Signs) (L : Fin 4→ℝ) (hL : ∀i,0<L i)
    (hX : T/(64*Real.pi)≤center q v.2 L)
    (hm : ∀i,|normalizedFrequency q v.2 e (base L) i|≤8*U) :
    ‖AdmissibleShortSinhNearHChart.amplitude χ T Δ R v L‖*(∏i,L i)*
      Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2) (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))≤
      (512*(64*Real.pi)^3/(2*Real.pi))*‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R*U^3 := by
  have hT0 : 0<T := by linarith
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hh := NearPrincipalAFEMass.original (q:=q) hT v
  have hf : (L 0*L 1*L 2)*(center q v.2 L)^3≤(8*U)^3*TriplePhaseStationaryDyadic.heightScale v.2 := by
    rw [frequency_product v.2 e L hL,abs_mul,abs_mul]
    have hp : |normalizedFrequency q v.2 e (base L) 0| * |normalizedFrequency q v.2 e (base L) 1| * 
        |normalizedFrequency q v.2 e (base L) 2|≤(8*U)^3 := by
      calc
        _ ≤ (8*U)*(8*U)*(8*U) := by gcongr <;> exact hm _
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right hp (TriplePhaseStationaryDyadic.heightScale_pos v.2).le
  have hs := scalar (mul_nonneg (mul_nonneg (hL 0).le (hL 1).le) (hL 2).le) (Real.sqrt_nonneg _) hT0 hq.le
    (center_pos q v.2 L hL) hU.le (by positivity : 0≤64*Real.pi)
    (by simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0<64*Real.pi)).mp hX) hf hh
  rw [AdmissibleShortSinhNearHalfNormalization.amplitude_norm χ hT0.le hΔ hR v L hL,Fin.prod_univ_four]
  calc
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R/(2*Real.pi*(q:ℝ)^2))*
      (T*(L 0*L 1*L 2)*Real.sqrt (pair 1 T (DyadicRescale.firstScale q v.2)
        (DyadicRescale.secondScale q ((v.1+1:ℕ):ℝ) v.2))) := by field_simp [(hL 3).ne']
    _ ≤ (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*R/(2*Real.pi*(q:ℝ)^2))*
      (512*(64*Real.pi)^3*U^3*(q:ℝ)^2) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by field_simp [(hL 3).ne']

end DirichletWeylBound.NearPrincipalPhysicalMass
