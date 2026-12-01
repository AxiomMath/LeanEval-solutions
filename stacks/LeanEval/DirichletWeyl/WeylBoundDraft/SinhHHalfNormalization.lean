module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreHalfCancellation
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedCoreStationary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.SinhHHalfNormalization
open PhysicalProfileDyadic HOctantPoisson AdmissibleShortHGaussianNormalized
open AdmissibleShortSinhHChart AdmissibleShortSinhHProfile

def shellProduct (σ : ℝ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(r : ℝ) : ℝ :=
  shellParameters σ v.2 e (scales k) r 0*shellParameters σ v.2 e (scales k) r 1*
    shellParameters σ v.2 e (scales k) r 2

lemma normalization_norm {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)
    (L : Fin 4→ℝ)(hL : 0<L 3) :
    ‖AdmissibleShortHProfile.normalization χ true (base L)‖=1/((q:ℝ)^3*(L 3)^2) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  simp only [AdmissibleShortHProfile.normalization,AdmissibleShortHArithmetic.multiplier,ite_true,base,
    norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hq,abs_of_pos hL,norm_one]
  congr 1
  ring

lemma amplitude_norm {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ : ℝ}
    (hT : 0≤T)(hΔ : 0≤Δ)(v : DyadicTailSummation.Index)(L : Fin 4→ℝ)(hL : 0<L 3) :
    ‖amplitude χ T Δ v L‖=‖AdmissibleShortHFullFamily.coefficient q v‖*
      TriplePhaseStationaryDyadic.heightScale v.2*Δ*T/(Real.pi*(q:ℝ)^3*(L 3)^2) := by
  simp only [amplitude,norm_mul,normalization_norm χ L hL,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (div_nonneg (mul_nonneg hΔ hT) Real.pi_pos.le)]
  unfold TriplePhaseStationaryDyadic.heightScale
  ring

lemma stationary_product (σ : ℝ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    {r : ℝ}(hr : 0<r) :
    stationary σ v.2 e (scales k) 0*stationary σ v.2 e (scales k) 1*stationary σ v.2 e (scales k) 2=
      r^3*shellProduct σ v e k r := by
  unfold shellProduct shellParameters
  field_simp

/-- Exact true half-contour cancellation leaves Delta*T*r, not an unsummable r^-1/2. -/
lemma half_mass {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ r : ℝ}
    (hT : 0≤T)(hΔ : 0≤Δ)(hσ : σ^2=1)(hr : 0<r)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i) :
    ‖amplitude χ T Δ v (scales k)‖*r*(Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)*
      Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/Real.pi*Real.sqrt (shellProduct σ v e k r) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hX := center_pos q v.2 (scales k) (scales_pos k)
  have hp : 0≤shellProduct σ v e k r := by
    exact mul_nonneg (mul_nonneg (div_pos (ha 0) hr).le (div_pos (ha 1) hr).le) (div_pos (ha 2) hr).le
  have hH : TriplePhaseStationaryDyadic.heightScale v.2*r=
      (center q v.2 (scales k)*r)*((q:ℝ)*scales k 3) := by
    rw [←SelectedCoreAmplitude.center_mul (q:=q) v.2 (scales k) (scales_pos k 3)]
    ring
  have hP : (∏i,scales k i)=(r^2*shellProduct σ v e k r)*(q:ℝ)*
      (center q v.2 (scales k)*r)*(scales k 3)^2 := by
    rw [SelectedCoreStationary.product_eq (q:=q) hσ v.2 e (scales k) (scales_pos k) ha,
      stationary_product σ v e k hr]
    ring
  have hc := SelectedCoreHalfCancellation.scalar hq (mul_pos hX hr) (scales_pos k 3)
    (mul_nonneg (sq_nonneg r) hp) hH hP
  have hs : Real.sqrt (r^2*shellProduct σ v e k r)=r*Real.sqrt (shellProduct σ v e k r) := by
    rw [Real.sqrt_mul (sq_nonneg r),Real.sqrt_sq_eq_abs,abs_of_pos hr]
  rw [Real.exp_log (mul_pos hX hr),amplitude_norm χ hT hΔ v (scales k) (scales_pos k 3)]
  calc
    _ = (‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T/Real.pi)*
      ((TriplePhaseStationaryDyadic.heightScale v.2*r)/((q:ℝ)^3*(scales k 3)^2)*
        Real.sqrt (∏i,scales k i)*(center q v.2 (scales k)*r)^(-3/2:ℝ)*(q:ℝ)^(3/2:ℝ)) := by ring
    _ = _ := by rw [hc,hs];ring

/-- At the shifted contour only a small power of the genuine physical scale product remains. -/
lemma shifted_mass {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ σ r : ℝ}
    (hT : 0<T)(hΔ : 0≤Δ)(hσ : σ^2=1)(hr : 0<r)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)
    (ha : ∀i,0<stationary σ v.2 e (scales k) i)(ε : ℝ)(N : ℕ) :
    ‖amplitude χ T Δ v (scales k)‖*r*(Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)/
      (1+Δ*r/2)^N*(T*r)^ε*(∏i,scales k i^(1/2+ε))*(q:ℝ)^(3/2+ε)=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*Δ*T*r/Real.pi/(1+Δ*r/2)^N*
        Real.sqrt (shellProduct σ v e k r)*((∏i,scales k i)*(q:ℝ)*(T*r))^ε := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hP : 0<(∏i,scales k i) := Finset.prod_pos (fun i _=>scales_pos k i)
  rw [SelectedCoreHalfCancellation.product_shift (scales k) (scales_pos k),Real.rpow_add hq,
    Real.mul_rpow (mul_pos hP hq).le (mul_pos hT hr).le,Real.mul_rpow hP.le hq.le]
  calc
    _ = (‖amplitude χ T Δ v (scales k)‖*r*(Real.exp (Real.log (center q v.2 (scales k)*r)))^(-3/2:ℝ)*
      Real.sqrt (∏i,scales k i)*(q:ℝ)^(3/2:ℝ))*
        ((∏i,scales k i)^ε*(q:ℝ)^ε*(T*r)^ε/(1+Δ*r/2)^N) := by ring
    _ = _ := by rw [half_mass χ hT.le hΔ hσ hr v e k ha];ring

end DirichletWeylBound.SinhHHalfNormalization
