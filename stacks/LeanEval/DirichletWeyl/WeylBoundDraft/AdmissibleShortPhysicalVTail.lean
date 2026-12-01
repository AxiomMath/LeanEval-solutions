module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalVDecay
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallTail
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHArithmetic

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalVTail
open Complex Real Set MeasureTheory Filter ProductMellin DyadicRescale
open AdmissibleShortSpatialComplementIdentity

/-- The physical compact cutoff is fixed before all arithmetic and dyadic parameters. -/
def cutoff (R v : ℝ) : ℂ := ShortSmallCutoff.cutoff (v/R)

def exterior (R v : ℝ) : ℂ := 1-cutoff R v

lemma integrable_cutoff {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(s : ℝ)(m : Fin 3→ℝ) :
    Integrable (fun v=>cutoff R v*retained χ T Δ Y₁ Y₂ s X m v) := by
  apply (integrable_retained χ hΔ hDT hY₁ hY₂ hX s m).bdd_mul
    ((ShortSmallCutoff.smooth.continuous.comp (continuous_id.div_const R)).aestronglyMeasurable)
  exact Eventually.of_forall (fun v=>ShortSmallCutoff.norm_le_one (v/R))

lemma integrable_exterior {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(s : ℝ)(m : Fin 3→ℝ) :
    Integrable (fun v=>exterior R v*retained χ T Δ Y₁ Y₂ s X m v) := by
  apply (integrable_retained χ hΔ hDT hY₁ hY₂ hX s m).bdd_mul
    ((continuous_const.sub (ShortSmallCutoff.smooth.continuous.comp (continuous_id.div_const R))).aestronglyMeasurable)
  exact Eventually.of_forall (fun v=>ShortSmallCutoff.norm_complement_le_one (v/R))

/-- Exact original retained integral decomposition, before any H or Mellin projection. -/
lemma integral_split {q : ℕ}(χ : DirichletCharacter ℂ q){T Δ Y₁ Y₂ X R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hY₁ : 0<Y₁)(hY₂ : 0<Y₂)(hX : 0<X)(s : ℝ)(m : Fin 3→ℝ) :
    (∫v,retained χ T Δ Y₁ Y₂ s X m v)=
      (∫v,cutoff R v*retained χ T Δ Y₁ Y₂ s X m v)+
      (∫v,exterior R v*retained χ T Δ Y₁ Y₂ s X m v) := by
  rw [←integral_add (integrable_cutoff χ hΔ hDT hY₁ hY₂ hX s m)
    (integrable_exterior χ hΔ hDT hY₁ hY₂ hX s m)]
  apply integral_congr_ae
  filter_upwards [] with v
  simp [exterior,sub_mul]

/-- Arbitrary physical v-exterior saving for the actual retained oscillatory integral,
uniform at every stationary parameter and every Fourier frequency. -/
theorem exists_integral_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ Y₁ Y₂ s X R : ℝ)(m : Fin 3→ℝ),
      1≤Δ → Δ^2≤T → 0<Y₁ → 0<Y₂ → 0<R →
      ‖∫v,exterior R v*retained χ T Δ Y₁ Y₂ s X m v‖≤C/Δ/(1+Δ*R)^N := by
  obtain ⟨A,hA,ha⟩ := AdmissibleShortPhysicalVDecay.exists_retained_bound (N+2)
  obtain ⟨B,hB,hb⟩ := ShortSmallTail.exists_tail_bound N
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro q χ T Δ Y₁ Y₂ s X R m hΔ hDT hY₁ hY₂ hR
  have h := hb (retained χ T Δ Y₁ Y₂ s X m) (fun _=>1) Δ R A
    (by linarith) hR hA.le (fun v=>ha χ T Δ Y₁ Y₂ v s X m hΔ hDT hY₁ hY₂) (by simp)
  simpa only [mul_one,exterior,cutoff] using h

/-- The genuine Delta*T normalization cancels the exterior integral's 1/Delta. -/
theorem exists_value_bound (N : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d R : ℝ)(n : DyadicSeries.Scale)
      (s : ℝ)(r : ℕ+)(m : HOctantPoisson.Frequency),
      1≤Δ → Δ^2≤T → 0<d → 0<R →
      ‖AdmissibleShortRetainedHArithmetic.value χ T Δ d n s (exterior R) r m‖≤
        C*T*Real.sqrt (NormalizedMinusEstimate.volumeScale n)/(1+Δ*R)^N := by
  obtain ⟨C,hC,hb⟩ := exists_integral_bound N
  refine ⟨C/Real.pi,div_pos hC Real.pi_pos,?_⟩
  intro q iq χ T Δ d R n s r m hΔ hDT hd hR
  let : NeZero r.val := ⟨r.ne_zero⟩
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast NeZero.pos (q*r.val)
  have hY₁ : 0<firstScale q n := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<secondScale q d n :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hT : 0<T := by nlinarith
  have hΔ0 : 0<Δ := by linarith
  have h := hb χ T Δ (firstScale q n) (secondScale q d n) s
    (NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ)) R
    (fun i=>(m i:ℝ)*DyadicPoisson.scales n i/((q*r.val:ℕ):ℝ)) hΔ hDT hY₁ hY₂ hR
  unfold AdmissibleShortRetainedHArithmetic.value
  rw [norm_div,norm_mul,Complex.norm_natCast]
  apply (div_le_iff₀ hc).mpr
  calc
    _ ≤ ((q*r.val:ℕ):ℝ)*‖(Real.sqrt (NormalizedMinusEstimate.volumeScale n):ℂ)*
        ((Δ*T/Real.pi:ℝ):ℂ)*(∫v,exterior R v*retained χ T Δ (firstScale q n)
          (secondScale q d n) s (NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ))
          (fun i=>(m i:ℝ)*DyadicPoisson.scales n i/((q*r.val:ℕ):ℝ)) v)‖ :=
      mul_le_mul_of_nonneg_right (ShortCompleteSumBound.norm_dualCoefficient_le χ false m) (norm_nonneg _)
    _ ≤ ((q*r.val:ℕ):ℝ)*(Real.sqrt (NormalizedMinusEstimate.volumeScale n)*(Δ*T/Real.pi)*
        (C/Δ/(1+Δ*R)^N)) := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_pos (by positivity : 0<Δ*T/Real.pi)]
      gcongr
    _ = _ := by field_simp

/-- The original arithmetic retained value splits with its complete coefficient untouched. -/
lemma value_split {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ d R : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(n : DyadicSeries.Scale)(s : ℝ)(r : ℕ+)(m : HOctantPoisson.Frequency) :
    AdmissibleShortRetainedHArithmetic.value χ T Δ d n s (fun _=>1) r m=
      AdmissibleShortRetainedHArithmetic.value χ T Δ d n s (cutoff R) r m+
      AdmissibleShortRetainedHArithmetic.value χ T Δ d n s (exterior R) r m := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast NeZero.pos (q*r.val)
  have hY₁ : 0<firstScale q n := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<secondScale q d n :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hX : 0<NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ) :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hc
  unfold AdmissibleShortRetainedHArithmetic.value
  simp only [one_mul]
  rw [integral_split χ hΔ hDT hY₁ hY₂ hX s]
  ring

end DirichletWeylBound.AdmissibleShortPhysicalVTail
