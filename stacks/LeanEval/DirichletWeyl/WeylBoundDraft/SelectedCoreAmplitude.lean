module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SelectedCoreAmplitude
open Complex Real AdmissibleShortHGaussianNormalized

/-- The original H normalization retains the exact conductor cube and modulus square. -/
lemma normalization_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (L : Fin 4 → ℝ) (hL : 0<L 3) :
    ‖AdmissibleShortHProfile.normalization χ false (base L)‖=
      1/((q:ℝ)^3*(L 3)^2) := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hχ : ‖χ (-1)‖=1 := by
    simpa using χ.unit_norm_eq_one (-1 : (ZMod q)ˣ)
  simp only [AdmissibleShortHProfile.normalization,AdmissibleShortHArithmetic.multiplier,
    Bool.false_eq_true,ite_false,base,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq,abs_of_pos hL,hχ]
  congr 1
  ring

/-- Exact modulus-normalized amplitude of the genuine selected core, without a Q-power loss. -/
lemma amplitude_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T Δ : ℝ} (hT : 0≤T) (hΔ : 0≤Δ) (v : DyadicTailSummation.Index)
    (L : Fin 4 → ℝ) (hL : 0<L 3) :
    ‖AdmissibleShortRetainedHProfile.amplitude χ T Δ v L‖=
      ‖AdmissibleShortHFullFamily.coefficient q v‖*
        TriplePhaseStationaryDyadic.heightScale v.2*Δ*T/
          (Real.pi*(q:ℝ)^3*(L 3)^2) := by
  simp only [AdmissibleShortRetainedHProfile.amplitude,norm_mul,normalization_norm χ L hL,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (div_nonneg (mul_nonneg hΔ hT) Real.pi_pos.le)]
  unfold TriplePhaseStationaryDyadic.heightScale
  ring

/-- The physical center relates the original spatial volume to the true modulus q L_3. -/
lemma center_mul {q : ℕ} [NeZero q] (n : DyadicSeries.Scale)
    (L : Fin 4 → ℝ) (hL : 0<L 3) :
    center q n L*((q:ℝ)*L 3)=TriplePhaseStationaryDyadic.heightScale n := by
  unfold center AdmissibleShortHGaussianGeometry.height base
  exact div_mul_cancel₀ _ (mul_ne_zero (by exact_mod_cast NeZero.ne q) hL.ne')

end DirichletWeylBound.SelectedCoreAmplitude
