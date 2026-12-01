module

public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryRemainderArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.StationaryModulusProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.HActualMellin

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.StationarySampling
open Complex Real MeasureTheory Set ProductMellin RescaledFourierProfile HOctantPoisson
open scoped ContDiff

/-- The literal complete arithmetic factor, external 1/c, and phase-restored profile. -/
def term {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (e : Signs)
    (C : ℝ) (M : Fin 3 → ℝ) (F : FourSpace → ℂ) (v : GlobalHSeries.Index) : ℂ :=
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  StationaryRemainderArithmetic.factor (r := v.2.2.val) χ (octant e (HActualMellin.frequency v))*
    MellinScaling.dilate (physicalScales q M C) F (HSeriesMellin.point v)*
    SignedPoissonMellin.phase (-1) ((q*v.2.2.val:ℕ):ℝ) e (SignedPoissonMellin.point (HActualMellin.frequency v))

theorem phases_cancel (q : ℕ) (e : Signs) (v : GlobalHSeries.Index) :
    SignedPoissonMellin.phase 1 ((q*v.2.2.val:ℕ):ℝ) e (SignedPoissonMellin.point (HActualMellin.frequency v))*
    SignedPoissonMellin.phase (-1) ((q*v.2.2.val:ℕ):ℝ) e (SignedPoissonMellin.point (HActualMellin.frequency v))=1 := by
  simp only [SignedPoissonMellin.phase,one_mul,neg_mul,neg_div,
    ofReal_neg,mul_neg,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]

/-- The exact physical sampling identity: all complete arithmetic, phase and modulus factors agree. -/
theorem term_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (e : Signs) {C : ℝ} (hC : C ≠ 0) (M : Fin 3 → ℝ)
    {F : FourSpace → ℂ} (hs : Function.support F ⊆ FourierProfileGeometry.box) (v : GlobalHSeries.Index) :
    term χ e C M F v = χ (-1)/((q:ℂ)*(C:ℂ)^2)*
      HSeriesMellin.weightedTerm χ (signProduct q e)
        (MellinScaling.dilate (physicalScales q M C) (StationaryModulusProfile.weight F)) v := by
  let : NeZero v.2.2.val := ⟨Nat.ne_of_gt v.2.2.property⟩
  have hphysical := StationaryModulusProfile.physical_weight (q := q) M hC hs (HSeriesMellin.point v)
  rw [HActualMellin.modulus_point] at hphysical
  have hq : (q:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hCc : (C:ℂ) ≠ 0 := ofReal_ne_zero.mpr hC
  have hc : ((q*v.2.2.val:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (NeZero.ne _))
  push_cast at hphysical
  rw [term,StationaryRemainderArithmetic.factor_octant χ hχ,
    ← SignedPoissonMellin.phase_plus_point]
  change (χ (-1)*HSeriesMellin.coefficient χ (signProduct q e) v*
    SignedPoissonMellin.phase 1 _ e _/((q:ℂ)*((q*v.2.2.val:ℕ):ℂ)^2))*
      MellinScaling.dilate (physicalScales q M C) F (HSeriesMellin.point v)*
      SignedPoissonMellin.phase (-1) _ e _ = _
  calc
    _ = (χ (-1)*HSeriesMellin.coefficient χ (signProduct q e) v)*
        (MellinScaling.dilate (physicalScales q M C) F (HSeriesMellin.point v)/((q*v.2.2.val:ℕ):ℂ)^2)/(q:ℂ)*
        (SignedPoissonMellin.phase 1 _ e _*SignedPoissonMellin.phase (-1) _ e _) := by ring
    _ = _ := by
      rw [phases_cancel, mul_one,Nat.cast_mul,← hphysical]
      unfold HSeriesMellin.weightedTerm
      ring

theorem sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (e : Signs) {C : ℝ} (hC : C ≠ 0) (M : Fin 3 → ℝ)
    {F : FourSpace → ℂ} (hs : Function.support F ⊆ FourierProfileGeometry.box) :
    (∑' v, term χ e C M F v) = χ (-1)/((q:ℂ)*(C:ℂ)^2)*
      ∑' v, HSeriesMellin.weightedTerm χ (signProduct q e)
        (MellinScaling.dilate (physicalScales q M C) (StationaryModulusProfile.weight F)) v := by
  simp_rw [term_eq χ hχ e hC M hs]
  exact tsum_mul_left

theorem norm_sum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (e : Signs) {C : ℝ} (hC : C ≠ 0) (M : Fin 3 → ℝ)
    {F : FourSpace → ℂ} (hs : Function.support F ⊆ FourierProfileGeometry.box) :
    ‖∑' v, term χ e C M F v‖ ≤
      ‖∑' v, HSeriesMellin.weightedTerm χ (signProduct q e)
        (MellinScaling.dilate (physicalScales q M C) (StationaryModulusProfile.weight F)) v‖/((q:ℝ)*C^2) := by
  rw [sum_eq χ hχ e hC M hs,norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ (1/((q:ℝ)*C^2))*‖∑' v, HSeriesMellin.weightedTerm χ (signProduct q e)
        (MellinScaling.dilate (physicalScales q M C) (StationaryModulusProfile.weight F)) v‖ := by
      gcongr
      exact χ.norm_le_one _
    _ = _ := by ring

/-- The physical lattice sum converges absolutely; the bound does not use a default nonsummable tsum. -/
theorem summable_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (e : Signs) {C : ℝ} (hC : 0 < C) (M : Fin 3 → ℝ) (hM : ∀ i, 0 < M i)
    {F : FourSpace → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : Function.support F ⊆ FourierProfileGeometry.box) :
    Summable (fun v => ‖term χ e C M F v‖) := by
  have hV : ∀ i, 0 < physicalScales q M C i := physicalScales_pos hM hC
  have hsum := HSeriesMellin.summable_norm_weightedTerm χ (signProduct q e)
    (MellinScaling.contDiff_dilate _ (StationaryModulusProfile.contDiff_weight hF))
    (fun i => mul_pos (hV i) (by norm_num : (0:ℝ)<1/2))
    (MellinScaling.support_dilate _ hV (StationaryModulusProfile.support_weight hs))
    (fun _ => 2) (fun _ => by norm_num)
  simp_rw [term_eq χ hχ e hC.ne' M hs,norm_mul]
  exact hsum.mul_left _

end DirichletWeylBound.StationarySampling
