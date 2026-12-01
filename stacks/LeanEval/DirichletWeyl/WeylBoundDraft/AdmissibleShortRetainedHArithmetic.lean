module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHValueArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadSpatialComplement

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHArithmetic
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson DyadicRescale
open AdmissibleShortHGaussianGeometry

lemma frequency_point (e : Signs)(z : GlobalHSeries.Index) :
    AdmissibleShortHGaussianGeometry.frequency e (HSeriesMellin.point z)=
      (fun i=>(octant e (HActualMellin.frequency z) i:ℝ)) := by
  funext i
  cases he : e i <;> fin_cases i <;>
    simp [AdmissibleShortHGaussianGeometry.frequency,HActualMellin.realSigns,SignedPoissonMellin.sign,
      HSeriesMellin.point,HActualMellin.frequency,octant,signed]

def value {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ d : ℝ)(n : DyadicSeries.Scale)
    (σ : ℝ)(κ : ℝ→ℂ)(r : ℕ+)(m : Frequency) : ℂ :=
  letI : NeZero r.val := ⟨r.ne_zero⟩
  (AdmissibleShortDyadicPoisson.dualCoefficient (r:=r.val) χ false m*
    ((Real.sqrt (NormalizedMinusEstimate.volumeScale n):ℂ)*((Δ*T/Real.pi:ℝ):ℂ)*
      ∫w : ℝ,κ w*AdmissibleShortSpatialComplementIdentity.retained χ T Δ (firstScale q n)
        (secondScale q d n) σ (NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ))
        (fun i=>(m i:ℝ)*DyadicPoisson.scales n i/((q*r.val:ℕ):ℝ)) w))/((q*r.val:ℕ):ℂ)

/-- The newly defined continuous retained profile samples to the original complete coefficient. -/
lemma sampled {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(T Δ : ℝ)
    (M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : PhysicalProfileDyadic.Index 4)(σ : ℝ)(κ : ℝ→ℂ)
    (z : GlobalHSeries.Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q false e)
      (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) z=
      AdmissibleShortHFullFamily.coefficient q v*
      ((PhysicalProfileDyadic.weight k (HSeriesMellin.point z)*
        BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ)*
      value χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ κ z.2.2 (octant e (HActualMellin.frequency z)) := by
  let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
  let V : ℂ := (Real.sqrt (NormalizedMinusEstimate.volumeScale v.2):ℂ)*((Δ*T/Real.pi:ℝ):ℂ)*
    ∫w : ℝ,κ w*AdmissibleShortSpatialComplementIdentity.retained χ T Δ (firstScale q v.2)
      (secondScale q ((v.1+1:ℕ):ℝ) v.2) σ (height q v.2 (HSeriesMellin.point z))
      (fun i=>AdmissibleShortHGaussianGeometry.frequency e (HSeriesMellin.point z) i*
        DyadicPoisson.scales v.2 i/((q:ℝ)*HSeriesMellin.point z 3)) w
  have h := AdmissibleShortHValueArithmetic.sampled_value χ hχ false e z V
  have he : (AdmissibleShortDyadicPoisson.dualCoefficient (r:=z.2.2.val) χ false
      (octant e (HActualMellin.frequency z))*V)/((q*z.2.2.val:ℕ):ℂ)=
      value χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ κ z.2.2 (octant e (HActualMellin.frequency z)) := by
    unfold V value height
    rw [frequency_point,HActualMellin.modulus_point]
    rfl
  rw [he] at h
  unfold HSeriesMellin.weightedTerm AdmissibleShortRetainedHProfile.profile
  dsimp only [V] at h
  linear_combination (AdmissibleShortHFullFamily.coefficient q v*
    ((PhysicalProfileDyadic.weight k (HSeriesMellin.point z)*
      BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℝ):ℂ))*h

/-- Summing the two original spatial cosine signs gives the original retained Poisson value. -/
lemma value_one {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q){T Δ d : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(hd : 0<d)(n : DyadicSeries.Scale)(r : ℕ+)(m : Frequency) :
    value χ T Δ d n 1 (fun _=>1) r m+value χ T Δ d n (-1) (fun _=>1) r m=
      AdmissibleShortBroadSpatialComplement.retainedPositive χ T Δ d n r m := by
  let : NeZero r.val := ⟨r.ne_zero⟩
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have hc : (0:ℝ)<(q*r.val:ℕ) := by exact_mod_cast NeZero.pos (q*r.val)
  have hY₁ : 0<firstScale q n := div_pos (DyadicPoisson.scales_pos _ _) hq
  have hY₂ : 0<secondScale q d n :=
    div_pos (mul_pos (mul_pos (sq_pos_of_pos hd) (DyadicPoisson.scales_pos _ _))
      (DyadicPoisson.scales_pos _ _)) (sq_pos_of_pos hq)
  have hX : 0<NormalizedMinusEstimate.argumentScale n ((q*r.val:ℕ):ℝ) :=
    div_pos (Real.sqrt_pos.mpr (NormalizedMinusEstimate.volumeScale_pos n)) hc
  have hi := AdmissibleShortSpatialComplementIdentity.integrable_retained χ hΔ hDT hY₁ hY₂ hX
  unfold value AdmissibleShortBroadSpatialComplement.retainedPositive
    AdmissibleShortSpatialComplementPhysical.retainedTerm AdmissibleShortSpatialComplementPhysical.retainedFourier
    AdmissibleShortSpatialComplementIdentity.unitRetained
  simp only [one_mul]
  rw [integral_add (hi 1 _) (hi (-1) _)]
  push_cast
  ring

end DirichletWeylBound.AdmissibleShortRetainedHArithmetic
