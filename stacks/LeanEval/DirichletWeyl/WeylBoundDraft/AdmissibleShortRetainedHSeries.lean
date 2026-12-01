module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortRetainedHArithmetic
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPlusReduction

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortRetainedHSeries
open Complex Real Set MeasureTheory ProductMellin HOctantPoisson PhysicalProfileDyadic

/-- Actual sampled H series of the literal retained continuous profile. -/
def series {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ) : ℂ :=
  ∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q false e)
    (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) z

lemma summable {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ) :
    Summable (fun z : GlobalHSeries.Index=>HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q false e)
      (AdmissibleShortRetainedHProfile.profile χ T Δ M v e k σ κ) z) := by
  apply summable_of_ne_finset_zero (s:=PositiveFourReindex.box
    (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)))
  intro z hz
  simp only [HSeriesMellin.weightedTerm,AdmissibleShortRetainedHProfile.profile,
    AdmissibleShortBroadPhysicalMass.cutoff_zero hz,mul_zero,Complex.ofReal_zero,zero_mul]

lemma series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(k : Index 4)(σ : ℝ)(κ : ℝ→ℂ) :
    series χ T Δ M v e k σ κ=AdmissibleShortHFullFamily.coefficient q v*
      ∑z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
        ((weight k (HSeriesMellin.point z)*BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M)
          (HSeriesMellin.point z):ℝ):ℂ)*
        AdmissibleShortRetainedHArithmetic.value χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ κ z.2.2 (octant e (HActualMellin.frequency z)) := by
  unfold series
  simp_rw [AdmissibleShortRetainedHArithmetic.sampled χ hχ]
  rw [tsum_eq_sum (s:=PositiveFourReindex.box
    (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)))
    (fun z hz=>by simp only [AdmissibleShortBroadPhysicalMass.cutoff_zero hz,mul_zero,Complex.ofReal_zero,zero_mul])]
  simp only [Finset.mul_sum,mul_assoc]

lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs)(S : Finset (Index 4))(σ : ℝ)(κ : ℝ→ℂ) :
    (∑k∈S,series χ T Δ M v e k σ κ)=AdmissibleShortHFullFamily.coefficient q v*
      ∑z∈PositiveFourReindex.box (AdmissibleShortBroadPhysicalMass.cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
        (AdmissibleShortBroadPhysicalMass.mass (AdmissibleShortHFullFamily.cutoffs q T M) S z:ℂ)*
        AdmissibleShortRetainedHArithmetic.value χ T Δ ((v.1+1:ℕ):ℝ) v.2 σ κ z.2.2 (octant e (HActualMellin.frequency z)) := by
  simp_rw [series_eq χ hχ]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [AdmissibleShortBroadPhysicalMass.mass,AdmissibleShortPhysicalMass.mass,
    Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The exact retained original broad family is the sum of the two genuine spatial-sign H profiles. -/
lemma retained_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive){T Δ : ℝ}
    (hΔ : 1≤Δ)(hDT : Δ≤T)(M K : ℕ) :
    AdmissibleShortBroadSpatialComplement.retained χ T Δ M K=
      ∑v∈AdmissibleShortDyadicWindow.good ((q:ℝ)*T),∑e : Signs,
        ∑k∈AdmissibleShortHeightProfile.large q T K v,
          (series χ T Δ M v e k 1 (fun _=>1)+series χ T Δ M v e k (-1) (fun _=>1)) := by
  simp_rw [Finset.sum_add_distrib,sum_series_eq χ hχ]
  unfold AdmissibleShortBroadSpatialComplement.retained AdmissibleShortBroadPhysicalMassBound.family
  simp only [←mul_add,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  rw [AdmissibleShortRetainedHArithmetic.value_one χ hΔ hDT (by positivity)]

end DirichletWeylBound.AdmissibleShortRetainedHSeries
