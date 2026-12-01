module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPhysicalSpectrum
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortPhysicalMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortBroadPhysicalMass
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson

def cutoffs (N : Fin 4→ℕ) : Fin 4→ℕ := fun i=>2*(N i+1)

def mass (N : Fin 4→ℕ)(S : Finset (Index 4))(z : GlobalHSeries.Index) : ℝ :=
  BroadFourCutoff.value N (HSeriesMellin.point z)*AdmissibleShortPhysicalMass.mass S z

lemma nonneg (N : Fin 4→ℕ)(S : Finset (Index 4))(z : GlobalHSeries.Index) : 0≤mass N S z :=
  mul_nonneg (BroadFourCutoff.nonneg _ _) (AdmissibleShortPhysicalMass.nonneg _ _)

lemma cutoff_zero {N : Fin 4→ℕ}{z : GlobalHSeries.Index}(hz : z∉PositiveFourReindex.box (cutoffs N)) :
    BroadFourCutoff.value N (HSeriesMellin.point z)=0 := by
  by_contra hn
  apply hz
  apply (PositiveFourReindex.mem_box _ _).mpr
  intro i
  have hi := (BroadFourCutoff.support N hn i).2
  have hp : HSeriesMellin.point z i=((PositiveFourCutoff.coordinates z i).val:ℝ) := by fin_cases i <;> rfl
  rw [hp] at hi
  change ((PositiveFourCutoff.coordinates z i).val : ℝ) ≤ 2*((N i:ℝ)+1) at hi
  change (PositiveFourCutoff.coordinates z i).val≤2*(N i+1)
  exact_mod_cast hi

lemma le_one (K : ℕ){S : Finset (Index 4)}(hS : S⊆packets 4 K){N : Fin 4→ℕ}
    (hK : ∀i,4*(2*((N i:ℝ)+1))≤(2:ℝ)^K){z : GlobalHSeries.Index}
    (hz : z∈PositiveFourReindex.box (cutoffs N)) : mass N S z≤1 := by
  have hi (i : Fin 4) : HSeriesMellin.point z i≤2*((N i:ℝ)+1) := by
    have h := (PositiveFourReindex.mem_box _ z).mp hz i
    have hp : HSeriesMellin.point z i=((PositiveFourCutoff.coordinates z i).val:ℝ) := by fin_cases i <;> rfl
    rw [hp]
    change (PositiveFourCutoff.coordinates z i).val≤2*(N i+1) at h
    have hr : ((PositiveFourCutoff.coordinates z i).val:ℝ)≤((2*(N i+1):ℕ):ℝ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using hr
  have hs := sum_weight (fun i=>(by linarith [AdmissibleShortPhysicalActive.point_one_le z i] : 1/2≤HSeriesMellin.point z i))
    (fun i=>(by linarith [hi i,hK i] : 4*HSeriesMellin.point z i≤(2:ℝ)^K))
  have hm : AdmissibleShortPhysicalMass.mass S z≤1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _=>weight_nonneg k _)).trans hs.le
  exact (mul_le_mul_of_nonneg_right (BroadFourCutoff.le_one _ _) (AdmissibleShortPhysicalMass.nonneg _ _)).trans (by simpa using hm)

lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(S : Finset (Index 4))(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈S,AdmissibleShortBroadPhysicalSpectrum.series χ b T Δ M v e k)=
      AdmissibleShortHFullFamily.coefficient q v*
        ∑z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
          (mass (AdmissibleShortHFullFamily.cutoffs q T M) S z:ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z)) := by
  unfold AdmissibleShortBroadPhysicalSpectrum.series
  simp_rw [AdmissibleShortBroadPhysicalProfile.sampled_eq χ hχ]
  have ht (k : Index 4) : (∑'z : GlobalHSeries.Index,
      AdmissibleShortHFullFamily.coefficient q v*(weight k (HSeriesMellin.point z):ℂ)*
      (BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z)))=
    ∑z∈PositiveFourReindex.box (cutoffs (AdmissibleShortHFullFamily.cutoffs q T M)),
      AdmissibleShortHFullFamily.coefficient q v*(weight k (HSeriesMellin.point z):ℂ)*
      (BroadFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z)) := by
    apply tsum_eq_sum
    intro z hz
    simp only [cutoff_zero hz,Complex.ofReal_zero,mul_zero,zero_mul]
  simp_rw [ht]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [mass,AdmissibleShortPhysicalMass.mass,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma large_argument {q : ℕ}[NeZero q](T : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : mass (AdmissibleShortHFullFamily.cutoffs q T M) (AdmissibleShortHeightProfile.large q T K v) z≠0) :
    T/(64*Real.pi)≤NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) :=
  AdmissibleShortPhysicalMass.large_argument T K v z (fun he=>hm (by simp [mass,he]))

lemma small_argument {q : ℕ}[NeZero q](T : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : mass (AdmissibleShortHFullFamily.cutoffs q T M) (AdmissibleShortHeightProfile.small q T K v) z≠0) :
    NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)<T/(16*Real.pi) :=
  AdmissibleShortPhysicalMass.small_argument T K v z (fun he=>hm (by simp [mass,he]))

end DirichletWeylBound.AdmissibleShortBroadPhysicalMass
