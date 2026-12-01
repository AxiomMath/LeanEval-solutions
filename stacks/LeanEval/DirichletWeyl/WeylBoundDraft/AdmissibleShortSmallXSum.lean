module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXProfile
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSmallXTerm
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortOuterMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSmallXSum
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

/-- Exact positive partition mass of the small-X packets at an original lattice point. -/
def mass (q K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index) : ℝ :=
  ∑k∈AdmissibleShortSmallXProfile.small q K v,weight k (HSeriesMellin.point z)

lemma mass_nonneg (q K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index) : 0≤mass q K v z :=
  Finset.sum_nonneg (fun k _=>weight_nonneg k _)

lemma mass_le_one (q K : ℕ)(v : DyadicTailSummation.Index){N : Fin 4→ℕ}
    (hK : ∀i,4*((N i:ℝ)+1)≤(2:ℝ)^K){z : GlobalHSeries.Index}(hz : z∈PositiveFourReindex.box N) :
    mass q K v z≤1 := by
  have hi (i : Fin 4) : HSeriesMellin.point z i≤(N i:ℝ) := by
    have h := (PositiveFourReindex.mem_box N z).mp hz i
    have he : HSeriesMellin.point z i=((PositiveFourCutoff.coordinates z i).val:ℝ) := by fin_cases i <;> rfl
    rw [he]
    exact Nat.cast_le.mpr h
  have hs := sum_weight (fun i=>(by linarith [AdmissibleShortPhysicalActive.point_one_le z i] : 1/2≤HSeriesMellin.point z i))
    (fun i=>(by linarith [hi i,hK i] : 4*HSeriesMellin.point z i≤(2:ℝ)^K))
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun k _ _=>weight_nonneg k _)).trans
  exact hs.le

lemma argument_eq (q : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index) :
    NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)=numerator v/((q:ℝ)*HSeriesMellin.point z 3) := by
  simp only [NormalizedMinusEstimate.argumentScale,numerator,Fin.prod_univ_three,NormalizedMinusEstimate.volumeScale,Nat.cast_mul]
  rfl

lemma small_argument {q : ℕ}[NeZero q](K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : mass q K v z≠0) : NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)<4 := by
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hbound := (support_physicalX (q:=q) v hx).2
  have hcenter : physicalX q v k<2 := (Finset.mem_filter.mp hk).2
  rw [argument_eq]
  linarith

/-- Literal H constituent as the original finite Poisson sum with its unchanged coefficient. -/
lemma series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(k : Index 4) :
    AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k=AdmissibleShortHFullFamily.coefficient q v*
      ∑z∈PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M),
        (weight k (HSeriesMellin.point z):ℂ)*AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
          (octant e (HActualMellin.frequency z)) := by
  unfold AdmissibleShortPhysicalSpectrum.series
  simp_rw [AdmissibleShortPhysicalProfile.sampled_eq χ hχ b T Δ M v e k]
  simp_rw [show ∀z : GlobalHSeries.Index,
    AdmissibleShortHFullFamily.coefficient q v*(weight k (HSeriesMellin.point z):ℂ)*
      (PositiveFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z))=
    AdmissibleShortHFullFamily.coefficient q v*((PositiveFourCutoff.value (AdmissibleShortHFullFamily.cutoffs q T M) (HSeriesMellin.point z):ℂ)*
      ((weight k (HSeriesMellin.point z):ℂ)*AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
        (octant e (HActualMellin.frequency z)))) from fun z=>by ring]
  rw [tsum_mul_left,PositiveFourReindex.tsum_cutoff]

/-- Positive dyadic weights combine before taking norms; no packet-count loss occurs. -/
lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈AdmissibleShortSmallXProfile.small q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)=
      AdmissibleShortHFullFamily.coefficient q v*
        ∑z∈PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M),(mass q K v z:ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z)) := by
  simp_rw [series_eq χ hχ]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [mass,Complex.ofReal_sum,Finset.sum_mul]

/-- Genuine original H small-X contribution; only the explicit finite lattice cardinality remains. -/
theorem exists_octant_bound (δ B : ℝ)(hδ : 0<δ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive →
    ∀(b : Bool)(T Δ : ℝ)(M K : ℕ)(v : DyadicTailSummation.Index)(e : Signs),
      64*Real.pi≤T → T^δ≤Δ → Δ^2≤T →
      (∀i,4*((AdmissibleShortHFullFamily.cutoffs q T M i:ℝ)+1)≤(2:ℝ)^K) →
      ‖∑k∈AdmissibleShortSmallXProfile.small q K v,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k‖≤
        ‖AdmissibleShortHFullFamily.coefficient q v‖*
          ((PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M)).card:ℝ)*
            (C*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)*T^(-B)) := by
  obtain ⟨C,hC,hc⟩ := AdmissibleShortSmallXTerm.exists_term_bound δ B hδ
  refine ⟨C,hC,?_⟩
  intro q iq χ hχ b T Δ M K v e hT hΔ hDT hK
  have hT0 : 0<T := by nlinarith [Real.pi_pos]
  rw [sum_series_eq χ hχ,norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑z∈PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M),
        C*Real.sqrt (NormalizedMinusEstimate.volumeScale v.2)*T^(-B) := by
      apply Finset.sum_le_sum
      intro z hz
      by_cases hm : mass q K v z=0
      · simp only [hm,Complex.ofReal_zero,zero_mul,norm_zero];positivity
      · let : NeZero z.2.2.val := ⟨z.2.2.ne_zero⟩
        have hb := hc q z.2.2.val χ b T Δ ((v.1+1:ℕ):ℝ) v.2 hT hΔ hDT (by positivity)
          (small_argument K v z hm) (octant e (HActualMellin.frequency z))
        change ‖AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
          (octant e (HActualMellin.frequency z))‖≤_ at hb
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg q K v z)]
        exact (mul_le_mul_of_nonneg_left hb (mass_nonneg q K v z)).trans
          (mul_le_of_le_one_left (by positivity) (mass_le_one q K v hK hz))
    _ = _ := by simp

end DirichletWeylBound.AdmissibleShortSmallXSum
