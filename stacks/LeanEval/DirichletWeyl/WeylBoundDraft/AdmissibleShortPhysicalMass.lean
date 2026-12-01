module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortHeightProfile

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortPhysicalMass
open Complex Real MeasureTheory Set ProductMellin PhysicalProfileDyadic HOctantPoisson
open AdmissibleShortPhysicalBranches

/-- Positive total dyadic weight at the original integer H sample. -/
def mass (S : Finset (Index 4))(z : GlobalHSeries.Index) : ℝ := ∑k∈S,weight k (HSeriesMellin.point z)

lemma nonneg (S : Finset (Index 4))(z : GlobalHSeries.Index) : 0≤mass S z :=
  Finset.sum_nonneg (fun k _=>weight_nonneg k _)

/-- Every selected subfamily has mass at most one on the genuine original cutoff box. -/
lemma le_one (K : ℕ){S : Finset (Index 4)}(hS : S⊆packets 4 K){N : Fin 4→ℕ}
    (hK : ∀i,4*((N i:ℝ)+1)≤(2:ℝ)^K){z : GlobalHSeries.Index}(hz : z∈PositiveFourReindex.box N) :
    mass S z≤1 := by
  have hi (i : Fin 4) : HSeriesMellin.point z i≤(N i:ℝ) := by
    have h := (PositiveFourReindex.mem_box N z).mp hz i
    have he : HSeriesMellin.point z i=((PositiveFourCutoff.coordinates z i).val:ℝ) := by fin_cases i <;> rfl
    rw [he]
    exact Nat.cast_le.mpr h
  have hs := sum_weight (fun i=>(by linarith [AdmissibleShortPhysicalActive.point_one_le z i] : 1/2≤HSeriesMellin.point z i))
    (fun i=>(by linarith [hi i,hK i] : 4*HSeriesMellin.point z i≤(2:ℝ)^K))
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun k _ _=>weight_nonneg k _)).trans hs.le

/-- Exact finite original Poisson family identity for any selected packet set. -/
lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(S : Finset (Index 4))(v : DyadicTailSummation.Index)(e : Signs) :
    (∑k∈S,AdmissibleShortPhysicalSpectrum.series χ b T Δ M v e k)=
      AdmissibleShortHFullFamily.coefficient q v*
        ∑z∈PositiveFourReindex.box (AdmissibleShortHFullFamily.cutoffs q T M),(mass S z:ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z)) := by
  simp_rw [AdmissibleShortSmallXSum.series_eq χ hχ]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp only [mass,Complex.ofReal_sum,Finset.sum_mul]

lemma small_argument {q : ℕ}[NeZero q](T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : mass (AdmissibleShortHeightProfile.small q T K v) z≠0) :
    NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ)<T/(16*Real.pi) := by
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hbound := (support_physicalX (q:=q) v hx).2
  have hcenter : physicalX q v k<T/(32*Real.pi) := (Finset.mem_filter.mp hk).2
  rw [AdmissibleShortSmallXSum.argument_eq]
  have he : 2*(T/(32*Real.pi))=T/(16*Real.pi) := by ring
  linarith

lemma large_argument {q : ℕ}[NeZero q](T : ℝ)(K : ℕ)(v : DyadicTailSummation.Index)(z : GlobalHSeries.Index)
    (hm : mass (AdmissibleShortHeightProfile.large q T K v) z≠0) :
    T/(64*Real.pi)≤NormalizedMinusEstimate.argumentScale v.2 ((q*z.2.2.val:ℕ):ℝ) := by
  obtain ⟨k,hk,hweight⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hx : HSeriesMellin.point z∈Function.support (packet (fun _=>1) k) := by
    simpa only [Function.mem_support,packet,mul_one,ne_eq,Complex.ofReal_eq_zero] using hweight
  have hbound := (support_physicalX (q:=q) v hx).1
  have hcenter : T/(32*Real.pi)≤physicalX q v k := le_of_not_gt (Finset.mem_filter.mp hk).2
  rw [AdmissibleShortSmallXSum.argument_eq]
  have he : T/(32*Real.pi)/2=T/(64*Real.pi) := by ring
  linarith

end DirichletWeylBound.AdmissibleShortPhysicalMass
