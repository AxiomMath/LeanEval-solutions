module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadModulusZero
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePositiveOctants

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.AdmissibleShortBroadHModulus
open HOctantPoisson GlobalHSeries AdmissibleShortHFullFamily

def upper (q : ℕ) (T : ℝ) (M : ℕ) : Fin 4→ℕ :=
  ![frequencyCutoff q T M,frequencyCutoff q T M,frequencyCutoff q T M,2*(modulusCutoff q T M+1)]

def nonzeroSelector (m : Frequency) : ℂ := if ∀i,m i≠0 then 1 else 0

lemma norm_nonzeroSelector (m : Frequency) : ‖nonzeroSelector m‖≤1 := by
  unfold nonzeroSelector
  split_ifs <;> simp

lemma selector_octant (e : Signs)(n : PositiveFrequency) : nonzeroSelector (octant e n)=1 :=
  ite_eq_left (fun i=>signed_ne_zero (e i) (n i))

lemma frequency_sample (q : ℕ)(T : ℝ)(M : ℕ)(z : Index) :
    BroadFourCutoffBoundary.frequencyOriginal (cutoffs q T M) (HSeriesMellin.point z)=
      if ∀i,(HActualMellin.frequency z i).val≤frequencyCutoff q T M then 1 else 0 := by
  have he (i : Fin 3) : HSeriesMellin.point z i.castSucc=(HActualMellin.frequency z i:ℝ) := by fin_cases i <;> rfl
  have hn (i : Fin 3) : cutoffs q T M i.castSucc=frequencyCutoff q T M := by fin_cases i <;> rfl
  unfold BroadFourCutoffBoundary.frequencyOriginal
  simp_rw [he,hn,PositiveIntegerCutoff.sample]
  split_ifs with h
  · exact Finset.prod_eq_one (fun i _=>ite_eq_left (h i))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right (not_le.mpr hi))

lemma sampled {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs)(z : Index) :
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z=
      if ∀i,(HActualMellin.frequency z i).val≤frequencyCutoff q T M then
        coefficient q v*(BroadIntegerCutoff.error (modulusCutoff q T M) (z.2.2.val:ℝ):ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
            (octant e (HActualMellin.frequency z)) else 0 := by
  rw [AdmissibleShortBroadHBoundary.modulus,AdmissibleShortBroadHProfile.sampled_withCutoff χ hχ]
  unfold AdmissibleShortBroadHBoundary.modulusCutoff
  rw [frequency_sample]
  split_ifs
  · simp only [one_mul]
    rfl
  · simp only [zero_mul,Complex.ofReal_zero,mul_zero]

lemma series_finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z)=coefficient q v*
      ∑z∈PositiveFourReindex.box (upper q T M),
        (BroadIntegerCutoff.error (modulusCutoff q T M) (z.2.2.val:ℝ):ℂ)*
          AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
            (octant e (HActualMellin.frequency z)) := by
  classical
  rw [tsum_eq_sum (s:=PositiveFourReindex.box (upper q T M)),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro z hz
    have hf : ∀i,(HActualMellin.frequency z i).val≤frequencyCutoff q T M := by
      intro i
      have h := (PositiveFourReindex.mem_box _ _).mp hz i.castSucc
      fin_cases i <;> exact h
    rw [sampled χ hχ,ite_eq_left hf]
    ring
  · intro z hz
    rw [sampled χ hχ]
    split_ifs with hf
    · have he : BroadIntegerCutoff.error (modulusCutoff q T M) (z.2.2.val:ℝ)=0 := by
        by_contra hn
        have hr := (BroadFourCutoffBoundary.modulus_error_support hn).2
        apply hz
        apply (PositiveFourReindex.mem_box _ _).mpr
        intro i
        fin_cases i
        · exact hf 0
        · exact hf 1
        · exact hf 2
        · exact_mod_cast hr
      simp only [he,Complex.ofReal_zero,mul_zero,zero_mul]
    · rfl

/-- Exact finite H modulus boundary, retaining the nonzero selector inside the full Fourier cube. -/
lemma sum_series_finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index) :
    (∑e : Signs,∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z)=coefficient q v*
      ∑r∈PositiveFourReindex.initial (2*(modulusCutoff q T M+1)),
        (BroadIntegerCutoff.error (modulusCutoff q T M) (r.val:ℝ):ℂ)*
          ∑m∈FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ),nonzeroSelector m*
            AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m := by
  classical
  simp_rw [series_finite χ hχ,upper,FinitePositiveOctants.box_reindex,
    PositiveFourReindex.frequency_equivalence]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [←Finset.mul_sum]
  congr 1
  let f : Frequency→ℂ := fun m=>nonzeroSelector m*
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m
  have hz (m : Frequency) : zeroPart f m=0 := by
    unfold zeroPart f nonzeroSelector
    split_ifs <;> simp
  have he := FinitePositiveOctants.sum_eq_zero_add_octants (frequencyCutoff q T M) f
  simpa only [hz,Finset.sum_const_zero,zero_add,f,selector_octant,one_mul] using he.symm

/-- Exact original full-modulus formula with every zero stratum explicitly removed by a selector. -/
lemma sum_series_tsum {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(hQ : 0≤(q:ℝ)*T) :
    (∑e : Signs,∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z)=
      ∑'r : ℕ,(AdmissibleShortBroadModulusBoundary.mask q T M r:ℂ)*coefficient q v*
        ∑m∈FrequencyLatticeTail.box (((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.frequencyExponent M:ℝ)),
          nonzeroSelector m*AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m := by
  rw [sum_series_finite χ hχ,RealPoissonPrefix.frequency_box_floor (Real.rpow_nonneg hQ _)]
  have he := AdmissibleShortAssembly.positiveEquiv.tsum_eq (fun r : ℕ+=>
    (BroadIntegerCutoff.error (modulusCutoff q T M) (r.val:ℝ):ℂ)*coefficient q v*
      ∑m∈FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ),nonzeroSelector m*
        AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m)
  change (∑'r : ℕ,(AdmissibleShortBroadModulusBoundary.mask q T M r:ℂ)*coefficient q v*
      ∑m∈FrequencyLatticeTail.box (frequencyCutoff q T M:ℝ),nonzeroSelector m*
        AdmissibleShortDyadicPoisson.term (r:=r+1) χ T Δ ((v.1+1:ℕ):ℝ) v.2 b m)=_ at he
  simp only [frequencyCutoff] at he ⊢
  rw [he,tsum_eq_sum (s:=PositiveFourReindex.initial (2*(modulusCutoff q T M+1))),Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro r _
    ring
  · intro r hr
    have hz : BroadIntegerCutoff.error (modulusCutoff q T M) (r.val:ℝ)=0 := by
      by_contra hn
      apply hr
      apply (PositiveFourReindex.mem_initial _ _).mpr
      exact_mod_cast (BroadFourCutoffBoundary.modulus_error_support hn).2
    simp only [hz,Complex.ofReal_zero,zero_mul]
end DirichletWeylBound.AdmissibleShortBroadHModulus
