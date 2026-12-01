module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadFrequencyBoundary
public import LeanEval.DirichletWeyl.WeylBoundDraft.FinitePositiveOctants

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
namespace DirichletWeylBound.AdmissibleShortBroadHFrequency
open HOctantPoisson GlobalHSeries AdmissibleShortHFullFamily

def upper (q : ℕ) (T : ℝ) (M : ℕ) : Fin 4→ℕ :=
  ![2*(frequencyCutoff q T M+1),2*(frequencyCutoff q T M+1),
    2*(frequencyCutoff q T M+1),2*(modulusCutoff q T M+1)]

lemma sample_support (q : ℕ)(T : ℝ)(M : ℕ)(e : Signs)(z : Index)
    (hz : BroadFrequencyMask.mask q T M (z.2.2.val:ℝ) (octant e (HActualMellin.frequency z))≠0) :
    z∈PositiveFourReindex.box (upper q T M) := by
  have hf := FrequencyLatticeTail.mem_box.mp (BroadFrequencyMask.frequency_support q T M _ hz)
  have hr := BroadFrequencyMask.modulus_real_support q T M hz
  simp only [octant,AdmissibleShortBroadHBoundary.abs_signed,HActualMellin.frequency] at hf
  apply (PositiveFourReindex.mem_box _ _).mpr
  intro i
  fin_cases i
  · have h := hf 0;exact_mod_cast h
  · have h := hf 1;exact_mod_cast h
  · have h := hf 2;exact_mod_cast h
  · exact_mod_cast hr

lemma series_finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index)(e : Signs) :
    (∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z)=coefficient q v*
        ∑z∈PositiveFourReindex.box (upper q T M),
          (BroadFrequencyMask.mask q T M (z.2.2.val:ℝ) (octant e (HActualMellin.frequency z)):ℂ)*
            AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
              (octant e (HActualMellin.frequency z)) := by
  rw [tsum_eq_sum (s:=PositiveFourReindex.box (upper q T M))]
  · simp_rw [AdmissibleShortBroadHBoundary.sampled_frequency χ hχ]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  · intro z hz
    have he : BroadFrequencyMask.mask q T M (z.2.2.val:ℝ) (octant e (HActualMellin.frequency z))=0 := by
      by_contra hn
      exact hz (sample_support q T M e z hn)
    rw [AdmissibleShortBroadHBoundary.sampled_frequency χ hχ,he,Complex.ofReal_zero,mul_zero,zero_mul]

/-- All eight genuine H frequency-boundary profiles equal the original finite masked Poisson block. -/
lemma sum_series_finite {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index) :
    (∑e : Signs,∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z)=coefficient q v*
        ∑r∈PositiveFourReindex.initial (2*(modulusCutoff q T M+1)),
          ∑m∈FrequencyLatticeTail.box ((2*(frequencyCutoff q T M+1):ℕ):ℝ),
            (BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
              AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m := by
  classical
  simp_rw [series_finite χ hχ,upper,FinitePositiveOctants.box_reindex,
    PositiveFourReindex.frequency_equivalence]
  rw [←Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  let f : Frequency→ℂ := fun m=>(BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
    AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m
  have hz (m : Frequency) : zeroPart f m=0 := by
    unfold zeroPart
    split_ifs with hm
    · rfl
    · push Not at hm
      obtain ⟨i,hi⟩ := hm
      simp only [f,BroadFrequencyMask.zero_of_zero q T M _ hi,Complex.ofReal_zero,zero_mul]
  have he := FinitePositiveOctants.sum_eq_zero_add_octants (2*(frequencyCutoff q T M+1)) f
  simpa only [hz,Finset.sum_const_zero,zero_add] using he.symm

lemma frequency_tsum_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(r : ℕ+) :
    (∑'m : Frequency,(BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m)=
    ∑m∈FrequencyLatticeTail.box ((2*(frequencyCutoff q T M+1):ℕ):ℝ),
      (BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
        AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m := by
  apply tsum_eq_sum
  intro m hm
  have hz : BroadFrequencyMask.mask q T M (r.val:ℝ) m=0 := by
    by_contra hn
    apply hm
    convert BroadFrequencyMask.frequency_support q T M _ hn using 1
    push_cast
    rfl
  simp only [hz,Complex.ofReal_zero,zero_mul]

/-- The same identity on all positive moduli; compact cutoff support justifies every reindex. -/
lemma sum_series_tsum {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(v : DyadicTailSummation.Index) :
    (∑e : Signs,∑'z : Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z)=
      ∑'r : ℕ,AdmissibleShortBroadFrequencyBoundary.block χ T Δ M b r v := by
  rw [sum_series_finite χ hχ]
  have he := AdmissibleShortAssembly.positiveEquiv.tsum_eq (fun r : ℕ+=>coefficient q v*
    ∑'m : Frequency,(BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
      AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m)
  change (∑'r : ℕ,AdmissibleShortBroadFrequencyBoundary.block χ T Δ M b r v)=_ at he
  rw [he,tsum_mul_left,tsum_eq_sum (s:=PositiveFourReindex.initial (2*(modulusCutoff q T M+1)))]
  · simp_rw [frequency_tsum_eq]
  · intro r hr
    have hfun : (fun m : Frequency=>(BroadFrequencyMask.mask q T M (r.val:ℝ) m:ℂ)*
        AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b r m)=fun _=>0 := by
      funext m
      have hz : BroadFrequencyMask.mask q T M (r.val:ℝ) m=0 := by
        by_contra hn
        apply hr
        apply (PositiveFourReindex.mem_initial _ _).mpr
        exact_mod_cast BroadFrequencyMask.modulus_real_support q T M hn
      simp only [hz,Complex.ofReal_zero,zero_mul]
    rw [hfun,tsum_zero]

end DirichletWeylBound.AdmissibleShortBroadHFrequency
