module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHBoundary

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.AdmissibleShortBroadHSeries
open HOctantPoisson ProductMellin AdmissibleShortBroadHProfile

/-- All sampled series with a cutoff dominated by the broad box are literally finitely supported. -/
lemma summable_withCutoff {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)
    (v : DyadicTailSummation.Index)(e : Signs)(N : Fin 4→ℕ)(ψ : Space 4→ℝ)
    (hψ : ∀x,0≤ψ x ∧ ψ x≤BroadFourCutoff.value N x) :
    Summable (fun z : GlobalHSeries.Index=>HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (withCutoff χ b T Δ v e ψ) z) := by
  apply summable_of_ne_finset_zero (s:=PositiveFourReindex.box (fun i=>2*(N i+1)))
  intro z hz
  have he : ψ (HSeriesMellin.point z)=0 := by
    by_contra hn
    have hb : BroadFourCutoff.value N (HSeriesMellin.point z)≠0 := by
      intro hb
      exact hn (le_antisymm (by simpa only [hb] using (hψ (HSeriesMellin.point z)).2) (hψ (HSeriesMellin.point z)).1)
    apply hz
    apply (PositiveFourReindex.mem_box _ _).mpr
    intro i
    have hi := (BroadFourCutoff.support N hb i).2
    have hp : HSeriesMellin.point z i=((PositiveFourCutoff.coordinates z i).val:ℝ) := by fin_cases i <;> rfl
    rw [hp] at hi
    change ((PositiveFourCutoff.coordinates z i).val : ℝ) ≤ 2 * ((N i : ℝ) + 1) at hi
    change (PositiveFourCutoff.coordinates z i).val≤2*(N i+1)
    exact_mod_cast hi
  simp only [HSeriesMellin.weightedTerm,withCutoff,AdmissibleShortHProfile.weight,
    he,Complex.ofReal_zero,zero_mul,mul_zero]

/-- Exact broad replacement of each original H series, before principal/nonprincipal projection. -/
theorem series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(e : Signs) :
    (∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z)=
    (∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (broad χ b T Δ M v e) z)-
    (∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z)-
    (∑'z : GlobalHSeries.Index,HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z) := by
  let N := AdmissibleShortHFullFamily.cutoffs q T M
  have hb := summable_withCutoff χ b T Δ v e N (BroadFourCutoff.value N)
    (fun x=>⟨BroadFourCutoff.nonneg N x,le_rfl⟩)
  have hf := summable_withCutoff χ b T Δ v e N (AdmissibleShortBroadHBoundary.frequencyCutoff N)
    (fun x=>⟨(AdmissibleShortBroadHBoundary.cutoff_nonneg N x).1,(AdmissibleShortBroadHBoundary.cutoff_le_broad N x).1⟩)
  have hm := summable_withCutoff χ b T Δ v e N (AdmissibleShortBroadHBoundary.modulusCutoff N)
    (fun x=>⟨(AdmissibleShortBroadHBoundary.cutoff_nonneg N x).2,(AdmissibleShortBroadHBoundary.cutoff_le_broad N x).2⟩)
  have he : (fun z : GlobalHSeries.Index=>HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortHFullFamily.profile χ b T Δ M v e) z)=fun z=>
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (broad χ b T Δ M v e) z-
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z-
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e) (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z := by
    funext z
    rw [AdmissibleShortBroadHBoundary.original_eq]
    simp only [HSeriesMellin.weightedTerm,Pi.sub_apply]
    ring
  rw [he]
  exact ((hb.sub hf).tsum_sub hm).trans (congrArg (fun z=>z-∑'z : GlobalHSeries.Index,
    HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
      (AdmissibleShortBroadHBoundary.modulus χ b T Δ M v e) z) (hb.tsum_sub hf))
end DirichletWeylBound.AdmissibleShortBroadHSeries
