module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHFrequency

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.AdmissibleShortBroadHFrequencyBound
open HOctantPoisson GlobalHSeries AdmissibleShortDyadicWindow AdmissibleShortFiniteRestriction

lemma summable_block {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(b : Bool)(T Δ : ℝ)(M : ℕ)
    (v : DyadicTailSummation.Index)(hT : 1≤T)(hQ : 2≤(q:ℝ)*T) :
    Summable (fun r : ℕ=>AdmissibleShortBroadFrequencyBoundary.block χ T Δ M b r v) := by
  apply summable_of_ne_finset_zero (s:=DyadicTailModuli.moduli q ((q:ℝ)*T) (modulusOrder M+2))
  intro r hr
  have hz (m : Frequency) : BroadFrequencyMask.mask q T M ((r+1:ℕ):ℝ) m=0 := by
    by_contra hn
    exact hr (BroadFrequencyMask.modulus_support hT hQ hn)
  simp only [AdmissibleShortBroadFrequencyBoundary.block,AdmissibleShortWeightedMaskedFrequency.block,
    hz,Complex.ofReal_zero,zero_mul,tsum_zero,mul_zero]

/-- Exact original finite family of eight H series equals the bounded full original frequency correction. -/
lemma sum_series_eq {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(hχ : χ.IsPrimitive)
    (b : Bool)(T Δ : ℝ)(M : ℕ)(hT : 1≤T)(hQ : 2≤(q:ℝ)*T) :
    (∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
      HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
        (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z)=
      ∑'r : ℕ,∑v∈good ((q:ℝ)*T),AdmissibleShortBroadFrequencyBoundary.block χ T Δ M b r v := by
  simp_rw [AdmissibleShortBroadHFrequency.sum_series_tsum χ hχ]
  exact (Summable.tsum_finsetSum (fun v _=>summable_block χ b T Δ M v hT hQ)).symm

/-- Actual H-profile boundary estimate, with no unproved Poisson-to-H reindexing premise. -/
theorem exists_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive→∀T Δ : ℝ,
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ∀b : Bool,
      ‖∑v∈good ((q:ℝ)*T),∑e : Signs,∑'z : Index,
        HSeriesMellin.weightedTerm χ (AdmissibleShortHProfile.twist q b e)
          (AdmissibleShortBroadHBoundary.frequency χ b T Δ M v e) z‖≤
        C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadFrequencyBoundary.exists_tsum_bound M
  refine ⟨C,hC,?_⟩
  intro q _ χ hχ T Δ hΔ hDT hQ b
  rw [sum_series_eq χ hχ b T Δ M (by nlinarith : 1≤T) hQ]
  exact hb q χ T Δ hΔ hDT hQ b
end DirichletWeylBound.AdmissibleShortBroadHFrequencyBound
