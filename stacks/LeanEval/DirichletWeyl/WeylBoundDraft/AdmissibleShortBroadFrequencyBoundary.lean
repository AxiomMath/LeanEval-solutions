module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortWeightedMaskedFrequency
public import LeanEval.DirichletWeyl.WeylBoundDraft.BroadFrequencyMask

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real
namespace DirichletWeylBound.AdmissibleShortBroadFrequencyBoundary
open AdmissibleShortFiniteRestriction AdmissibleShortDyadicWindow DyadicTailModuli

/-- Actual original weighted frequency-boundary block, before projection. -/
def block {q : ℕ}[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ)(M : ℕ)(b : Bool)
    (r : ℕ)(v : DyadicTailSummation.Index) : ℂ :=
  AdmissibleShortWeightedMaskedFrequency.block (r:=r+1) χ T Δ b v
    (fun m=>(BroadFrequencyMask.mask q T M ((r+1:ℕ):ℝ) m:ℂ))

/-- The literal broad cutoff frequency correction is negligible with an honest fixed loss182. -/
theorem exists_finite_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀b : Bool,‖∑r∈moduli q ((q:ℝ)*T) (modulusOrder M+2),∑v∈good ((q:ℝ)*T),block χ T Δ M b r v‖≤
        C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  have hL : 0≤modulusOrder M+2 := by
    unfold modulusOrder ShortModulusScalar.cutoffExponent
    positivity
  obtain ⟨C,hC,hb⟩ := AdmissibleShortWeightedMaskedFrequency.exists_bound ((M:ℝ)-182) (modulusOrder M+2)
    hL (frequencyExponent M) (AdmissibleShortWeightedFrequency.broad_order M)
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  have h := hb q χ T Δ hΔ hDT hQ b
    (fun r _v m=>(BroadFrequencyMask.mask q T M ((r+1:ℕ):ℝ) m:ℂ))
    (fun r _v m=>BroadFrequencyMask.norm_le_one q T M ((r+1:ℕ):ℝ) m)
    (fun r _v m hm=>by rw [BroadFrequencyMask.zero_in_box q T M ((r+1:ℕ):ℝ) hm,Complex.ofReal_zero])
  simpa only [block,neg_sub] using h

/-- The same original frequency boundary summed over every complementary modulus. -/
theorem exists_tsum_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q)(T Δ : ℝ),1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ∀b : Bool,‖∑'r : ℕ,∑v∈good ((q:ℝ)*T),block χ T Δ M b r v‖≤C*((q:ℝ)*T)^(182-(M:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := exists_finite_bound M
  refine ⟨C,hC,?_⟩
  intro q _ χ T Δ hΔ hDT hQ b
  rw [tsum_eq_sum (s:=moduli q ((q:ℝ)*T) (modulusOrder M+2))]
  · exact hb q χ T Δ hΔ hDT hQ b
  · intro r hr
    have hz (m : Fin 3→ℤ) : BroadFrequencyMask.mask q T M ((r+1:ℕ):ℝ) m=0 := by
      by_contra hm
      exact hr (BroadFrequencyMask.modulus_support (by nlinarith : 1≤T) hQ hm)
    simp only [block,AdmissibleShortWeightedMaskedFrequency.block,hz,Complex.ofReal_zero,zero_mul,
      tsum_zero,mul_zero,Finset.sum_const_zero]
end DirichletWeylBound.AdmissibleShortBroadFrequencyBoundary
