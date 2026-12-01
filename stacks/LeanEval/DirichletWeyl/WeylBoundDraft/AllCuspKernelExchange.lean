module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspKernelSplit

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspKernelExchange
open Complex MeasureTheory AllCuspLogPackets AllCuspLogKernel HyperbolicQuotient
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma integrable_term (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    (a : effectiveGamma0 q) : Integrable (fun r => h.val r * horizontalTerm χ i j g a r) :=
  (h.property.1.continuous.mul (continuous_horizontalTerm χ i j g a)).integrable_of_hasCompactSupport
    h.property.2.mul_right

/-- Compact logarithmic support leaves only finitely many active entire scalar pairing terms. -/
theorem finite_pair_support (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    ∃ s : Finset (effectiveGamma0 q), ∀ a ∉ s, ∀ r : ℝ, h.val r * horizontalTerm χ i j g a r=0 := by
  obtain ⟨a,b,hb⟩ := LogarithmicTestProfiles.compact_bounds h.property.2
  refine ⟨activeBand χ i j g a b,?_⟩
  intro c hc r
  by_cases hr : h.val r=0
  · rw [hr,zero_mul]
  · rw [horizontalTerm_zero_off_band χ i j g (hb hr) c hc,mul_zero]

/-- Absolute integral norms are actually finitely supported, so every exchange is justified. -/
lemma summable_integral_norm (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Summable (fun a : effectiveGamma0 q => ∫ r, ‖h.val r * horizontalTerm χ i j g a r‖) := by
  obtain ⟨s,hs⟩ := finite_pair_support χ i j g h
  apply summable_of_ne_finset_zero (s:=s)
  intro a ha
  simp only [hs a ha,norm_zero,integral_zero]

/-- The full literal group series may be exchanged with the actual compact-log pairing integral. -/
theorem integral_kernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    (∫ r, h.val r * kernel χ i j g r)=
      ∑' a : effectiveGamma0 q, ∫ r, h.val r * horizontalTerm χ i j g a r := by
  simp only [kernel,← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm (integrable_term χ i j g h)
    (summable_integral_norm χ i j g h)).symm

/-- The genuine off-diagonal subseries inherits absolute integral-norm convergence. -/
lemma summable_off_integral_norm (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Summable (fun a : {a : effectiveGamma0 q // ¬AllCuspOrbitTransport.Linked χ i j a} =>
      ∫ r, ‖h.val r * horizontalTerm χ i j g a.val r‖) :=
  (summable_integral_norm χ i j g h).subtype _

/-- Exact outer interchange for the actual off-diagonal transporter sum. -/
theorem integral_offKernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    (∫ r, h.val r * AllCuspKernelSplit.offKernel χ i j g r)=
      ∑' a : {a : effectiveGamma0 q // ¬AllCuspOrbitTransport.Linked χ i j a},
        ∫ r, h.val r * horizontalTerm χ i j g a.val r := by
  simp only [AllCuspKernelSplit.offKernel,← tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm (fun (a : {a : effectiveGamma0 q // ¬AllCuspOrbitTransport.Linked χ i j a}) =>
      integrable_term χ i j g h a.val)
    (summable_off_integral_norm χ i j g h)).symm

end DirichletWeylBound.AllCuspKernelExchange
