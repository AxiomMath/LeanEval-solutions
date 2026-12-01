module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspReflectedKernel

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspDoubleCosetGram
open Classical Complex MeasureTheory AllCuspLogPackets AllCuspDoubleCosets AllCuspDoubleCosetKernel
open AllCuspDoubleTransport AllCuspLogKernel AllCuspKernelExchange AllCuspPacketGram
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma summable_pair_integrals (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Summable (fun a : HyperbolicQuotient.effectiveGamma0 q => ∫ r, h.val r * horizontalTerm χ i j g a r) := by
  obtain ⟨s,hs⟩ := finite_pair_support χ i j g h
  apply summable_of_ne_finset_zero (s:=s)
  intro a ha
  simp only [hs a ha,integral_zero]

lemma representative_injective (i j : SingularCusp χ) (d : Classes χ i j) :
    Function.Injective (translated χ i j (representative χ i j d).val) := by
  simpa only [lift_projection] using translated_injective χ i j (lift χ i j d) (lift_off χ i j d)

/-- Each actual double-coset integral has a justified exchange with its whole two-sided orbit. -/
theorem integral_classKernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test)
    (d : Classes χ i j) :
    (∫ r, h.val r * classKernel χ i j g d r)=∑' p : ℤ × ℤ,
      ∫ r, h.val r * horizontalTerm χ i j g (translated χ i j (representative χ i j d).val p) r := by
  simp only [classKernel_eq,←tsum_mul_left]
  exact (integral_tsum_of_summable_integral_norm
    (fun p : ℤ × ℤ => integrable_term χ i j g h _)
    ((summable_integral_norm χ i j g h).comp_injective (representative_injective χ i j d))).symm

/-- Absolute convergence of genuine compact-test double-coset pairings. -/
lemma summable_class_pairings (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    Summable (fun d : Classes χ i j => ∫ r, h.val r * classKernel χ i j g d r) := by
  have H := ((summable_pair_integrals χ i j g h).subtype
    (fun a => ¬AllCuspOrbitTransport.Linked χ i j a)).comp_injective (equivalence χ i j).injective
  have He : Summable (fun v : Classes χ i j × (ℤ × ℤ) => ∫ r,
      h.val r * horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r) := H
  simpa only [integral_classKernel] using He.prod

/-- Exact compact pairing of the original off kernel with the genuine reflected double-coset sum. -/
theorem integral_offKernel (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    (∫ r, h.val r * AllCuspKernelSplit.offKernel χ i j g r)=
      ∑' d : Classes χ i j, ∫ r, h.val r * classKernel χ i j g d r := by
  rw [AllCuspKernelExchange.integral_offKernel,←(equivalence χ i j).tsum_eq]
  have H := ((summable_pair_integrals χ i j g h).subtype
    (fun a => ¬AllCuspOrbitTransport.Linked χ i j a)).comp_injective (equivalence χ i j).injective
  have He : Summable (fun v : Classes χ i j × (ℤ × ℤ) => ∫ r,
      h.val r * horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r) := H
  change (∑' v : Classes χ i j × (ℤ × ℤ), ∫ r,
    h.val r * horizontalTerm χ i j g (translated χ i j (representative χ i j v.1).val v.2) r)=_
  rw [He.tsum_prod]
  exact tsum_congr (fun d => (integral_classKernel χ i j g h d).symm)

/-- Full original compact packet Gram, with the identity and actual reflected cusp series. -/
theorem gram_eq (i j : SingularCusp χ) (g h : AllCuspComplexLogPackets.Test) :
    gram χ i j g h=(if i=j then ∫ r, h.val r * conj (g.val r) else 0)+
      ∑' d : Classes χ j i, ∫ r, h.val r * classKernel χ j i g d r := by
  classical
  rw [gram_split,offGram,integral_offKernel]

end DirichletWeylBound.AllCuspDoubleCosetGram
