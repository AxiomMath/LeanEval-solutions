module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddDensityExchange

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OddAtomDensityReal
open Classical Complex BoundaryFixedScalarExpansion BoundaryPartialFourierDecomposition

/-- Every evaluated genuine odd LOW channel is real, without any nonquadratic premise. -/
lemma low_channel {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : FixedAtom χ ψ K) (hχ : χ.IsPrimitive) (hne : q≠1)
    (T t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ K (BoundaryFiniteNorm.squared K) T p t).im=0 := by
  apply BoundaryCompatibleInduction.of_form
    (fun q _ χ ψ K=>χ.IsPrimitive→q≠1→
      (∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ K (BoundaryFiniteNorm.squared K) T p t).im=0)
    ?_ ?_ χ ψ K (BoundaryCompatibleNormalForm.of_atom hK.1 ho) hK.2.1 hχ hne
  · intro q _ χ hχ hq
    rw [ActualOddAtomChannelDensity.axis_squared,ActualPureAxisChannelDensity.low_sum χ hχ hq]
    split_ifs
    · rw [SpectralTest.lowTest_real]
      simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]
    · rfl
  · intro a b _ _ h hb χ hχ hq
    rw [ActualOddAtomChannelDensity.mixed_squared h hb χ,
      ActualInducingChannelDensity.mixed_low_sum h hb χ hχ hq]
    split_ifs
    · rw [SpectralTest.lowTest_real]
      simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]
    · rfl

/-- Every evaluated genuine odd SHORT channel is real, including quadratic characters. -/
lemma short_channel {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : FixedAtom χ ψ K) (hχ : χ.IsPrimitive) (hne : q≠1)
    (T Δ t : ℝ) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ K (BoundaryFiniteNorm.squared K) T Δ p t).im=0 := by
  apply BoundaryCompatibleInduction.of_form
    (fun q _ χ ψ K=>χ.IsPrimitive→q≠1→
      (∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ K (BoundaryFiniteNorm.squared K) T Δ p t).im=0)
    ?_ ?_ χ ψ K (BoundaryCompatibleNormalForm.of_atom hK.1 ho) hK.2.1 hχ hne
  · intro q _ χ hχ hq
    rw [ActualOddAtomChannelDensity.axis_squared,ActualPureAxisChannelDensity.short_sum χ hχ hq]
    split_ifs
    · rw [AdmissibleShortTest.real_eq,SpectralTest.shortTest_real]
      simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]
    · rfl
  · intro a b _ _ h hb χ hχ hq
    rw [ActualOddAtomChannelDensity.mixed_squared h hb χ,
      ActualInducingChannelDensity.mixed_short_sum h hb χ hχ hq]
    split_ifs
    · rw [AdmissibleShortTest.real_eq,SpectralTest.shortTest_real]
      simp only [mul_im,ofReal_im,mul_zero,zero_mul,add_zero]
    · rfl

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hχ : χ.IsPrimitive) (hne : q≠1)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]
include hq ho hχ hne

lemma low (T t : ℝ) : (AllCuspInfiniteAFEDensity.low χ T t).im=0 := by
  rw [AllCuspOddDensityExchange.low χ hq ho hχ]
  simp only [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro ψ _
  apply Finset.sum_eq_zero
  intro A _
  exact low_channel ho χ ψ A.val A.property hχ hne T t

lemma short (T Δ t : ℝ) : (AllCuspInfiniteAFEDensity.short χ T Δ t).im=0 := by
  rw [AllCuspOddDensityExchange.short χ hq ho hχ]
  simp only [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro ψ _
  apply Finset.sum_eq_zero
  intro A _
  exact short_channel ho χ ψ A.val A.property hχ hne T Δ t

/-- One actual fixed atom can be retained in the original full LOW density. -/
lemma low_one_le (T t : ℝ)
    (A : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K}) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1 A.2.val
      (BoundaryFiniteNorm.squared A.2.val) T p t).re≤
      (AllCuspInfiniteAFEDensity.low χ T t).re := by
  rw [AllCuspOddDensityExchange.low χ hq ho hχ]
  simp only [Complex.re_sum]
  let f := fun C : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K}=>
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ C.1 C.2.val
      (BoundaryFiniteNorm.squared C.2.val) T p t).re
  have H : f A≤∑ C,f C := Finset.single_le_sum
    (fun C _=>(ActualOddAtomChannelDensity.low ho χ C.1 C.2.val C.2.property T t).2 hχ hne)
    (Finset.mem_univ A)
  rw [Fintype.sum_sigma] at H
  exact H

lemma short_one_le (T Δ t : ℝ)
    (A : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K}) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1 A.2.val
      (BoundaryFiniteNorm.squared A.2.val) T Δ p t).re≤
      (AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  rw [AllCuspOddDensityExchange.short χ hq ho hχ]
  simp only [Complex.re_sum]
  let f := fun C : Σ ψ : DirichletCharacter ℂ q,{K : ZMod q×ZMod q→ℂ // FixedAtom χ ψ K}=>
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ C.1 C.2.val
      (BoundaryFiniteNorm.squared C.2.val) T Δ p t).re
  have H : f A≤∑ C,f C := Finset.single_le_sum
    (fun C _=>(ActualOddAtomChannelDensity.short ho χ C.1 C.2.val C.2.property T Δ t).2 hχ hne)
    (Finset.mem_univ A)
  rw [Fintype.sum_sigma] at H
  exact H

end DirichletWeylBound.OddAtomDensityReal
