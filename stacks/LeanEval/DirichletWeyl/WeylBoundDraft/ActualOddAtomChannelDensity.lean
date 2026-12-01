module

public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryCompatibleInduction
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualInducingChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualPureAxisChannelDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.BoundaryFixedScalarExpansion

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ActualOddAtomChannelDensity
open Complex BoundaryFixedScalarExpansion BoundaryPartialFourierDecomposition

lemma axis_squared {q : ℕ} [NeZero q] (κ : DirichletCharacter ℂ q) :
    BoundaryFiniteNorm.squared (fun cd : ZMod q×ZMod q=>axis κ cd.1 cd.2)=Nat.totient q := by
  apply Complex.ofReal_injective
  rw [←BoundaryFiniteNorm.gram_self,FiniteRowScalarGram.axis_square,Complex.ofReal_natCast]

lemma mixed_squared {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) (hb : 1<b)
    (χ : DirichletCharacter ℂ (a*b)) :
    BoundaryFiniteNorm.squared (fun cd : ZMod (a*b)×ZMod (a*b)=>MixedDivisorHecke.row h χ cd.1 cd.2)=
      (b:ℝ)*Nat.totient (a*b) := by
  have H := BoundarySeparatedNorm.squared h (MixedInducingPair.axisCharacter h χ)
    (MixedInducingPair.transverseCharacter h χ)
  rw [BoundarySeparatedRow.mixed h hb] at H
  exact H

/-- Every genuine odd-level fixed atom has an absolutely convergent original LOW cubic
series, and its real density is nonnegative for a primitive nontrivial-level original character. -/
theorem low {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : FixedAtom χ ψ K) (T t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ ψ K (BoundaryFiniteNorm.squared K) T p t) ∧
      (χ.IsPrimitive→q≠1→0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ K
        (BoundaryFiniteNorm.squared K) T p t).re) := by
  apply BoundaryCompatibleInduction.of_form
    (fun q _ χ ψ K=>Summable (fun p=>AllCuspAFEAtomDensity.lowTerm χ ψ K
      (BoundaryFiniteNorm.squared K) T p t) ∧
      (χ.IsPrimitive→q≠1→0≤(∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ K
        (BoundaryFiniteNorm.squared K) T p t).re))
    ?_ ?_ χ ψ K (BoundaryCompatibleNormalForm.of_atom hK.1 ho) hK.2.1
  · intro q _ χ
    rw [axis_squared]
    exact ⟨ActualPureAxisChannelDensity.low_summable χ T t,
      fun hχ hq=>ActualPureAxisChannelDensity.low_nonneg χ hχ hq T t⟩
  · intro a b _ _ h hb χ
    rw [mixed_squared h hb]
    exact ⟨ActualInducingChannelDensity.mixed_low_summable h hb χ T t,
      fun hχ hq=>ActualInducingChannelDensity.mixed_low_nonneg h hb χ hχ hq T t⟩

/-- Every genuine odd-level fixed atom has an absolutely convergent original SHORT cubic
series, and its real density is nonnegative for a primitive nontrivial-level original character. -/
theorem short {q : ℕ} [NeZero q] (ho : Odd q) (χ ψ : DirichletCharacter ℂ q)
    (K : ZMod q×ZMod q→ℂ) (hK : FixedAtom χ ψ K) (T Δ t : ℝ) :
    Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ ψ K (BoundaryFiniteNorm.squared K) T Δ p t) ∧
      (χ.IsPrimitive→q≠1→0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ K
        (BoundaryFiniteNorm.squared K) T Δ p t).re) := by
  apply BoundaryCompatibleInduction.of_form
    (fun q _ χ ψ K=>Summable (fun p=>AllCuspAFEAtomDensity.shortTerm χ ψ K
      (BoundaryFiniteNorm.squared K) T Δ p t) ∧
      (χ.IsPrimitive→q≠1→0≤(∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ K
        (BoundaryFiniteNorm.squared K) T Δ p t).re))
    ?_ ?_ χ ψ K (BoundaryCompatibleNormalForm.of_atom hK.1 ho) hK.2.1
  · intro q _ χ
    rw [axis_squared]
    exact ⟨ActualPureAxisChannelDensity.short_summable χ T Δ t,
      fun hχ hq=>ActualPureAxisChannelDensity.short_nonneg χ hχ hq T Δ t⟩
  · intro a b _ _ h hb χ
    rw [mixed_squared h hb]
    exact ⟨ActualInducingChannelDensity.mixed_short_summable h hb χ T Δ t,
      fun hχ hq=>ActualInducingChannelDensity.mixed_short_nonneg h hb χ hχ hq T Δ t⟩

end DirichletWeylBound.ActualOddAtomChannelDensity
