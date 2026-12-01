module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspOddAtomDensity
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualOddAtomChannelDensity

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspOddDensityExchange
open Classical Complex BoundaryFixedScalarExpansion
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : q.IsCubeFree') (ho : Odd q) (hχ : χ.IsPrimitive)
    [instAtoms : ∀ ψ : DirichletCharacter ℂ q,Fintype {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}]

include hq ho hχ

/-- Absolute convergence of every actual atom justifies the finite/countable LOW exchange. -/
theorem low (T t : ℝ) : AllCuspInfiniteAFEDensity.low χ T t=
    ∑ ψ : DirichletCharacter ℂ q,∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
      ∑' p,AllCuspAFEAtomDensity.lowTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T p t := by
  rw [AllCuspOddAtomDensity.low_density χ hq ho hχ]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro ψ _
    apply Summable.tsum_finsetSum
    intro A _
    exact (ActualOddAtomChannelDensity.low ho χ ψ A.val A.property T t).1
  · intro ψ _
    apply summable_sum
    intro A _
    exact (ActualOddAtomChannelDensity.low ho χ ψ A.val A.property T t).1

/-- Any two distinct genuine channels may be retained in the actual all-cusp density. -/
theorem low_two_le (hne : q≠1) (T t : ℝ)
    (A B : Σ ψ : DirichletCharacter ℂ q,{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A})
    (hAB : A≠B) :
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ A.1 A.2.val
      (BoundaryFiniteNorm.squared A.2.val) T p t).re+
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ B.1 B.2.val
      (BoundaryFiniteNorm.squared B.2.val) T p t).re≤
      (AllCuspInfiniteAFEDensity.low χ T t).re := by
  rw [low χ hq ho hχ]
  simp only [Complex.re_sum]
  let f := fun C : Σ ψ : DirichletCharacter ℂ q,{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}=>
    (∑' p,AllCuspAFEAtomDensity.lowTerm χ C.1 C.2.val
      (BoundaryFiniteNorm.squared C.2.val) T p t).re
  have H : ∑ C∈({A,B} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      (ActualOddAtomChannelDensity.low ho χ C.1 C.2.val C.2.property T t).2 hχ hne)
  rw [Finset.sum_pair hAB,Fintype.sum_sigma] at H
  exact H

/-- Absolute convergence of every actual atom justifies the finite/countable SHORT exchange. -/
theorem short (T Δ t : ℝ) : AllCuspInfiniteAFEDensity.short χ T Δ t=
    ∑ ψ : DirichletCharacter ℂ q,∑ A : {A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A},
      ∑' p,AllCuspAFEAtomDensity.shortTerm χ ψ A.val (BoundaryFiniteNorm.squared A.val) T Δ p t := by
  rw [AllCuspOddAtomDensity.short_density χ hq ho hχ]
  rw [Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro ψ _
    apply Summable.tsum_finsetSum
    intro A _
    exact (ActualOddAtomChannelDensity.short ho χ ψ A.val A.property T Δ t).1
  · intro ψ _
    apply summable_sum
    intro A _
    exact (ActualOddAtomChannelDensity.short ho χ ψ A.val A.property T Δ t).1

/-- Any two distinct genuine channels may be retained in the actual all-cusp density. -/
theorem short_two_le (hne : q≠1) (T Δ t : ℝ)
    (A B : Σ ψ : DirichletCharacter ℂ q,{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A})
    (hAB : A≠B) :
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ A.1 A.2.val
      (BoundaryFiniteNorm.squared A.2.val) T Δ p t).re+
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ B.1 B.2.val
      (BoundaryFiniteNorm.squared B.2.val) T Δ p t).re≤
      (AllCuspInfiniteAFEDensity.short χ T Δ t).re := by
  rw [short χ hq ho hχ]
  simp only [Complex.re_sum]
  let f := fun C : Σ ψ : DirichletCharacter ℂ q,{A : ZMod q×ZMod q→ℂ // FixedAtom χ ψ A}=>
    (∑' p,AllCuspAFEAtomDensity.shortTerm χ C.1 C.2.val
      (BoundaryFiniteNorm.squared C.2.val) T Δ p t).re
  have H : ∑ C∈({A,B} : Finset _),f C≤∑ C,f C :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun C _ _=>
      (ActualOddAtomChannelDensity.short ho χ C.1 C.2.val C.2.property T Δ t).2 hχ hne)
  rw [Finset.sum_pair hAB,Fintype.sum_sigma] at H
  exact H

end DirichletWeylBound.AllCuspOddDensityExchange
