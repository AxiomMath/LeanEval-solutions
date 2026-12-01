module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Data.Rat.Encodable
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

/-!
# D1 node GLB (helper): field theory

Blueprint node GLB (helper). Main results: `finrank_adjoin_finset_le_two`, `finrank_adjoin_le_two`. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Theorem 4.8 (degree bound on the field of character values).

Extending ring homomorphisms from an algebraic subfield `K ⊆ E` to an algebraically closed field `M`
of uncountable cardinality, when `E` has finite transcendence degree over `ℚ`; and the consequence
that a field of values with at most two characters has degree at most `2` over `ℚ`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IntermediateField

/-- A transcendence basis `B` of `E / F₀` and an algebraically independent family `w` of the same
index type in an algebraically closed `F₀`-algebra `M` give an `F₀`-algebra map `E → M`. -/
theorem exists_algHom_of_isTranscendenceBasis {F₀ E M : Type*} [Field F₀] [Field E] [Field M]
    [Algebra F₀ E] [Algebra F₀ M] [IsAlgClosed M] {ι : Type*} (B : ι → E)
    (hB : IsTranscendenceBasis F₀ B) (w : ι → M) (hw : AlgebraicIndependent F₀ w) :
    Nonempty (E →ₐ[F₀] M) := by
  classical
  let ρ : IntermediateField.adjoin F₀ (Set.range B) →ₐ[F₀] M :=
    (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial ι F₀))
      (algebraicIndependent_iff_injective_aeval.2 hw)).comp
        hB.1.aevalEquivField.symm.toAlgHom
  letI : Algebra (IntermediateField.adjoin F₀ (Set.range B)) M := ρ.toRingHom.toAlgebra
  haveI : IsScalarTower F₀ (IntermediateField.adjoin F₀ (Set.range B)) M :=
    IsScalarTower.of_algebraMap_eq (fun x => (ρ.commutes x).symm)
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin F₀ (Set.range B)) E :=
    hB.isAlgebraic_field
  exact ⟨(IsAlgClosed.lift (R := IntermediateField.adjoin F₀ (Set.range B)) (S := E)
    (M := M)).restrictScalars F₀⟩

/-- An uncountable algebraically closed field of characteristic `0` has algebraically independent
families indexed by any countable type. -/
theorem exists_algebraicIndependent_of_uncountable {M : Type} [Field M] [CharZero M]
    [IsAlgClosed M] [Uncountable M] (ι : Type) [Countable ι] :
    ∃ w : ι → M, AlgebraicIndependent ℚ w := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ M
  have h1 := IsAlgClosed.cardinal_le_max_transcendence_basis' ((↑) : s → M) hs
  have h2 : Cardinal.aleph0 < Cardinal.mk s := by
    by_contra hle
    push Not at hle
    have : Cardinal.mk M ≤ Cardinal.aleph0 := by
      refine h1.trans (max_le (max_le ?_ hle) le_rfl)
      exact Cardinal.mk_le_aleph0_iff.2 inferInstance
    exact absurd (Cardinal.mk_le_aleph0_iff.1 this) (not_countable_iff.2 inferInstance)
  have h3 : Cardinal.mk ι ≤ Cardinal.mk s :=
    (Cardinal.mk_le_aleph0_iff.2 inferInstance).trans h2.le
  obtain ⟨f⟩ := h3
  exact ⟨fun i => (f i : M), hs.1.comp f f.injective⟩

/-- Ring homomorphisms from an algebraic subfield `K ⊆ E` into an uncountable algebraically closed
field of characteristic `0` extend to `E`, when `E` has finite transcendence degree over `ℚ`. -/
theorem exists_ringHom_extend {E M : Type} [Field E] [CharZero E] [FinTrdeg ℚ E] [Field M]
    [CharZero M] [IsAlgClosed M] [Uncountable M] (K : IntermediateField ℚ E)
    [Algebra.IsAlgebraic ℚ K] (κ : K →+* M) : ∃ g : E →+* M, ∀ x : K, g x = κ x := by
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis ℚ E
  obtain ⟨w, hw⟩ := exists_algebraicIndependent_of_uncountable (M := M) s
  letI : Algebra K M := κ.toAlgebra
  have hB : IsTranscendenceBasis K ((↑) : s → E) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ K).1 hs
  have hw' : AlgebraicIndependent K w := hw.extendScalars K
  obtain ⟨f⟩ := exists_algHom_of_isTranscendenceBasis _ hB w hw'
  exact ⟨f.toRingHom, fun x => f.commutes x⟩


section Degree

variable {F M : Type} [Field F] [CharZero F] [FinTrdeg ℚ F] [Field M] [CharZero M]
  [IsAlgClosed M] [Uncountable M] (V : Set F)

/-- If a finite set `V` of algebraic elements is such that any three embeddings into `M` have two agreeing on `V`, then `ℚ(S)` has degree at most `2` for finite `S ⊆ V`. -/
theorem finrank_adjoin_finset_le_two (hV : ∀ x ∈ V, IsAlgebraic ℚ x)
    (h3 : ∀ g₁ g₂ g₃ : F →+* M,
      (∀ x ∈ V, g₁ x = g₂ x) ∨ (∀ x ∈ V, g₁ x = g₃ x) ∨ (∀ x ∈ V, g₂ x = g₃ x))
    (S : Finset F) (hS : (S : Set F) ⊆ V) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ (S : Set F)) ≤ 2 := by
  by_contra hlt
  push Not at hlt
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => (hV x (hS hx)).isIntegral)
  have hcard := AlgHom.card ℚ (IntermediateField.adjoin ℚ (S : Set F)) M
  have h2 : 2 < Fintype.card (IntermediateField.adjoin ℚ (S : Set F) →ₐ[ℚ] M) := by
    rw [hcard]; exact hlt
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h2
  choose g hg using fun φ : IntermediateField.adjoin ℚ (S : Set F) →ₐ[ℚ] M =>
    exists_ringHom_extend (IntermediateField.adjoin ℚ (S : Set F)) φ.toRingHom
  have key : ∀ φ ψ : IntermediateField.adjoin ℚ (S : Set F) →ₐ[ℚ] M,
      (∀ x ∈ V, g φ x = g ψ x) → φ = ψ := by
    intro φ ψ h
    apply IntermediateField.adjoin_algHom_ext
    intro x hx
    have h1 := hg φ ⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩
    have h2 := hg ψ ⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩
    have := h x (hS hx)
    simpa [h1, h2] using this
  rcases h3 (g a) (g b) (g c) with h | h | h
  · exact hab (key _ _ h)
  · exact hac (key _ _ h)
  · exact hbc (key _ _ h)

/-- Under the same hypotheses, `ℚ(V)` is finite-dimensional over `ℚ` of degree at most `2`. -/
theorem finrank_adjoin_le_two (hV : ∀ x ∈ V, IsAlgebraic ℚ x)
    (h3 : ∀ g₁ g₂ g₃ : F →+* M,
      (∀ x ∈ V, g₁ x = g₂ x) ∨ (∀ x ∈ V, g₁ x = g₃ x) ∨ (∀ x ∈ V, g₂ x = g₃ x)) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ V) ∧
      Module.finrank ℚ (IntermediateField.adjoin ℚ V) ≤ 2 := by
  classical
  set T : Set ℕ := {n | ∃ S : Finset F, (S : Set F) ⊆ V ∧
    Module.finrank ℚ (IntermediateField.adjoin ℚ (S : Set F)) = n} with hT
  have hne : T.Nonempty := ⟨_, ∅, by simp, rfl⟩
  have hbdd : BddAbove T := ⟨2, by
    rintro n ⟨S, hS, rfl⟩
    exact finrank_adjoin_finset_le_two V hV h3 S hS⟩
  obtain ⟨S₀, hS₀, hn⟩ := Nat.sSup_mem hne hbdd
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S₀ : Set F)) :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => (hV x (hS₀ hx)).isIntegral)
  have hsub : V ⊆ IntermediateField.adjoin ℚ (S₀ : Set F) := by
    intro x hx
    have hS₁ : ((insert x S₀ : Finset F) : Set F) ⊆ V := by
      rw [Finset.coe_insert]; exact Set.insert_subset hx hS₀
    haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ((insert x S₀ : Finset F) : Set F)) :=
      IntermediateField.finiteDimensional_adjoin (fun y hy => (hV y (hS₁ hy)).isIntegral)
    have hle : IntermediateField.adjoin ℚ (S₀ : Set F) ≤
        IntermediateField.adjoin ℚ ((insert x S₀ : Finset F) : Set F) :=
      IntermediateField.adjoin.mono ℚ _ _ (by simp)
    have hle2 : Module.finrank ℚ (IntermediateField.adjoin ℚ ((insert x S₀ : Finset F) : Set F)) ≤
        Module.finrank ℚ (IntermediateField.adjoin ℚ (S₀ : Set F)) := by
      rw [hn]; exact le_csSup hbdd ⟨_, hS₁, rfl⟩
    have := IntermediateField.eq_of_le_of_finrank_le hle hle2
    rw [this]
    exact IntermediateField.subset_adjoin ℚ _ (by simp)
  have heq : IntermediateField.adjoin ℚ V = IntermediateField.adjoin ℚ (S₀ : Set F) :=
    le_antisymm (IntermediateField.adjoin_le_iff.2 hsub)
      (IntermediateField.adjoin.mono ℚ _ _ hS₀)
  rw [heq]
  exact ⟨inferInstance, finrank_adjoin_finset_le_two V hV h3 S₀ hS₀⟩

end Degree

end AbsoluteProfiniteRigidity.Submission.D1
