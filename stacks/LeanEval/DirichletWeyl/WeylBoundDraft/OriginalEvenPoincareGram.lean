module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPoincareReflection
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEvenHilbert
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEisensteinFiniteGram

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalEvenPoincareGram
open Complex MeasureTheory CompactQuotientL2 OriginalReflectionParity PoincareDomainL2
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

omit [NeZero q] in
/-- Literal opposite-frequency compact Gram, with its unchanged vertical seeds. -/
lemma cross_inner (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : Function.support φ ⊆ Set.Icc a b) (ht : Function.support ψ ⊆ Set.Icc c d) :
    inner ℂ (value χ m ψ hψ hc ht) (OriginalReflection.operator χ (value χ n φ hφ ha hs)) =
      PoincareGram.gram χ n (-m) φ ψ := by
  rw [← OriginalEvenHilbert.inner_reflection, OriginalPoincareReflection.operator_value,
    gram_eq_inner χ n (-m) φ ψ hφ hψ ha hc hs ht]

omit [NeZero q] in
lemma norm_even (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0 < a) (hs : Function.support φ ⊆ Set.Icc a b) :
    ‖evenPart χ (value χ n φ hφ ha hs)‖^2 =
      ((PoincareGram.gram χ n n φ φ).re + (PoincareGram.gram χ n (-n) φ φ).re)/2 := by
  rw [OriginalEvenHilbert.norm_even_sq, cross_inner, norm_sq_eq_re_inner (𝕜 := ℂ),
    ← gram_eq_inner χ n n φ φ hφ hφ ha ha hs hs]
  rfl

/-- The cross Gram is the actual signed Kloosterman expansion, before any scalar-kernel transformation. -/
lemma cross_expansion (n m : ℤ) (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hs : Function.support φ ⊆ Set.Icc a b) (ht : Function.support ψ ⊆ Set.Icc c d) :
    inner ℂ (value χ m ψ hψ hc ht) (OriginalReflection.operator χ (value χ n φ hφ ha hs)) =
      (if n = -m then ∫ y in Set.Ioi (0:ℝ), PoincareGram.diagonalKernel φ ψ y else 0) +
        ∑ C ∈ PoincareGram.levelCutoff q a c ha hc,
          PoincareGram.gramCoefficient χ n (-m) ((PoincareFourier.levelModulusEquiv q).symm C) *
            ∫ y in Set.Ioi (0:ℝ), ∫ v : ℝ, PoincareGram.gramKernel n (-m) φ ψ (C.val:ℝ) y v := by
  rw [cross_inner]
  exact PoincareGram.gram_finite_expansion_level_moduli χ n (-m) φ ψ hφ hψ ha hc hs ht

variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℤ) (φ : κ → ℝ → ℂ)
  (hφ : ∀ i, Continuous (φ i)) {l u : ℝ} (hl : 0 < l)
  (hs : ∀ i, Function.support (φ i) ⊆ Set.Icc l u)

omit [NeZero q] in
lemma reflection_vector :
    OriginalReflection.operator χ (OriginalEisensteinFiniteGram.vector χ s a n φ hφ hl hs) =
      OriginalEisensteinFiniteGram.vector χ s a (fun i => -(n i)) φ hφ hl hs := by
  unfold OriginalEisensteinFiniteGram.vector
  simp only [map_sum, map_smul, OriginalPoincareReflection.operator_value]

omit [NeZero q] in
lemma cross_vector :
    inner ℂ (OriginalEisensteinFiniteGram.vector χ s a n φ hφ hl hs)
      (OriginalReflection.operator χ (OriginalEisensteinFiniteGram.vector χ s a n φ hφ hl hs)) =
      ∑ j ∈ s, ∑ i ∈ s, conj (a j) * a i * PoincareGram.gram χ (n i) (-(n j)) (φ i) (φ j) := by
  rw [← OriginalEvenHilbert.inner_reflection, reflection_vector]
  unfold OriginalEisensteinFiniteGram.vector
  rw [sum_inner]
  simp only [inner_smul_left, inner_sum, inner_smul_right]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  rw [← gram_eq_inner χ (n i) (-(n j)) (φ i) (φ j) (hφ i) (hφ j) hl hl (hs i) (hs j)]
  ring

omit [NeZero q] in
lemma norm_even_vector :
    ‖evenPart χ (OriginalEisensteinFiniteGram.vector χ s a n φ hφ hl hs)‖^2 =
      (‖OriginalEisensteinFiniteGram.vector χ s a n φ hφ hl hs‖^2 +
        (∑ j ∈ s, ∑ i ∈ s, conj (a j)*a i*PoincareGram.gram χ (n i) (-(n j)) (φ i) (φ j)).re)/2 := by
  rw [OriginalEvenHilbert.norm_even_sq, cross_vector]

end DirichletWeylBound.OriginalEvenPoincareGram
