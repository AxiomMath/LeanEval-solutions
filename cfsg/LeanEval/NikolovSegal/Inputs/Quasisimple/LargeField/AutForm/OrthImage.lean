module

public import CFSG.LocalAnalysis.ComponentInitial.OrthogonalTailModelFamily
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointDataModelImage
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoCoordinateSemilinear
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbitModel

/-!
# `matrixProjectiveImage Q = ⊤` for the coordinate orthogonal models (node `lf-autform`)

Instantiates the corpus theorems (stated for an abstract model group `H`) at `H` = the model itself.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData
open CFSG.ComponentClassification.CatalogueSchreierLinearTwo
open CFSG.Open CFSG.Assembly.LowTwoRank

theorem af_exists_prime_pow (K : Type) [Field K] [Finite K] :
    ∃ f : ℕ, (ringChar K).Prime ∧ 1 ≤ f ∧ Nat.card K = ringChar K ^ f := by
  obtain ⟨f, hp, hf⟩ := finiteField_primePower K
  refine ⟨f, hp, ?_, hf⟩
  rcases Nat.eq_zero_or_pos f with rfl | h
  · have : Nat.card K = 1 := by simpa using hf
    have := (Finite.one_lt_card (α := K))
    omega
  · exact h

theorem af_ringChar_ne_two {K : Type} [Field K] (h2 : (2 : K) ≠ 0) : ringChar K ≠ 2 := by
  intro h
  apply h2
  have := ringChar.spec K 2
  exact_mod_cast this.mpr (by rw [h])

theorem af_odd_image_top (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) : matrixProjectiveImage (coordinateQuadOdd n K) = ⊤ := by
  obtain ⟨f, hp, hf, hK⟩ := af_exists_prime_pow K
  have hp2 := af_ringChar_ne_two h2
  have h : StatedClassicalModel (StatedProj (StatedOmega (StatedQuadOdd n K))) .POmegaOdd n
      (ringChar K) f :=
    ⟨⟨hp, hf, hn, hp2⟩, K, inferInstance, inferInstance, hK, ⟨MulEquiv.refl _⟩⟩
  have h1 := orthogonal_geometry_model_stabilizer_preserving_image _ .POmegaOdd (.inl rfl) n
    (ringChar K) f h K hK (MulEquiv.refl _)
  open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail in
  have h3 :=
    (orthogonal_geometry_tail_model_point_family_invariant
    _ .POmegaOdd
    (.inl rfl) n (ringChar K) f h) K hK
  rw [← h1.1]
  exact h3.2

theorem af_plus_image_top (n : ℕ) (hn : 5 ≤ n) (K : Type) [Field K] [Finite K] :
    matrixProjectiveImage (coordinateQuadPlus n K) = ⊤ := by
  obtain ⟨f, hp, hf, hK⟩ := af_exists_prime_pow K
  have h : StatedClassicalModel (StatedProj (StatedOmega (StatedQuadPlus n K))) .POmegaPlus n
      (ringChar K) f :=
    ⟨⟨hp, hf, by omega⟩, K, inferInstance, inferInstance, hK, ⟨MulEquiv.refl _⟩⟩
  have h1 := orthogonal_geometry_model_stabilizer_preserving_image _ .POmegaPlus (.inr (.inl rfl))
    n (ringChar K) f h K hK (MulEquiv.refl _)
  open CFSG.ComponentClassification.CatalogueBOrthogonalPointPlusFamilyOrbit in
  have horbit :=
    orthogonal_geometry_plus_point_family_orbit
      h hK (MulEquiv.refl _)
  rw [← h1.1]
  exact horbit.2.2.2.2.1 hn

theorem af_minus_image_top (n : ℕ) (hn1 : 1 ≤ n) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) :
    matrixProjectiveImage (coordinateQuadMinus n K hn1 b c) = ⊤ := by
  obtain ⟨f, hp, hf, hK⟩ := af_exists_prime_pow K
  have h : StatedClassicalModel (StatedProj (StatedOmega (StatedQuadMinus n K b c))) .POmegaMinus
      n (ringChar K) f :=
    ⟨⟨hp, hf, hn⟩, K, inferInstance, inferInstance, hK, b, c, hirr, ⟨MulEquiv.refl _⟩⟩
  have h1 := orthogonal_geometry_model_stabilizer_preserving_image _ .POmegaMinus
    (.inr (.inr rfl)) n (ringChar K) f h hn1 K hK b c hirr (MulEquiv.refl _)
  open CFSG.LocalAnalysis.ComponentInitial.OrthogonalTail in
  have h3 :=
    (orthogonal_geometry_tail_model_point_family_invariant
    _ .POmegaMinus (.inr rfl) n (ringChar K) f h) hn1 K hK b c hirr
  rw [← h1.1]
  exact h3.2

end NikolovSegal.Quasisimple.LargeField.AutForm
