module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

set_option maxSynthPendingDepth 3

/-!
# Krull dimension `≤ n` passes to localizations and open subschemes
-/

@[expose] public section

universe u

namespace Ring.KrullDimLE

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- A localization of a ring of Krull dimension `≤ n` has Krull dimension `≤ n`. -/
theorem of_localization {n : ℕ} (S : Submonoid R) [IsLocalization S A] [Ring.KrullDimLE n R] :
    Ring.KrullDimLE n A := by
  rw [Ring.krullDimLE_iff]
  nontriviality A
  rw [← Ideal.sup_isMaximal_height_eq_ringKrullDim]
  refine WithBot.coe_le_coe.mpr (iSup₂_le_iff.mpr fun P hP => ?_)
  rw [← IsLocalization.height_under S P]
  have : (P.under R).IsPrime := Ideal.IsPrime.comap _
  have h1 := Ideal.height_le_ringKrullDim_of_isPrime (I := P.under R)
  have h2 : ringKrullDim R ≤ n := Ring.krullDimLE_iff.1 inferInstance
  exact_mod_cast h1.trans h2

instance (priority := 100) localizationAway {n : ℕ} (f : R) [Ring.KrullDimLE n R] :
    Ring.KrullDimLE n (Localization.Away f) :=
  of_localization (Submonoid.powers f)

instance (priority := 100) localization {n : ℕ} (S : Submonoid R) [Ring.KrullDimLE n R] :
    Ring.KrullDimLE n (Localization S) :=
  of_localization S

open AlgebraicGeometry in
/-- An open immersion `Spec B ↪ Spec A` preserves Krull dimension `≤ n`. -/
theorem of_isOpenImmersion {n : ℕ} {R B : Type u} [CommRing R] [CommRing B] (a : R →+* B)
    [IsOpenImmersion (Scheme.Spec.map (CommRingCat.ofHom a).op)] [Ring.KrullDimLE n R] :
    Ring.KrullDimLE n B := by
  have hemb : Topology.IsEmbedding (PrimeSpectrum.comap a) :=
    (Scheme.Hom.isOpenEmbedding (Scheme.Spec.map (CommRingCat.ofHom a).op)).isEmbedding
  have h := hemb.isInducing.topologicalKrullDim_le
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim] at h
  rw [Ring.krullDimLE_iff] at *
  exact h.trans ‹_›

end Ring.KrullDimLE
