module

public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.RingHom.LocallyStandardSmooth
public import Mathlib.RingTheory.Etale.Descent

set_option maxSynthPendingDepth 3

/-!
# Faithfully flat descent of "smooth of relative dimension `n`"

Ring-level core: `Locally (IsStandardSmoothOfRelativeDimension n)` codescends along faithfully flat
ring maps.  Consequently `SmoothOfRelativeDimension n` satisfies fpqc descent along surjective flat
quasi-compact morphisms.
-/

@[expose] public noncomputable section

open CategoryTheory MorphismProperty AlgebraicGeometry TensorProduct

universe u

namespace KLOS.Lsim


section Core

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

/-- Core step: for `t : C` with `C[1/t]` nontrivial and `A`-standard smooth, relative dimension
is forced to be `n`. -/
lemma isStandardSmoothOfRelativeDimension_away_of_base [Module.FaithfullyFlat A B] (n : ℕ)
    (hloc : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n)
      (algebraMap B (B ⊗[A] C)))
    (t : C) [Nontrivial (Localization.Away t)]
    [Algebra.IsStandardSmooth A (Localization.Away t)] :
    Algebra.IsStandardSmoothOfRelativeDimension n A (Localization.Away t) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Algebra.IsStandardSmoothOfRelativeDimension m A (Localization.Away t) := by
    obtain ⟨ι, σ, h1, h2, ⟨P⟩⟩ := ‹Algebra.IsStandardSmooth A (Localization.Away t)›
    exact ⟨P.dimension, ι, σ, h1, h2, ⟨P, rfl⟩⟩
  have e : B ⊗[A] Localization.Away t ≃ₐ[B] Localization.Away ((1 : B) ⊗ₜ[A] t) :=
    IsLocalization.Away.tensorProductEquivTMulRight A B t (Localization.Away t)
  haveI hQm : Algebra.IsStandardSmoothOfRelativeDimension m B
      (Localization.Away ((1 : B) ⊗ₜ[A] t)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv m e
  haveI : Nontrivial (Localization.Away ((1 : B) ⊗ₜ[A] t)) := by
    have : Nontrivial (B ⊗[A] Localization.Away t) := by
      rw [← not_subsingleton_iff_nontrivial,
        Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right A B]
      exact not_subsingleton_iff_nontrivial.mpr inferInstance
    exact e.symm.toEquiv.nontrivial
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (Localization.Away ((1 : B) ⊗ₜ[A] t))
  obtain ⟨s, hs, hP⟩ := hloc
  obtain ⟨c, hcs, hcM⟩ : ∃ c ∈ s,
      algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c ∉ M := by
    by_contra hcon
    push Not at hcon
    have : Ideal.map (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)))
        (Ideal.span s) ≤ M := by
      rw [Ideal.map_span]
      exact Ideal.span_le.mpr (by rintro _ ⟨c, hc, rfl⟩; exact hcon c hc)
    rw [hs, Ideal.map_top] at this
    exact hM.ne_top (top_le_iff.mp this)
  have hP' := hP c hcs
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension n B
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away c) ((1 : B) ⊗ₜ[A] t))) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    have := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      n).2 (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away c) ((1 : B) ⊗ₜ[A] t)))
      (algebraMap (B ⊗[A] C) (Localization.Away c) ((1 : B) ⊗ₜ[A] t)) _ hP'
    convert this using 1
    all_goals (rw [← RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq])
  have h2 : Algebra.IsStandardSmoothOfRelativeDimension m B
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    have := (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway
      m).2 (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c))
      (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c) _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap m).mpr hQm)
    convert this using 1
    all_goals (rw [← IsScalarTower.algebraMap_eq])
  haveI : IsLocalization.Away ((1 : B) ⊗ₜ[A] t * c)
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away c) ((1 : B) ⊗ₜ[A] t))) :=
    IsLocalization.Away.mul (Localization.Away c) _ c ((1 : B) ⊗ₜ[A] t)
  haveI : IsLocalization.Away ((1 : B) ⊗ₜ[A] t * c)
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) :=
    IsLocalization.Away.mul' (Localization.Away ((1 : B) ⊗ₜ[A] t)) _ ((1 : B) ⊗ₜ[A] t) c
  let e2 := IsLocalization.algEquiv (Submonoid.powers ((1 : B) ⊗ₜ[A] t * c))
    (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away c) ((1 : B) ⊗ₜ[A] t)))
    (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c))
  haveI h1' : Algebra.IsStandardSmoothOfRelativeDimension n B
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) :=
    Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv n (e2.restrictScalars B)
  haveI : Nontrivial
      (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 : algebraMap (Localization.Away ((1 : B) ⊗ₜ[A] t))
        (Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) 1
        = 0 := by rw [map_one]; exact h.symm
    obtain ⟨k, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers
      (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) _ _).mp h0
    obtain ⟨j, hj⟩ := k.2
    rw [mul_one, ← hj] at hk
    exact hcM (hM.isPrime.mem_of_pow_mem j (by beta_reduce at hk; rw [hk]; exact M.zero_mem))
  have r1 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := B)
    (S := Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) n
  have r2 := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := B)
    (S := Localization.Away (algebraMap (B ⊗[A] C) (Localization.Away ((1 : B) ⊗ₜ[A] t)) c)) m
  have hnm : m = n := Nat.cast_injective (R := Cardinal) (r2.symm.trans r1)
  subst hnm
  exact hm

end Core

/-- `Locally (IsStandardSmoothOfRelativeDimension n)` codescends along faithfully flat ring maps. -/
theorem codescendsAlong_locally_isStandardSmoothOfRelativeDimension (n : ℕ) :
    RingHom.CodescendsAlong.{u}
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension n))
      RingHom.FaithfullyFlat := by
  refine RingHom.CodescendsAlong.mk _ (RingHom.locally_respectsIso
    RingHom.isStandardSmoothOfRelativeDimension_respectsIso) ?_
  intro R S T _ _ _ _ _ hQ h'
  have hff : Module.FaithfullyFlat R S := by
    rw [RingHom.faithfullyFlat_algebraMap_iff] at hQ
    exact hQ
  have hs : (algebraMap S (S ⊗[R] T)).Smooth :=
    RingHom.smooth_iff_locally_isStandardSmooth.mpr
      (RingHom.locally_of_locally (fun hf => hf.isStandardSmooth _) h')
  have hsm : (algebraMap R T).Smooth :=
    RingHom.CodescendsAlong.algebraMap_tensorProduct
      (hPQ := RingHom.Smooth.codescendsAlong_faithfullyFlat) (h := hQ) (H := hs)
  rw [RingHom.smooth_algebraMap] at hsm
  obtain ⟨s0, hs0, hloc0⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth R T
  rw [RingHom.locally_iff_span_eq_top]
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hsub : Ideal.span s0 ≤ M := by
    refine Ideal.span_le.mpr fun t ht => ?_
    by_cases hnt : Nontrivial (Localization.Away t)
    · haveI := hloc0 t ht
      have key := isStandardSmoothOfRelativeDimension_away_of_base n h' t
      apply hle
      apply Ideal.subset_span
      show RingHom.IsStandardSmoothOfRelativeDimension n _
      rw [← IsScalarTower.algebraMap_eq]
      exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr key
    · rw [not_nontrivial_iff_subsingleton] at hnt
      obtain ⟨k, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers t)
        (Localization.Away t) (1 : T)).mp (Subsingleton.elim _ _)
      obtain ⟨j, hj⟩ := k.2
      rw [mul_one, ← hj] at hk
      exact hM.isPrime.mem_of_pow_mem j (by beta_reduce at hk; rw [hk]; exact M.zero_mem)
  rw [hs0] at hsub
  exact hM.ne_top (top_le_iff.mp hsub)

/-- `SmoothOfRelativeDimension n` satisfies fpqc descent. -/
instance smoothOfRelativeDimension_descendsAlong (n : ℕ) :
    MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension.{u} n)
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange.{u} n
  exact HasRingHomProperty.descendsAlong_flat
    (codescendsAlong_locally_isStandardSmoothOfRelativeDimension n)

end KLOS.Lsim

end
