module

public import Mathlib
public import LeanEval.Chowla.ChowlaDraft.FiniteReducedNormSurjective
public import LeanEval.Chowla.ChowlaDraft.TensorNormBaseChange

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

@[expose] public section

/-!
# Surjectivity of the tensor norm for squarefree quotients

The relative norm from the tensor of a squarefree polynomial quotient with a finite field extension is surjective on units.
-/

namespace ChowlaAndTwinPrimeOverFqT
open scoped TensorProduct
noncomputable section

/-- Extending a finite reduced algebra by a finite field extension has a surjective unit norm. -/
theorem finiteReduced_tensor_unitsMap_norm_surjective (F E A : Type*)
    [Field F] [Field E] [Algebra F E] [Finite E]
    [CommRing A] [Algebra F A] [Finite A] [IsReduced A] :
    Function.Surjective (Units.map (Algebra.norm A (S := A ⊗[F] E))) := by
  classical
  have : Finite F := Finite.of_injective (algebraMap F E) (algebraMap F E).injective
  let K : MaximalSpectrum A → Type _ := fun i => A ⧸ i.asIdeal
  let : ∀ i, Field (K i) := fun i => Ideal.Quotient.field i.asIdeal
  have : ∀ i, Finite (K i) := fun i =>
    Finite.of_surjective (Ideal.Quotient.mk i.asIdeal) Ideal.Quotient.mk_surjective
  let := Fintype.ofFinite (MaximalSpectrum A)
  let eA := (IsArtinianRing.equivPi A).restrictScalars F
  let eB : A ⊗[F] E ≃ₐ[F] (∀ i, K i ⊗[F] E) :=
    (Algebra.TensorProduct.congr eA (AlgEquiv.refl : E ≃ₐ[F] E)).trans (tensorPiLeftEquiv F E K)
  have heB (b : A ⊗[F] E) (i : MaximalSpectrum A) :
      eB b i = Algebra.TensorProduct.map (IsScalarTower.toAlgHom F A (K i))
        (AlgHom.id F E) b := by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      simp [eB, eA, tensorPiLeftEquiv_tmul]
      rfl
    | add b c hb hc => simp only [map_add, Pi.add_apply, hb, hc]
  have hlocal (i : MaximalSpectrum A) :
      Function.Surjective (Units.map (Algebra.norm (K i) (S := K i ⊗[F] E))) := by
    have : Finite (K i ⊗[F] E) := Module.finite_of_finite (K i)
    have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_isSeparable F E
    have : IsReduced (K i ⊗[F] E) :=
      Algebra.FormallyUnramified.isReduced_of_field (K i) (K i ⊗[F] E)
    exact finiteReducedAlgebra_unitsMap_norm_surjective (K i) (K i ⊗[F] E)
  intro u
  choose v hv using fun i => hlocal i (Units.map (algebraMap A (K i)).toMonoidHom u)
  let w : (A ⊗[F] E)ˣ := Units.map eB.symm.toRingEquiv.toMonoidHom (MulEquiv.piUnits.symm v)
  have hw (i : MaximalSpectrum A) : eB (w : A ⊗[F] E) i = (v i : K i ⊗[F] E) := by
    simp [w]
  refine ⟨w, ?_⟩
  apply Units.ext
  change Algebra.norm A (w : A ⊗[F] E) = (u : A)
  apply eA.injective
  ext i
  change algebraMap A (K i) (Algebra.norm A (w : A ⊗[F] E)) = algebraMap A (K i) (u : A)
  rw [← norm_tensor_map_left F A (K i) E, ← heB, hw]
  exact congrArg Units.val (hv i)

/-- A squarefree polynomial quotient is reduced. -/
theorem adjoinRoot_isReduced_of_squarefree {F : Type*} [Field F]
    (P : Polynomial F) (hsq : Squarefree P) : IsReduced (AdjoinRoot P) := by
  exact (Ideal.isRadical_iff_quotient_reduced _).mp (isRadical_iff_span_singleton.mp hsq.isRadical)

/-- The relative tensor norm for an actual squarefree polynomial quotient is surjective on units. -/
theorem squarefree_tensor_unitsMap_norm_surjective (F E : Type*)
    [Field F] [Field E] [Algebra F E] [Finite F] [Finite E]
    (P : Polynomial F) (hP : P.Monic) (hsq : Squarefree P) :
    Function.Surjective (Units.map (Algebra.norm (AdjoinRoot P)
      (S := AdjoinRoot P ⊗[F] E))) := by
  have : Module.Finite F (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have : Finite (AdjoinRoot P) := Module.finite_of_finite F
  have := adjoinRoot_isReduced_of_squarefree P hsq
  exact finiteReduced_tensor_unitsMap_norm_surjective F E (AdjoinRoot P)

end
end ChowlaAndTwinPrimeOverFqT
