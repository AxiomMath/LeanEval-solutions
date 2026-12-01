module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Defs

set_option maxSynthPendingDepth 3

/-!
# `Γ(X,U)` is a finitely generated, non-algebraic `k`-algebra (glue for `Split.affine_data`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

namespace Split

theorem exists_algebra_finiteType {k : Type u} [Field k] {X : Scheme.{u}}
    {fX : X ⟶ Spec (.of k)} [LocallyOfFiniteType fX] (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ _ : Algebra k Γ(X, U), Algebra.FiniteType k Γ(X, U) := by
  let φ : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ fX.appLE ⊤ U (by simp)
  letI : Algebra k Γ(X, U) := φ.hom.toAlgebra
  have hft : RingHom.FiniteType φ.hom := by
    have h1 : RingHom.FiniteType (fX.appLE ⊤ U (by simp)).hom :=
      HasRingHomProperty.appLE @LocallyOfFiniteType fX ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
    have e : φ.hom = (fX.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
    rw [e]
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  exact ⟨inferInstance, hft⟩

/-- `Γ(X,U)` is Noetherian of characteristic zero for a nonempty affine open `U`. -/
theorem noetherian_charZero_of_affine {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    [IsIntegral X] {fX : X ⟶ Spec (.of k)} [LocallyOfFiniteType fX] (U : X.Opens)
    (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    IsNoetherianRing Γ(X, U) ∧ CharZero Γ(X, U) := by
  haveI : Nonempty U := hne.to_subtype
  obtain ⟨_, hft⟩ := exists_algebra_finiteType (fX := fX) U hU
  refine ⟨Algebra.FiniteType.isNoetherianRing k Γ(X, U), ?_⟩
  exact charZero_of_injective_algebraMap (algebraMap k Γ(X, U)).injective

theorem affine_data_aux {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    {fX : X ⟶ Spec (.of k)} [LocallyOfFiniteType fX] [Nontrivial X] (U : X.Opens)
    (hU : IsAffineOpen U) (hne : (U : Set X).Nonempty) :
    ∃ _ : Algebra k Γ(X, U), Algebra.FiniteType k Γ(X, U) ∧ ¬ Algebra.IsAlgebraic k Γ(X, U) := by
  haveI : Nonempty U := hne.to_subtype
  let φ : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ fX.appLE ⊤ U (by simp)
  letI : Algebra k Γ(X, U) := φ.hom.toAlgebra
  have hft : RingHom.FiniteType φ.hom := by
    have h1 : RingHom.FiniteType (fX.appLE ⊤ U (by simp)).hom :=
      HasRingHomProperty.appLE @LocallyOfFiniteType fX ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
    have e : φ.hom = (fX.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
    rw [e]
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)
  refine ⟨inferInstance, hft, fun hAlg => ?_⟩
  haveI : Algebra.IsIntegral k Γ(X, U) := Algebra.IsAlgebraic.isIntegral
  have hfield : IsField Γ(X, U) :=
    (Algebra.IsIntegral.isField_iff_isField (R := k) (S := Γ(X, U))
      (algebraMap k Γ(X, U)).injective).1 (Field.toIsField k)
  -- `U` is a single point
  have hsub : ∀ x ∈ U, ∀ y ∈ U, x = y := by
    intro x hx y hy
    have h1 := hU.fromSpec_primeIdealOf ⟨x, hx⟩
    have h2 := hU.fromSpec_primeIdealOf ⟨y, hy⟩
    have hbot : ∀ p : PrimeSpectrum Γ(X, U), p.asIdeal = ⊥ := fun p => by
      refine (Submodule.eq_bot_iff _).2 fun a ha => ?_
      by_contra h0
      obtain ⟨b, hb⟩ := hfield.mul_inv_cancel h0
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha ⟨⟨a, b, hb, by rw [mul_comm]; exact hb⟩, rfl⟩)
    have h3 : hU.primeIdealOf ⟨x, hx⟩ = hU.primeIdealOf ⟨y, hy⟩ :=
      PrimeSpectrum.ext ((hbot (hU.primeIdealOf ⟨x, hx⟩)).trans (hbot (hU.primeIdealOf ⟨y, hy⟩)).symm)
    calc x = hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) := h1.symm
      _ = hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) := by rw [h3]
      _ = y := h2
  have hJ : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace fX
  have hdense : closure (Set.univ ∩ closedPoints X) = Set.univ :=
    JacobsonSpace.closure_inter_closedPoints isClosed_univ
  obtain ⟨z, hzU, hzc⟩ : ∃ z ∈ (U : Set X), z ∈ closedPoints X := by
    have : (U : Set X) ∩ (Set.univ ∩ closedPoints X) ≠ ∅ := by
      intro hempty
      obtain ⟨u, hu⟩ := hne
      have hu' : u ∈ closure (Set.univ ∩ closedPoints X) := by rw [hdense]; trivial
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hu' U U.isOpen hu
      exact (Set.eq_empty_iff_forall_notMem.1 hempty w) ⟨hw1, hw2⟩
    obtain ⟨z, hz1, hz2⟩ := Set.nonempty_iff_ne_empty.2 this
    exact ⟨z, hz1, hz2.2⟩
  have hη : genericPoint X ∈ (U : Set X) :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hne)
  have hzη : z = genericPoint X := hsub z hzU _ hη
  have hηc : genericPoint X ∈ closedPoints X := hzη ▸ hzc
  haveI : Subsingleton X := ⟨fun a b => by
    have h1 : closure {genericPoint X} = Set.univ := (genericPoint_spec X).def
    have h2 : closure {genericPoint X} = {genericPoint X} :=
      (mem_closedPoints_iff.1 hηc).closure_eq
    have ha : a ∈ closure {genericPoint X} := by rw [h1]; trivial
    have hb : b ∈ closure {genericPoint X} := by rw [h1]; trivial
    rw [h2] at ha hb
    rw [ha, hb]⟩
  exact not_subsingleton X inferInstance

end Split

end KLOS

end
