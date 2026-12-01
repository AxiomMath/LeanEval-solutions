module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.ConicProof.Defs

set_option maxSynthPendingDepth 3

/-!
# Conic proof: Artin's theorem for `GalAct` (helper lemmas)
-/


@[expose] public noncomputable section


namespace KLOS.Conic.Artin

open KLOS.Conic

variable {k k' : Type*} [Field k] [Field k'] [Algebra k k'] (A : GalAct k k')

/-- The `MulSemiringAction` of `Gal(k'/k)` on `k'(X)` given by `A.τ`. -/
@[instance_reducible] def act : MulSemiringAction (k' ≃ₐ[k] k') (RatFunc k') :=
  MulSemiringAction.compHom (RatFunc k') A.τ

section
variable [M : MulSemiringAction (k' ≃ₐ[k] k') (RatFunc k')]

/-- Direct route from the hypothesis `M` to the `SMul`, avoiding a slow typeclass search. -/
local instance (priority := high) smulOfAction : SMul (k' ≃ₐ[k] k') (RatFunc k') :=
  M.toDistribMulAction.toMulAction.toSMul

variable
  (hM : ∀ (g : k' ≃ₐ[k] k') (x : RatFunc k'), g • x = A.τ g x)
include hM

lemma faithful : FaithfulSMul (k' ≃ₐ[k] k') (RatFunc k') := by
  refine ⟨fun {g h} H => ?_⟩
  ext c
  have := H (RatFunc.C c)
  rw [hM, hM, A.τ_C, A.τ_C] at this
  exact RatFunc.C_injective this

lemma smulComm : SMulCommClass (k' ≃ₐ[k] k') k (RatFunc k') := by
  refine ⟨fun g c x => ?_⟩
  rw [hM, hM, Algebra.smul_def, Algebra.smul_def, map_mul, GalAct.algebraMap_eq_C, A.τ_C,
    AlgEquiv.commutes]

lemma fixed_eq :
    A.fixed = @FixedPoints.intermediateField k _ (RatFunc k') _ _ (k' ≃ₐ[k] k') _ _ (smulComm A hM) := by
  ext x
  change (∀ g, A.τ g x = x) ↔ ∀ g : k' ≃ₐ[k] k', g • x = x
  simp only [hM]

lemma finrank_fixed [FiniteDimensional k k'] [IsGalois k k'] :
    Module.finrank A.fixed (RatFunc k') = Module.finrank k k' := by
  haveI := faithful A hM
  have h := fixed_eq A hM
  rw [h]
  have := FixedPoints.finrank_eq_card (k' ≃ₐ[k] k') (RatFunc k')
  rw [← IsGalois.card_aut_eq_finrank k k', Nat.card_eq_fintype_card, ← this]
  rfl

end

lemma finrank_fixed' [FiniteDimensional k k'] [IsGalois k k'] :
    Module.finrank A.fixed (RatFunc k') = Module.finrank k k' :=
  letI := act A
  finrank_fixed A (fun _ _ => rfl)

lemma finiteDimensional_fixed [FiniteDimensional k k'] [IsGalois k k'] :
    FiniteDimensional A.fixed (RatFunc k') := by
  apply Module.finite_of_finrank_pos
  rw [finrank_fixed']
  exact Module.finrank_pos

lemma span_eq_top_of_adjoin [FiniteDimensional k k'] (M : IntermediateField k (RatFunc k'))
    (hgen : IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤) :
    Submodule.span M (Set.range fun i => (RatFunc.C (Module.finBasis k k' i) : RatFunc k')) = ⊤ := by
  have halg : ∀ x ∈ Set.range (RatFunc.C : k' → RatFunc k'), IsAlgebraic M x := by
    rintro _ ⟨c, rfl⟩
    have h1 : IsAlgebraic k c := Algebra.IsAlgebraic.isAlgebraic c
    have h2 : IsAlgebraic k (RatFunc.C c : RatFunc k') := by
      have := h1.algebraMap (A := RatFunc k')
      exact this
    exact h2.extendScalars (RingHom.injective _)
  have h3 := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  rw [hgen] at h3
  have h4 : Algebra.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤ := by
    rw [← h3]; rfl
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Algebra.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) := by rw [h4]; trivial
  replace hx : x ∈ Subalgebra.toSubmodule (Algebra.adjoin M (Set.range (RatFunc.C : k' → RatFunc k'))) := hx
  rw [Algebra.adjoin_eq_span] at hx
  refine Submodule.span_le.2 ?_ hx
  have hcl : (Submonoid.closure (Set.range (RatFunc.C : k' → RatFunc k')) : Set (RatFunc k')) ⊆
      Set.range (RatFunc.C : k' → RatFunc k') := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem x h => exact h
    | one => exact ⟨1, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  intro y hy
  obtain ⟨c, rfl⟩ := hcl hy
  have : (RatFunc.C c : RatFunc k') = ∑ i, (Module.finBasis k k').repr c i •
      (RatFunc.C (Module.finBasis k k' i) : RatFunc k') := by
    conv_lhs => rw [← (Module.finBasis k k').sum_repr c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, GalAct.algebraMap_eq_C]
  rw [this]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma finrank_le_of_adjoin [FiniteDimensional k k'] (M : IntermediateField k (RatFunc k'))
    (hgen : IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤) :
    FiniteDimensional M (RatFunc k') ∧ Module.finrank M (RatFunc k') ≤ Module.finrank k k' := by
  have h := span_eq_top_of_adjoin M hgen
  refine ⟨?_, ?_⟩
  · exact ⟨h ▸ Submodule.fg_span (Set.finite_range _)⟩
  · calc Module.finrank M (RatFunc k') = Module.finrank M (⊤ : Submodule M (RatFunc k')) :=
          finrank_top _ _ |>.symm
      _ ≤ _ := by
          rw [← h]
          have := finrank_range_le_card (R := M)
            (fun i => (RatFunc.C (Module.finBasis k k' i) : RatFunc k'))
          simpa [Set.finrank] using this

lemma eq_fixed_of_adjoin_eq_top [FiniteDimensional k k'] [IsGalois k k']
    (M : IntermediateField k (RatFunc k')) (hM : M ≤ A.fixed)
    (hgen : IntermediateField.adjoin M (Set.range (RatFunc.C : k' → RatFunc k')) = ⊤) :
    M = A.fixed := by
  obtain ⟨hfin, h1⟩ := finrank_le_of_adjoin M hgen
  haveI := hfin
  haveI := finiteDimensional_fixed A
  have h2 := IntermediateField.finrank_le_of_le_left hM
  rw [finrank_fixed'] at h2
  exact IntermediateField.eq_of_le_of_finrank_eq' hM (by rw [finrank_fixed']; exact le_antisymm h1 h2)

end KLOS.Conic.Artin

end
