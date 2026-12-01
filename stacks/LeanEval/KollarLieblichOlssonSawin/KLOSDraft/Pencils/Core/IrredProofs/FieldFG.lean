module

public import StacksFrontier.RingTheory.GeometricallyIrreducible.SeparableClosure
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.RingTheory.EssentialFiniteness

set_option maxSynthPendingDepth 3

/-!
# A subfield of finite transcendence degree of a finitely generated field extension is
finitely generated (char 0)
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Irred

open IntermediateField

theorem fg_of_trdeg_lt {k K : Type u} [Field k] [Field K] [Algebra k K] [CharZero k]
    [Algebra.EssFiniteType k K] (F : IntermediateField k K)
    (h : Algebra.trdeg k F < Cardinal.aleph0) : F.FG := by
  haveI : FinTrdeg k F := finTrdeg_iff_trdeg.mpr h
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis k F
  let LF : IntermediateField k F := adjoin k (s : Set F)
  have hLalg : Algebra.IsAlgebraic LF F := by
    have h1 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range ((↑) : s → F))) F := hs.isAlgebraic
    have hr : Set.range ((↑) : s → F) = (s : Set F) := by ext y; simp
    rw [hr] at h1
    exact isAlgebraic_adjoin_iff_top.mpr h1
  let L : IntermediateField k K := LF.map F.val
  have hL : L = adjoin k (F.val '' (s : Set F)) := adjoin_map _ _ _
  have hLF : L ≤ F := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  let e : LF ≃ₐ[k] L := LF.equivMap F.val
  have halg : ∀ x ∈ F, IsAlgebraic L x := by
    intro x hx
    obtain ⟨p, hp0, hp⟩ := hLalg.isAlgebraic (⟨x, hx⟩ : F)
    refine ⟨p.map e.toRingHom, (Polynomial.map_ne_zero_iff e.injective).mpr hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap L K).comp e.toRingHom = F.val.toRingHom.comp (algebraMap LF F) := rfl
    rw [this]
    change Polynomial.eval₂ ((F.val.toRingHom).comp (algebraMap LF F)) (F.val.toRingHom (⟨x, hx⟩ : F)) p = 0
    rw [← Polynomial.hom_eval₂]
    have hp' : Polynomial.eval₂ (algebraMap LF F) (⟨x, hx⟩ : F) p = 0 := hp
    rw [hp']
    simp
  haveI : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hfin : Module.Finite L (separableClosure L K) :=
    part2 L K (IntermediateField.fg_top L K)
  let F' : IntermediateField L K := IntermediateField.extendScalars hLF
  have hle : F' ≤ separableClosure L K := by
    intro x hx
    rw [mem_separableClosure_iff]
    exact PerfectField.separable_of_irreducible
      (minpoly.irreducible (halg x hx).isIntegral)
  haveI : Module.Finite L F' :=
    Module.Finite.of_injective (IntermediateField.inclusion hle).toLinearMap
      (IntermediateField.inclusion_injective hle)
  haveI : Algebra.EssFiniteType L F' := inferInstance
  obtain ⟨T, hT⟩ := IntermediateField.essFiniteType_iff.mp this
  rw [IntermediateField.fg_def]
  refine ⟨(F.val '' (s : Set F)) ∪ (T : Set K), ((s.finite_toSet.image _).union T.finite_toSet), ?_⟩
  rw [← adjoin_adjoin_left, ← hL, hT]
  rfl

end KLOS.Irred

end
