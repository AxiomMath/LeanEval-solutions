module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123ConcFinker
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.E123SpreadTrace
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.LangNeronAlg

set_option maxSynthPendingDepth 3

/-!
# `lang_neron_trace` from the descent nodes E0, E1 and the proved bookkeeping E3
(see `blueprint/B-LNT-E123.md`).  Same statement as `KLOS.MordellWeil.lang_neron_trace`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  CartesianMonoidalCategory TensorProduct KLOS.Neron.Spec KLOS.Descent KLOS.MordellWeil.Weak

universe u

namespace KLOS.Descent.E123

/-- **Fallback form** (no Galois descent of `B`): Mordell–Weil for `K` from Mordell–Weil for the
finite extensions of `F`, via E0, the field tower, the spreading node `S` and the proved E3. -/
theorem lang_neron_fg_of_nodes (F K : Type u) [Field F] [Field K] [CharZero K] [Algebra F K]
    [Algebra.EssFiniteType F K] (hF : algebraicClosure F K = ⊥) (htr : Algebra.trdeg F K = 1)
    (hfin : ∀ (F' : Type u) [Field F'] [Algebra F F'] [Module.Finite F F']
      (B : Over (Spec (.of F'))) [GrpObj B] [IsCommMonObj B] [IsAbelianVariety F' B],
      AddGroup.FG (Pts B F'))
    (A : Over (Spec (.of K))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety K A] :
    AddGroup.FG (Pts A K) := by
  haveI : CharZero F := (algebraMap F K).charZero
  obtain ⟨K', _, _, _, _, _, _, hK', hext, _, htr'⟩ :=
    exists_regular_tower F K (AlgebraicClosure F) hF htr
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  haveI : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap
    (algebraMap F (AlgebraicClosure F)).injective
  haveI := isCommMonObj_baseChange A K'
  haveI := isAbelianVariety_baseChange A K'
  obtain ⟨B', _, _, _, τ', _, hinj', hfg'⟩ :=
    lang_neron_bar_weak (AlgebraicClosure F) K' htr' ((baseChangeFun K K').obj A)
  obtain ⟨F₂, hF₂, B₂, _, _, _, e, he⟩ :=
    spread_trace_pair (F := F) (K := K) (AlgebraicClosure F) K' hK' A B' τ'
  haveI : Module.Finite F F₂ := hF₂
  haveI : IsAlgClosure F₂ (AlgebraicClosure F) :=
    IsAlgClosure.mk (IsAlgClosure.isAlgClosed F) (Algebra.IsAlgebraic.tower_top (K := F) F₂)
  let θ : Pts B₂ (AlgebraicClosure F) →+ Pts A K' :=
    ((ptsBaseChange K' A).toAddMonoidHom.comp (trF τ')).comp e.toAddMonoidHom
  have hker : Finite θ.ker := by
    haveI : Finite (trF τ').ker := hinj'
    refine Finite.of_injective (fun x : θ.ker => (⟨e x.1, ?_⟩ : (trF τ').ker)) ?_
    · have h : (ptsBaseChange K' A) (trF τ' (e x.1)) = 0 := x.2
      exact (map_eq_zero_iff _ (ptsBaseChange K' A).injective).1 h
    · intro a b h
      exact Subtype.ext (e.injective (congrArg Subtype.val h))
  have hrange : (trF τ').range.map (ptsBaseChange K' A).toAddMonoidHom = θ.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      obtain ⟨b, rfl⟩ := e.surjective x
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨_, ⟨e b, rfl⟩, rfl⟩
  have hfg : AddGroup.FG (Pts A K' ⧸ θ.range) := by
    refine KLOS.MordellWeil.LN.addGroup_fg_of_equiv ?_ hfg'
    exact QuotientAddGroup.congr _ _ (ptsBaseChange K' A) hrange
  exact fg_of_spread_finker (F₂ := F₂) (B₂ := B₂) (AlgebraicClosure F) K'
    (fun σ => by
      obtain ⟨σ', h⟩ := hext (σ.restrictScalars F)
      exact ⟨σ', h⟩)
    θ hker he hfg (hfin F₂ B₂)

end KLOS.Descent.E123

end
