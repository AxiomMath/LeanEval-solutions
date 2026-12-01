module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Basic

set_option maxSynthPendingDepth 3

/-!
# Helpers for `residueEmbeds_of_embedPred`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS

namespace Link

namespace Res

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- `Γ(S, ⊤) → Γ(T, ⊤)` along `g : T ⟶ S` is a `k`-algebra map. -/
def appTopAlgHom {S T : Scheme.{u}} (g : T ⟶ S) (h : S ⟶ Spec (.of k)) (hT : T ⟶ Spec (.of k))
    (e : g ≫ h = hT) :
    letI := gammaAlg h
    letI := gammaAlg hT
    Γ(S, ⊤) →ₐ[k] Γ(T, ⊤) :=
  letI := gammaAlg h
  letI := gammaAlg hT
  { g.appTop.hom with commutes' := fun r => by subst e; rfl }

theorem dim_singleton (p : X) : topologicalKrullDim ({p} : Set X) = (0 : ℕ) := by
  apply le_antisymm
  · exact topologicalKrullDim_zero_of_discreteTopology _
  · haveI : Nonempty ({p} : Set X) := ⟨⟨p, rfl⟩⟩
    haveI : Subsingleton ({p} : Set X) := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    haveI : IrreducibleSpace ({p} : Set X) :=
      { isPreirreducible_univ :=
          Set.Subsingleton.isPreirreducible Set.subsingleton_of_subsingleton
        toNonempty := inferInstance }
    haveI : Nonempty (TopologicalSpace.IrreducibleCloseds ({p} : Set X)) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    exact Order.krullDim_nonneg

theorem appTop_bijective_of_pt {S T : Scheme.{u}} (g : T ⟶ S) [IsPreimmersion g] (t : T)
    (hT : Function.Bijective (T.Γevaluation t))
    (hS : Function.Bijective (S.Γevaluation (g t))) : Function.Bijective g.appTop.hom := by
  have hn := Scheme.Γevaluation_naturality g t
  have h1 : Function.Bijective (g.appTop ≫ T.Γevaluation t).hom := by
    rw [← hn]
    exact (residueFieldMap_bijective g t).comp hS
  have h2 : (g.appTop ≫ T.Γevaluation t).hom = (T.Γevaluation t).hom.comp g.appTop.hom := rfl
  rw [h2] at h1
  exact (Function.Bijective.of_comp_iff' hT _).1 h1

theorem fst_appTop_bijective {Z W : Set X} {p : X} (hZ : IsClosed Z) (hW : IsClosed W)
    (hZW : Z ∩ W = {p}) (hred : IsReduced (interSch Z W)) (z : redSub Z) (hz : redSubι Z z = p)
    (hbij : Function.Bijective ((redSub Z).Γevaluation z)) :
    Function.Bijective (Limits.pullback.fst (redSubι Z) (redSubι W)).appTop.hom := by
  obtain ⟨t, ht, htb⟩ := exists_pt_bijective Z W p hZ hW hZW hred
  have hz' : (Limits.pullback.fst (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub Z) t = z := by
    apply (redSubι Z).isEmbedding.injective
    rw [hz, ← ht, ιT]
    rfl
  refine appTop_bijective_of_pt
    (Limits.pullback.fst (redSubι Z) (redSubι W) : interSch Z W ⟶ redSub Z) t htb ?_
  rw [hz']
  exact hbij

end Res

end Link

end KLOS

end
