module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicV
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicOpen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicMrow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective

set_option maxSynthPendingDepth 3



/-!
# `PicHBase`: basic facts used in the `H1`–`H5` computation
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

attribute [local instance] schemePicardGroupAddCommGroup GraphModel.instField GraphModel.instAlg

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}


variable {hS : NPVar S K gS} [IsIntegral S] [IsLocallyNoetherian S]
  (hdim : topologicalKrullDim S = 2)
  [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (hp : Function.Injective p) (hpc : ∀ i, IsClosed ({p i} : Set S))
  (hbase : zeroSetOf L s₀ ∩ zeroSetOf L s₁ = Set.range p)
  (hV : (V : Set S) = {x | IsRegularLocalRing (S.presheaf.stalk x)})
  (hGcof : Gᶜ.Finite)
  (hBsub : ∀ j, ∃ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree ∧ Irreducible g ∧
      closure {(B j).1} ⊆ pencilFormZero L s₀ s₁ gS g)
  (hBcomp : ∀ g : MvPolynomial (Fin 2) K, g.IsHomogeneous g.totalDegree → Irreducible g →
      ¬ IsIrreducible (pencilFormZero L s₀ s₁ gS g) →
      ∀ y : CodimOne S, IsMinPt (pencilFormZero L s₀ s₁ gS g) y.1 → ∃ j, B j = y)
  (hBirr : ∃ (j : J) (u : K), closure {(B j).1} = zeroSetOf L (pencilSec L s₀ s₁ u gS))


/-- `W` is noetherian (quasi-compact: `Γ ⊂ 𝔸¹_S` is finite type over the proper `S`, and `U₀` is
quasi-compact). -/
theorem GraphModel.isNoetherian_W [IsNoetherian S] (P : GraphModel L s₀ s₁ gS r p V G J B hG)
    [IsIntegral (graphOver L s₀ s₁ gS P.Uo)] [IsLocallyNoetherian (graphOver L s₀ s₁ gS P.Uo)] :
    IsNoetherian (graphOver L s₀ s₁ gS P.Uo) := by
  haveI : QuasiCompact gS := inferInstance
  haveI : QuasiCompact (AffineSpace.map PUnit.{u+1} gS) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (AffineSpace.isPullback_map gS).flip ‹_›
  haveI : QuasiCompact (graphToLine L s₀ s₁ gS) := by
    unfold graphToLine; infer_instance
  haveI : IsLocallyNoetherian 𝔸(PUnit.{u+1}; Spec (.of K)) := by
    haveI : LocallyOfFiniteType (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian (𝔸(PUnit.{u+1}; Spec (.of K)) ↘ Spec (.of K))
  haveI : IsNoetherian 𝔸(PUnit.{u+1}; Spec (.of K)) := {}
  have hc : IsCompact (P.Uo : Set 𝔸(PUnit.{u+1}; Spec (.of K))) := by
    haveI : TopologicalSpace.NoetherianSpace 𝔸(PUnit.{u+1}; Spec (.of K)) := inferInstance
    exact TopologicalSpace.NoetherianSpace.isCompact _
  haveI : CompactSpace (graphOver L s₀ s₁ gS P.Uo) :=
    isCompact_iff_compactSpace.1 ((graphToLine L s₀ s₁ gS).isCompact_preimage hc)
  exact {}

/-- The generic point of an integral scheme does not lie in the closure of the generic point of a
prime divisor. -/
theorem genericPoint_notMem_closure_primeDivisor {X : Scheme.{u}} [IsIntegral X]
    (b : PrimeDivisor X) : genericPoint X ∉ closure {b.genericPoint} := by
  intro h
  have h1 : b.genericPoint ⤳ genericPoint X := specializes_iff_mem_closure.2 h
  have h2 : genericPoint X ⤳ b.genericPoint := (genericPoint_spec X).specializes trivial
  have h3 : b.genericPoint = genericPoint X := (h1.antisymm h2).eq
  have hmax : IsMax b.genericPoint := by
    rw [h3]; exact fun y _ => (genericPoint_spec X).specializes trivial
  have := b.coheight_genericPoint
  rw [Order.coheight_eq_zero.2 hmax] at this
  exact absurd this (by simp)

end

end KLOS.Lsim

end
