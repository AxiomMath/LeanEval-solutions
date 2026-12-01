module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicWitness
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.EtaFibreHtLine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim

set_option maxSynthPendingDepth 3

/-!
# `EtaFibreHtNon`: `W` has points outside the fibre over a base point
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules

universe u

namespace KLOS.Lsim

/-- A nonempty integral scheme smooth of relative dimension one over a field has two points. -/
theorem exists_ne_of_smooth_one {K : Type u} [Field K] {C : Scheme.{u}} [IrreducibleSpace C]
    [Nonempty C] (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] : ∃ a b : C, a ≠ b := by
  by_contra hcon
  push Not at hcon
  haveI : Subsingleton C := ⟨fun a b => hcon a b⟩
  haveI : DiscreteTopology C := ⟨eq_bot_of_singletons_open fun a => by
    convert isOpen_univ; ext z; simp [Subsingleton.elim z a]⟩
  obtain ⟨x⟩ := ‹Nonempty C›
  have hl : LocallyOfFiniteType f := by
    have := SmoothOfRelativeDimension.smooth 1 f
    infer_instance
  have h := topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_over_field 1 f x
  have h2 := topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible K C f x
  have h0 := topologicalKrullDim_zero_of_discreteTopology C
  rw [h2, h] at h0
  exact absurd h0 (by norm_num)

section

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L] {s₀ s₁ : Γ(L, ⊤)}
  {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}
  {hG : ∀ u ∈ G, IsIntegral (pencilMember L s₀ s₁ u gS) ∧
      IsLocallyNoetherian (pencilMember L s₀ s₁ u gS) ∧
      SmoothOfRelativeDimension 1 ((pencilZ L s₀ s₁ u gS).subschemeι ≫ gS) ∧
      Set.range (pencilZ L s₀ s₁ u gS).subschemeι ⊆ V}

attribute [local instance] GraphModel.instField GraphModel.instAlg

theorem GraphModel.ψW_graphOverToS_eta (P : GraphModel L s₀ s₁ gS r p V G J B hG) (u) :
    P.ψW u ≫ graphOverToS L s₀ s₁ gS P.Uo = (pencilZ L s₀ s₁ (P.par u) gS).subschemeι := by
  have h1 : P.ψW u ≫ graphOverToS L s₀ s₁ gS P.Uo = P.ψ u ≫ P.π₁ ≫ V.ι := by
    rw [GraphModel.ψW, Category.assoc, ← P.π₁_e]
  rw [h1, ← Category.assoc, P.ψ_π₁, memberToV, IsOpenImmersion.lift_fac]

/-- `W ⟶ S` does not map everything to a point. -/
theorem GraphModel.exists_pt_ne (P : GraphModel L s₀ s₁ gS r p V G J B hG) (x : S) :
    ∃ w : graphOver L s₀ s₁ gS P.Uo, graphOverToS L s₀ s₁ gS P.Uo w ≠ x := by
  obtain ⟨u⟩ := ratPt_nonempty P
  obtain ⟨hI, -, hSm, -⟩ := hG _ (P.par_mem u)
  haveI := hI
  haveI := hSm
  haveI : Nonempty (pencilMember L s₀ s₁ (P.par u) gS) := inferInstance
  obtain ⟨a, b, hab⟩ := exists_ne_of_smooth_one ((pencilZ L s₀ s₁ (P.par u) gS).subschemeι ≫ gS)
  have hinj := (pencilZ L s₀ s₁ (P.par u) gS).subschemeι.isClosedEmbedding.injective
  by_contra hcon
  push Not at hcon
  apply hab
  apply hinj
  have ha := hcon (P.ψW u a)
  have hb := hcon (P.ψW u b)
  have ea := congrArg (fun f => f a) (P.ψW_graphOverToS_eta u)
  have eb := congrArg (fun f => f b) (P.ψW_graphOverToS_eta u)
  simp only [Scheme.Hom.comp_apply] at ea eb
  rw [← ea, ← eb, ha, hb]

end

end KLOS.Lsim

end
