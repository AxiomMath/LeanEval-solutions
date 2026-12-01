module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.Graph
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistNormal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistIso
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistProper
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# Ji, S0: existence of the normalised graph closure

Proof of `KLOS.Ji.exists_graphClosure` (Ji Lemma 3.2), as `exists_graphClosure'`: `X'` is the
normalisation of `X ×_k ℙᵐ` in the open `U = X ∖ B` (relative normalisation of the graph morphism
`(ι, φ_U) : U ⟶ X ×_k ℙᵐ`), see `GraphExistDefs.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
  {m : ℕ} (σ : Fin (m + 1) → Γ(L, ⊤)) [Stacks.Ample.IsInvertibleModule X L]

/-- **(a) Existence of the normalised graph closure** (proof of `exists_graphClosure`). -/
theorem exists_graphClosure' (hX : NPVar X k f) [IsIntegral X] [IsLocallyNoetherian X]
    (hm : 2 ≤ m) (hdim : topologicalKrullDim X = (m + 1 : ℕ))
    (hBfin : (baseLocus σ).Finite)
    (hBreg : ∀ x ∈ baseLocus σ, IsRegularLocalRing (X.presheaf.stalk x))
    [IsDominant (graphMap σ f)] :
    ∃ (X' : Scheme.{u}) (p : X' ⟶ X)
      (q : X' ⟶ projectiveSpaceOver m (Spec (.of k))),
      IsGraphClosure σ f X' p q ∧ IsDominant q ∧
      topologicalKrullDim (q.fiber (genericPoint _)) = 1 := by
  have hfp : IsProper f := isProper_of_isProjectiveHom hX.proj
  have hgp : IsProper (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) :=
    isProper_projectiveSpaceOver m _
  have hφ : (baseFreeOpen σ).ι ≫ f =
      graphMap σ f ≫ (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) :=
    (Stacks.ProjectiveFromSections.toProjectiveSpaceOver_fst _ _ _).symm
  haveI : Nonempty ((baseFreeOpen σ : X.Opens) : Scheme.{u}) := by
    have h := (graphMap σ f).denseRange.nonempty_iff
    have hP : Nonempty (projectiveSpaceOver m (Spec (.of k))) := inferInstance
    exact h.mpr hP
  haveI : IsIntegral ((baseFreeOpen σ : X.Opens) : Scheme.{u}) := inferInstance
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI : IsNormal ((baseFreeOpen σ : X.Opens) : Scheme.{u}) := inferInstance
  haveI := hfp
  haveI := hgp
  have hiso := Abstract.isIso_graphNormP_restrict hφ
  have hcompat := Abstract.graphNorm_compat hφ
  haveI : IsIntegral (Abstract.graphNorm hφ) :=
    show IsIntegral (Abstract.graphHom hφ).normalization from inferInstance
  haveI := Abstract.isNormal_graphNorm hφ
  have hqdom : IsDominant (Abstract.graphNormQ hφ) := by
    refine ⟨?_⟩
    have h1 : DenseRange (graphMap σ f) := (graphMap σ f).denseRange
    rw [← hcompat] at h1
    refine Dense.mono ?_ h1
    rintro _ ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  refine ⟨Abstract.graphNorm hφ, Abstract.graphNormP hφ, Abstract.graphNormQ hφ,
    ⟨inferInstance, isNormalScheme_of_isNormal _,
      Abstract.isProper_graphNormP hφ, Abstract.isProper_graphNormQ hφ, hiso, hcompat, ?_, ?_⟩,
    hqdom, ?_⟩
  · exact Abstract.graphNormQ_comp hφ
  · exact Abstract.isFinite_graphNorm_lift hφ (Abstract.graphNormQ_comp hφ).symm
  · haveI : IsProper (Abstract.graphNormP hφ) := Abstract.isProper_graphNormP hφ
    haveI : IsProper (Abstract.graphNormP hφ ≫ f) := inferInstance
    haveI : IsDominant (Abstract.graphNormQ hφ) := hqdom
    haveI : IsIntegral (projectiveSpaceOver m (Spec (.of k))) := inferInstance
    have hU : Nonempty ((baseFreeOpen σ : X.Opens) : Scheme.{u}) := inferInstance
    let V : (Abstract.graphNorm hφ).Opens := Abstract.graphNormP hφ ⁻¹ᵁ baseFreeOpen σ
    let e : (V : Scheme.{u}) ≅ ((baseFreeOpen σ : X.Opens) : Scheme.{u}) := by
      haveI := hiso
      exact asIso (Abstract.graphNormP hφ ∣_ baseFreeOpen σ)
    have hV : Nonempty V := by
      obtain ⟨x⟩ := hU
      exact ⟨e.inv x⟩
    have hdV : topologicalKrullDim V = topologicalKrullDim (baseFreeOpen σ : X.Opens) :=
      (Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq
    have hdX' : topologicalKrullDim (Abstract.graphNorm hφ) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
      rw [← Abstract.topologicalKrullDim_open_eq (Abstract.graphNormP hφ ≫ f) V hV, hdV,
        Abstract.topologicalKrullDim_open_eq f (baseFreeOpen σ) hU, hdim]
    rw [Abstract.topologicalKrullDim_generic_fibre (Abstract.graphNormP hφ ≫ f)
      (projectiveSpaceOver m (Spec (.of k)) ↘ Spec (.of k)) (Abstract.graphNormQ hφ)
      (Abstract.graphNormQ_comp hφ) hdX' (Abstract.topologicalKrullDim_projectiveSpaceOver_field m)
      (by omega)]
    have : m + 1 - m = 1 := by omega
    rw [this]
    rfl

end KLOS.Ji

end
