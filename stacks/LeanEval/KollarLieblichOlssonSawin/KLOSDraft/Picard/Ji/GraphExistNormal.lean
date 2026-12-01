module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.GraphExistDefs
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

set_option maxSynthPendingDepth 3

/-!
# Ji S0: normality of the graph normalisation
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

universe u

namespace KLOS.Ji.Abstract

variable {k : Type u} [Field k] {X P : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {g : P ⟶ Spec (.of k)} {U : X.Opens} {φ : (U : Scheme.{u}) ⟶ P}

theorem isNormalRing_integralClosure_of_domain (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain B] [IsIntegrallyClosed B] : IsNormalRing (integralClosure A B) := by
  have : IsIntegrallyClosed (integralClosure A B) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn
      (R := integralClosure A B) (S := B)
  exact IsNormalRing.of_isIntegrallyClosed _

theorem isIntegrallyClosed_sections_of_normal (Z : Scheme.{u}) [IsIntegral Z] [IsNormal Z]
    (W : Z.Opens) [Nonempty W] : IsDomain Γ(Z, W) ∧ IsIntegrallyClosed Γ(Z, W) := by
  have : IsIntegral W.toScheme := inferInstance
  have h1 : IsIntegrallyClosed Γ(W.toScheme, ⊤) := normal_globalSections W.toScheme
  have e : Γ(W.toScheme, ⊤) ≃+* Γ(Z, W) := (Scheme.Opens.topIso W).commRingCatIsoToRingEquiv
  have : IsDomain Γ(W.toScheme, ⊤) := inferInstance
  exact ⟨e.symm.toMulEquiv.isDomain _, (IsIntegrallyClosed.of_equiv e : _)⟩

/-- The normalisation of `X ×_k P` in a normal integral `U` is normal.  (Locally over an affine
`V ⊆ X ×_k P`, `Γ(X', fromNormalization⁻¹ V)` is the integral closure of `Γ(V)` in the normal
domain `Γ(U, h⁻¹ V)`, hence a normal domain; use `normalizationObjIso`, and cover `X'` by the
`V` with `h⁻¹ V` nonempty: `toNormalization` is dominant.) -/
theorem isNormal_graphNorm [IsProper f] [IsProper g] (hφ : U.ι ≫ f = φ ≫ g)
    [IsIntegral (U : Scheme.{u})] [IsNormal (U : Scheme.{u})] : IsNormal (graphNorm hφ) := by
  have := quasiCompact_graphHom hφ
  have := quasiSeparated_graphHom hφ
  let h := graphHom hφ
  have key : IsNormal (h.normalization) := by
    have H : IsNormal h.normalization ↔
        ∃ (I : Type u) (V : I → h.normalization.affineOpens),
          IsOpenCover (fun i ↦ (V i : h.normalization.Opens)) ∧
            ∀ i, IsNormalRing Γ(h.normalization, V i) :=
      (isNormal_tfae _).out 1 3
    refine H.mpr ⟨{V : (pullback f g).affineOpens // Nonempty (h ⁻¹ᵁ V.1)},
      fun V ↦ ⟨h.fromNormalization ⁻¹ᵁ V.1.1, ?_⟩, IsOpenCover.mk ?_, fun V ↦ ?_⟩
    · rw [Scheme.Hom.fromNormalization_preimage]
      have : IsAffine (h.normalizationOpenCover.X V.1) :=
        inferInstanceAs (IsAffine (Spec _))
      have : IsOpenImmersion (h.normalizationOpenCover.f V.1) := h.normalizationOpenCover.map_prop V.1
      exact isAffineOpen_opensRange (h.normalizationOpenCover.f V.1)
    · refine top_unique fun z _ ↦ ?_
      obtain ⟨_, ⟨W, hW, rfl⟩, hzW, -⟩ :=
        (pullback f g).isBasis_affineOpens.exists_subset_of_mem_open
          (Set.mem_univ (h.fromNormalization z)) isOpen_univ
      have hne : Nonempty (h ⁻¹ᵁ W) := by
        have hopen : IsOpen (h.fromNormalization ⁻¹ᵁ W : Set h.normalization) :=
          (h.fromNormalization ⁻¹ᵁ W).isOpen
        obtain ⟨x, hmem⟩ := h.toNormalization.denseRange.exists_mem_open hopen ⟨z, hzW⟩
        refine ⟨⟨x, ?_⟩⟩
        change h x ∈ (W : Set _)
        rw [← Scheme.Hom.toNormalization_fromNormalization h]
        exact hmem
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hne⟩, hzW⟩
    · have hV := V.1.2
      obtain ⟨i⟩ := V.2
      have hn : Nonempty (h ⁻¹ᵁ V.1.1) := ⟨i⟩
      obtain ⟨hd, hc⟩ := isIntegrallyClosed_sections_of_normal (U : Scheme.{u}) (h ⁻¹ᵁ V.1.1)
      letI := (h.app V.1.1).hom.toAlgebra
      have := isNormalRing_integralClosure_of_domain Γ(pullback f g, V.1.1) Γ(U, h ⁻¹ᵁ V.1.1)
      exact IsNormalRing.congr (h.normalizationObjIso V.1.2).commRingCatIsoToRingEquiv.symm this
  exact key

end KLOS.Ji.Abstract

end
