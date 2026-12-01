module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.Cutout
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.EmbeddingExt
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Geometry
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearEquivalence.Degree

set_option maxSynthPendingDepth 3

/-!
# The classical degree / cut-out theorem (N1.1 + N1.2), EXTERNAL
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits Stacks.ProjectiveCohomology

universe u

namespace KLOS.Chow.N1.Calc

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} {m : ℕ}

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **(E, EXTERNAL / classical.)** There is a closed immersion `ι : X ↪ ℙ^m_k` (given by sections of
a power `L^{m₀}` of the ample bundle `L`, so `ι^*O(1) = L^{m₀}` and
`deg_{O(1)} D_y = m₀^d deg_L D_y ≤ m₀^d N`) and a degree `t` (`t = max(1, m₀^d N)`) such that, for
`y ∈ S`, every geometric component of `D_y ⊗ Ω` (`Ω` algebraically closed) is cut out by the
degree-`t` hypersurfaces containing it (a variety of degree `δ` in `ℙ^m_Ω` is cut out by
hypersurfaces of degree `δ`, hence also of any degree `t ≥ δ`; `deg Γ ≤ deg (D_y ⊗ Ω) = deg D_y`). -/
theorem exists_embedding_cutout (hX : NPVar X k f) [IsProper f] (d : ℕ)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (L : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (hL : Scheme.Modules.IsAmple X L)
    (S : Set (CodimOne X)) (N : ℤ) (hdeg : ∀ y ∈ S, KLOS.degree k f d L y ≤ N) :
    ∃ (m : ℕ) (ι : X ⟶ PS m k) (_ : IsClosedImmersion ι) (hf : f = ι ≫ projModelToSpec k m) (t : ℕ),
      FormCutout ι hf t S := by
  obtain ⟨m, ι, hι, hf, m₀, hm₀, hδ⟩ := Emb.exists_very_ample_embedding hX d hdX L hL
  refine ⟨m, ι, hι, hf, max 1 (((m₀ : ℤ) ^ d * N).toNat), fun Ω _ _ _ y hy Γ hΓ => ?_⟩
  obtain ⟨δ, hδ1, hδ2⟩ := hδ y
  refine Emb.cutout_of_degree hX d hdX ι hι hf y δ hδ1 _ ?_ Ω Γ hΓ
  refine max_le_max le_rfl ?_
  have h1 : (δ : ℤ) ≤ (m₀ : ℤ) ^ d * N := by
    rw [hδ2]; exact mul_le_mul_of_nonneg_left (hdeg y hy) (by positivity)
  omega

end KLOS.Chow.N1.Calc

end
