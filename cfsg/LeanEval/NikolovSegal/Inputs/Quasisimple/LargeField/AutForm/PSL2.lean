module

public import CFSG.LocalAnalysis.ComponentInitial.LinearTwoOuterOrder
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields

/-!
# Aut-form for `PSL_2(K)` (node `lf-autform`)

Corpus: `semilinearAction_surjective` (`PΓL_2(K) → Aut PSL_2(K)` is onto, all finite `K`).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueSchreierLinearTwo CFSG.GorensteinWalter

/-- Standard automorphisms of `PSL_2(K)`: `conj diag(t,1)` times a field automorphism.  They
normalise the upper triangular Borel subgroup and the diagonal torus. -/
@[expose] def psl2Std (K : Type) [Field K] : Set (MulAut (PSL2 K)) :=
  {γ | ∃ (t : Kˣ) (σ : K ≃+* K),
    γ = pglAction K (Matrix.ProjGenLinGroup.mk (diagonalGL K t)) * psl2FieldAut K σ}

/-- Every automorphism of `PSL_2(K)` is inner times a diagonal × field automorphism. -/
theorem af_psl2_std_form (K : Type) [Field K] [Finite K] (β : MulAut (PSL2 K)) :
    ∃ γ ∈ psl2Std K, ∃ g : PSL2 K, β = MulAut.conj g * γ := by
  obtain ⟨x, rfl⟩ := semilinearAction_surjective K β
  rw [← SemidirectProduct.inl_left_mul_inr_right x, map_mul, semilinearAction_inl,
    semilinearAction_inr]
  obtain ⟨M, hM⟩ := Matrix.ProjGenLinGroup.mk_surjective x.left
  set t := Matrix.GeneralLinearGroup.det M with ht
  set B := M * (diagonalGL K t)⁻¹ with hB
  have hdet : Matrix.GeneralLinearGroup.det B = 1 := by
    rw [hB, map_mul, map_inv, diagonalGL_det, ht]; simp
  have hsq : IsSquare ((B.det : Kˣ) : K) := ⟨1, by rw [hdet]; simp⟩
  obtain ⟨g, hg⟩ : ∃ g : PSL2 K, Matrix.ProjectiveSpecialLinearGroup.toPGL g =
      Matrix.ProjGenLinGroup.mk B := by
    have := (pgl2_mk_mem_psl2_range_iff_det_isSquare B).mpr hsq
    exact this
  refine ⟨_, ⟨t, x.right, rfl⟩, g, ?_⟩
  have hM' : Matrix.ProjGenLinGroup.mk M = Matrix.ProjGenLinGroup.mk B *
      Matrix.ProjGenLinGroup.mk (diagonalGL K t) := by
    rw [← map_mul, hB]; simp
  rw [← hM, hM', map_mul, ← hg, pglAction_toPGL, mul_assoc]

end NikolovSegal.Quasisimple.LargeField.AutForm
