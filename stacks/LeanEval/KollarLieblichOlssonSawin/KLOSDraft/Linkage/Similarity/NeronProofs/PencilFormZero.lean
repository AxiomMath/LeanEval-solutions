module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal

set_option maxSynthPendingDepth 3

/-!
# `pencilFormZero` for the forms `X₀` (up to a unit) and `X₀ - u X₁`

Stalkwise: with germs `s₀ = a e`, `s₁ = b e` in a stalk basis `e`, the form `g` cuts out the points
where `g(a, -b) ∈ 𝔪_x`.  For `g ~ X₀` this is `a ∈ 𝔪_x` (the zero set of `s₀`), and for
`g = X₀ - u X₁` it is `a + u b ∈ 𝔪_x` (the zero set of `s₀ + u s₁`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.SheafOfModules Stacks.Divisors

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim.PencilFormZero

variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]

theorem pencilFormZero_of_associated' (s₀ s₁ : Γ(L, ⊤))
    (g : MvPolynomial (Fin 2) K) (hg : Associated g (MvPolynomial.X 0)) :
    KLOS.pencilFormZero L s₀ s₁ gS g = zeroSetOf L s₀ := by
  obtain ⟨w, hw⟩ := hg
  obtain ⟨c, hcu, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 w.isUnit
  have hc0 : c ≠ 0 := hcu.ne_zero
  have hgC : g = MvPolynomial.C c⁻¹ * MvPolynomial.X 0 := by
    have h1 : g * MvPolynomial.C c = MvPolynomial.X 0 := by rw [← hc]; exact hw
    have h2 : (MvPolynomial.C c : MvPolynomial (Fin 2) K) * MvPolynomial.C c⁻¹ = 1 := by
      rw [← MvPolynomial.C_mul, mul_inv_cancel₀ hc0, map_one]
    calc g = g * (MvPolynomial.C c * MvPolynomial.C c⁻¹) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h1, mul_comm]
  have hgh : g.IsHomogeneous 1 := by
    rw [hgC]; exact MvPolynomial.isHomogeneous_C_mul_X c⁻¹ 0
  ext x
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb g 1 hgh, mem_zeroSetOf_iff_of_basis s₀ x e he a ha,
    hgC]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  have hu : IsUnit (stalkAlg gS x c⁻¹) := (isUnit_iff_ne_zero.2 (inv_ne_zero hc0)).map _
  rw [Ideal.unit_mul_mem_iff_mem _ hu]
  rfl

theorem pencilFormZero_linear' (s₀ s₁ : Γ(L, ⊤)) (u : K) :
    KLOS.pencilFormZero L s₀ s₁ gS
        (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1) =
      zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) := by
  have hgh : (MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 0).sub (MvPolynomial.isHomogeneous_C_mul_X u 1)
  ext x
  obtain ⟨e, a, b, he, ha, hb⟩ := exists_stalkBasis_data s₀ s₁ x
  have hs : (L.presheaf.Γgerm x).hom (KLOS.pencilSec L s₀ s₁ u gS) =
      (a + stalkAlg gS x u * b) • e := by
    unfold KLOS.pencilSec
    rw [map_add, ha, Stacks.ModuleStalk.Γgerm_smul, hb, smul_smul, add_smul]
    rfl
  rw [mem_pencilFormZero_iff s₀ s₁ x e he a b ha hb _ 1 hgh,
    mem_zeroSetOf_iff_of_basis _ x e he _ hs]
  simp [sub_eq_add_neg]

end KLOS.Lsim.PencilFormZero

end
