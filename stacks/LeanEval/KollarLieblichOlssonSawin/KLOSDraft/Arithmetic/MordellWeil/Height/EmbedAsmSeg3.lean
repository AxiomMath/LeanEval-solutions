module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsm1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg0
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedCubeRelations
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3b
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3c

set_option maxSynthPendingDepth 3

/-!
# Segre half (node `HT-3`): Künneth and values of external products

All statements here concern `N0 := extProd A ℒ = p₁^*ℒ ⊗ p₂^*ℒ` on `A × A`.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **EXTERNAL (L3, Künneth + values of external products).**  Let `s` be a `k`-spanning family of
`Γ(A, ℒ^a)`.  Then there is a `k`-spanning family `σ₂` of `Γ(A × A, (extProd ℒ)^a)` indexed by
`κ × κ` (it is `(s_i ⊠ s_j)`, transported along `(extProd ℒ)^a ≅ extProd (ℒ^a)`; spanning is the
Künneth formula `H⁰(A × A, p₁^*M ⊗ p₂^*M') = H⁰(M) ⊗ H⁰(M')`, Stacks 0FU4, see
`StacksDraft/AlgebraicGeometry/BaseChange/FlatKunneth/KunnethFlatSheaves.lean`), whose coordinates
at a rational point `(x, y)` of `A × A` are the products of the coordinates of `s` at `x` and `y`
(`(x,y)^*(p₁^*M ⊗ p₂^*M') = x^*M ⊗ y^*M'`). -/
theorem exists_segre_family [IsAbelianVariety k A] (ℒ : A.left.Modules)
    [IsInvertibleModule A.left ℒ] (a : ℕ) {κ : Type} [Fintype κ]
    (s : κ → Stacks.Bertini.globalSections k A.hom (tensorPowModule A.left ℒ (a : ℤ)))
    (hs : Submodule.span k (Set.range s) = ⊤) :
    haveI := isInvertibleModule_extProd A ℒ
    ∃ σ₂ : κ × κ → Stacks.Bertini.globalSections k (A ⊗ A).hom
        (tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ)),
      Submodule.span k (Set.range σ₂) = ⊤ ∧
      ∀ x y : 𝟙_ (Over (Spec (.of k))) ⟶ A,
        ∀ u ∈ CoordSet x.left (tensorPowModule A.left ℒ (a : ℤ))
            (fun i => (s i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))),
        ∀ w ∈ CoordSet y.left (tensorPowModule A.left ℒ (a : ℤ))
            (fun i => (s i : Γ(tensorPowModule A.left ℒ (a : ℤ), ⊤))),
          (fun p : κ × κ => u p.1 * w p.2) ∈ CoordSet (lift x y).left
            (tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ))
            (fun p => (σ₂ p : Γ(tensorPowModule (A ⊗ A).left (extProd A ℒ) (a : ℤ), ⊤))) := by
  haveI := isInvertibleModule_extProd A ℒ
  obtain ⟨e⟩ := nonempty_tensorPow_extProd_iso A ℒ (a : ℤ)
  refine ⟨fun p => seg3GS (A ⊗ A).hom (Scheme.Modules.Hom.app e.inv ⊤
    (boxS _ _ (pullbackGlobalSections (fst A A).left (tensorPowModule A.left ℒ (a : ℤ)) (s p.1))
      (pullbackGlobalSections (snd A A).left (tensorPowModule A.left ℒ (a : ℤ)) (s p.2)))), ?_, ?_⟩
  · exact span_range_app_inv (A ⊗ A).hom e _ (kunneth_H0_span_of_isQuasicoherent A _ s hs)
  · intro x y u hu w hw
    have hx : (lift x y).left ≫ (fst A A).left = x.left := by
      rw [← Over.comp_left, lift_fst]
    have hy : (lift x y).left ≫ (snd A A).left = y.left := by
      rw [← Over.comp_left, lift_snd]
    rw [← hx] at hu
    rw [← hy] at hw
    exact coordSet_of_iso (lift x y).left e _
      (boxS_mem_coordSet (lift x y).left (fst A A).left (snd A A).left (tensorPowModule A.left ℒ (a : ℤ)) (tensorPowModule A.left ℒ (a : ℤ)) _ _ hu hw)

end KLOS.MordellWeil.Height.Asm

end
