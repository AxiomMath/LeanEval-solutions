module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3a
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmKun3

set_option maxSynthPendingDepth 3

/-!
# Künneth for `H⁰` and transport of spanning families (node `HT-3`, Segre half)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height.Asm

universe u

section Span

variable {k : Type u} [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) {N N' : Y.Modules}

/-- A global section, regarded in the `k`-module of global sections. -/
abbrev seg3GS (f : Y ⟶ Spec (.of k)) {N : Y.Modules} (x : Γ(N, ⊤)) :
    Stacks.Bertini.globalSections k f N := x

/-- A spanning family of `Γ(N')` is carried to a spanning family of `Γ(N)` by an isomorphism
`e : N ≅ N'` (`Γ(e⁻¹)` is `k`-linear because it is `Γ(Y, 𝒪_Y)`-linear). -/
theorem span_range_app_inv (e : N ≅ N') {J : Type*}
    (τ : J → Stacks.Bertini.globalSections k f N')
    (h : Submodule.span k (Set.range τ) = ⊤) :
    Submodule.span k (Set.range fun i =>
      seg3GS f (Scheme.Modules.Hom.app e.inv ⊤ (τ i))) = ⊤ := by
  let g : Stacks.Bertini.globalSections k f N' →ₗ[k] Stacks.Bertini.globalSections k f N :=
    ((ModuleCat.restrictScalars (Stacks.Bertini.baseRingHom k f)).map (e.inv.val.app (op ⊤))).hom
  have hg : ∀ x, g x = seg3GS f (Scheme.Modules.Hom.app e.inv ⊤ x) := fun x => rfl
  have hsurj : Function.Surjective g := by
    intro y
    refine ⟨seg3GS f (Scheme.Modules.Hom.app e.hom ⊤ y), ?_⟩
    rw [hg]
    exact AlgebraicGeometry.SectionsEqualizer.moduleIso_hom_inv_app e.symm y
  have : (Set.range fun i =>
      seg3GS f (Scheme.Modules.Hom.app e.inv ⊤ (τ i))) = g '' Set.range τ := by
    rw [← Set.range_comp]
    rfl
  rw [this, ← LinearMap.map_span, h, Submodule.map_top, LinearMap.range_eq_top.2 hsurj]

end Span

section Kunneth

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- **Künneth formula for `H⁰`, quasi-coherent case (Stacks Tag 0BED / 0FU4), proved.**  Let `M`
be a quasi-coherent `𝒪_A`-module on an abelian variety `A` over a field `k` (only
quasi-compactness and separatedness of `A` are used) and let `s_j` be a `k`-spanning family of
`Γ(A, M)`.  Then the external products `s_i ⊠ s_j = p₁^* s_i ⊗ p₂^* s_j` span
`Γ(A × A, p₁^*M ⊗ p₂^*M)` over `k`.

Proof (see `EmbedAsmKun1/2/3.lean`): the Čech Künneth formula
`Stacks.CechKunneth.bijective_kunnethMap` in degree `0` for the product of two finite affine
covers, together with `Stacks.CechKunneth.bijective_boxMap_app`, shows that every global section
of `p₁^*M ⊗ p₂^*M` is a finite sum of external products of global sections; the external product
is `k`-bilinear. -/
theorem kunneth_H0_span_of_isQuasicoherent [IsAbelianVariety k A] (M : A.left.Modules)
    [M.IsQuasicoherent] {J : Type*} [Finite J]
    (s : J → Stacks.Bertini.globalSections k A.hom M)
    (hs : Submodule.span k (Set.range s) = ⊤) :
    Submodule.span k (Set.range fun p : J × J =>
      (seg3GS (A ⊗ A).hom (boxS _ _ (pullbackGlobalSections (fst A A).left M (s p.1))
        (pullbackGlobalSections (snd A A).left M (s p.2))) :
        Stacks.Bertini.globalSections k (A ⊗ A).hom (extProd A M))) = ⊤ := by
  haveI : CompactSpace A.left := Kun.compactSpace_left A
  haveI := Kun.isAffineHom_diagonal A
  have h := Kun.span_extSec A.hom M s hs
  have e : (fun p : J × J => (seg3GS (A ⊗ A).hom (boxS _ _
        (pullbackGlobalSections (fst A A).left M (s p.1))
        (pullbackGlobalSections (snd A A).left M (s p.2))) :
        Stacks.Bertini.globalSections k (A ⊗ A).hom (extProd A M))) =
      fun p : J × J => Kun.toGS k ((A ⊗ A).hom)
        (Kun.extSec A.hom A.hom M M (s p.1 : Γ(M, ⊤)) (s p.2 : Γ(M, ⊤))) :=
    funext fun p => congrArg (Kun.toGS k _) (Kun.boxS_eq_extSec A M _ _)
  rw [e]
  exact h

end Kunneth

end KLOS.MordellWeil.Height.Asm

end
