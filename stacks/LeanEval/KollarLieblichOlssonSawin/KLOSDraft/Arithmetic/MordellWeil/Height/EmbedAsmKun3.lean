module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmKun2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmSeg3a
public import StacksFrontier.AlgebraicGeometry.FibreProductAffineChart.GlobalBoxSections

set_option maxSynthPendingDepth 3

/-!
# Künneth-type sections on `A ×_k A`

For an abelian variety `A` over a field `k`, basic facts (compactness, affine diagonal) and the
algebraic properties (additivity, `k`-bilinearity, vanishing) of the external product of global
sections `extSec` on `A ×_k A`, together with the statement that pure external products span
the global sections. This feeds the Künneth step in the height embedding (`EmbedAsm*`).

## Main results
* `KLOS.MordellWeil.Height.Asm.Kun.compactSpace_left` : an abelian variety is compact.
* `KLOS.MordellWeil.Height.Asm.Kun.isAffineHom_diagonal` : its diagonal is an affine morphism.
* `KLOS.MordellWeil.Height.Asm.Kun.boxS_eq_extSec` : the box product `boxS` agrees with `extSec`.
* `KLOS.MordellWeil.Height.Asm.Kun.extSec_add_left` : additivity of `extSec` (and the
  analogous `_right`, `smul`, `zero` variants).
* `KLOS.MordellWeil.Height.Asm.Kun.span_extSec` : external products of sections span.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  Stacks.Ample Limits Stacks.CechKunneth

namespace KLOS.MordellWeil.Height.Asm.Kun

universe u

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

theorem compactSpace_left [IsAbelianVariety k A] : CompactSpace A.left :=
  compactSpace_of_irreducibleSpace_grpObj k A

theorem isAffineHom_diagonal [IsAbelianVariety k A] :
    IsAffineHom (pullback.diagonal (terminal.from A.left)) := by
  have : IsSeparated (terminal.from A.left) := by
    have : terminal.from A.left = A.hom ≫ terminal.from _ := Subsingleton.elim _ _
    rw [this]; infer_instance
  infer_instance

open Stacks.PullbackTensorCoherence RingedSpaceModuleAdjunction Stacks.Tag01VSPullbackTensor
attribute [local instance] Stacks.PullbackGradedAlgebra.monoidalCategory
  Stacks.AlgebraicGeometry.ThetaMul.schemeMonoidal

theorem pu_eq {W Z : Scheme.{u}} (g : W ⟶ Z) (M : Z.Modules) (m : Γ(M, ⊤))
    (h : (⊤ : W.Opens) ≤ g ⁻¹ᵁ ⊤) :
    ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE h).op (modulesPullbackUnit g M ⊤ m) =
      Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op ⊤) m := by
  refine Eq.trans ?_ (rfl : modulesPullbackUnit g M ⊤ m =
    Stacks.RingedSpace.pullbackUnit g.toLRSHom.toShHom M (op ⊤) m)
  rw [Subsingleton.elim (homOfLE h).op (𝟙 _)]
  simp
  rfl

theorem boxS_eq_extSec (M : A.left.Modules) (m n : Γ(M, ⊤)) :
    boxS _ _ (pullbackGlobalSections (fst A A).left M m) (pullbackGlobalSections (snd A A).left M n)
    = extSec A.hom A.hom M M m n := by
  unfold boxS extSec externalTensorSection
  rw [pgs_eq_pullbackUnit, pgs_eq_pullbackUnit]
  refine Eq.trans (rfl : _ = Stacks.SheafOfModules.TensorStalkRingedSpace.toTensorSheafSection
    (A ⊗ A).left.toRingedSpace ((Scheme.Modules.pullback (fst A A).left).obj M)
    ((Scheme.Modules.pullback (snd A A).left).obj M) (op ⊤) (_ ⊗ₜ _)) ?_
  rw [← pu_eq (fst A A).left M m le_top, ← pu_eq (snd A A).left M n le_top]
  rfl

section Linear

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (M : Y.Modules)

theorem appLE_baseRingHom {W : Scheme.{u}} (p : W ⟶ Y) (h : (⊤ : W.Opens) ≤ p ⁻¹ᵁ ⊤) (c : k) :
    (p.appLE ⊤ ⊤ h).hom (Stacks.Bertini.baseRingHom k f c) =
      Stacks.Bertini.baseRingHom k (p ≫ f) c := by
  have h1 : p.appLE ⊤ ⊤ h = p.appTop := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [Subsingleton.elim (homOfLE h).op (𝟙 _)]
    simp
    exact Category.comp_id _
  have h2 : (p ≫ f).appTop = f.appTop ≫ p.appTop := Scheme.Hom.comp_appTop p f
  simp only [Stacks.Bertini.baseRingHom, h1, h2, Category.assoc]
  rfl

theorem extSec_smul_left (c : k) (σ τ : Γ(M, ⊤)) :
    extSec f f M M ((show Γ(Y, ⊤) from Stacks.Bertini.baseRingHom k f c) • σ) τ =
      (show Γ(pullback f f, ⊤) from Stacks.Bertini.baseRingHom k (pullback.fst f f ≫ f) c) •
        extSec f f M M σ τ := by
  unfold extSec
  rw [Stacks.Tag01VSPullbackTensor.externalTensorSection_smul_left]
  exact congrArg (· • _) (appLE_baseRingHom f (pullback.fst f f) _ c)

theorem extSec_smul_right (c : k) (σ τ : Γ(M, ⊤)) :
    extSec f f M M σ ((show Γ(Y, ⊤) from Stacks.Bertini.baseRingHom k f c) • τ) =
      (show Γ(pullback f f, ⊤) from Stacks.Bertini.baseRingHom k (pullback.fst f f ≫ f) c) •
        extSec f f M M σ τ := by
  unfold extSec
  rw [Stacks.Tag01VSPullbackTensor.externalTensorSection_smul_right]
  have h1 := appLE_baseRingHom f (pullback.snd f f) (by simp) c
  have h2 : pullback.snd f f ≫ f = pullback.fst f f ≫ f := pullback.condition.symm
  refine congrArg (· • _) (h1.trans ?_)
  exact congrArg (fun q => Stacks.Bertini.baseRingHom k q c) h2

theorem extSec_add_left (σ σ' τ : Γ(M, ⊤)) :
    extSec f f M M (σ + σ') τ = extSec f f M M σ τ + extSec f f M M σ' τ :=
  Stacks.Tag01VSPullbackTensor.externalTensorSection_add_left _ _ _ _ _ _ _ _ _ _

theorem extSec_add_right (σ τ τ' : Γ(M, ⊤)) :
    extSec f f M M σ (τ + τ') = extSec f f M M σ τ + extSec f f M M σ τ' :=
  Stacks.Tag01VSPullbackTensor.externalTensorSection_add_right _ _ _ _ _ _ _ _ _ _

theorem extSec_zero_left (τ : Γ(M, ⊤)) : extSec f f M M 0 τ = 0 := by
  have := extSec_add_left f M 0 0 τ
  rw [add_zero] at this
  simpa using this

theorem extSec_zero_right (σ : Γ(M, ⊤)) : extSec f f M M σ 0 = 0 := by
  have := extSec_add_right f M σ 0 0
  rw [add_zero] at this
  simpa using this

/-- A global section, regarded in the `k`-module of global sections. -/
abbrev toGS (k : Type u) [Field k] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) {N : Y.Modules}
    (x : Γ(N, ⊤)) : Stacks.Bertini.globalSections k f N := x

theorem span_extSec [CompactSpace Y] [IsAffineHom (pullback.diagonal (terminal.from Y))]
    [M.IsQuasicoherent] {J : Type*} (s : J → Stacks.Bertini.globalSections k f M)
    (hs : Submodule.span k (Set.range s) = ⊤) :
    Submodule.span k (Set.range fun p : J × J =>
      toGS k (pullback.fst f f ≫ f) (extSec f f M M (s p.1 : Γ(M, ⊤)) (s p.2 : Γ(M, ⊤)))) =
      ⊤ := by
  set S := Submodule.span k (Set.range fun p : J × J =>
      toGS k (pullback.fst f f ≫ f) (extSec f f M M (s p.1 : Γ(M, ⊤)) (s p.2 : Γ(M, ⊤))))
    with hS
  have key : ∀ σ τ : Stacks.Bertini.globalSections k f M,
      σ ∈ Submodule.span k (Set.range s) → τ ∈ Submodule.span k (Set.range s) →
      toGS k (pullback.fst f f ≫ f) (extSec f f M M (σ : Γ(M, ⊤)) (τ : Γ(M, ⊤))) ∈ S := by
    intro σ τ hσ hτ
    induction hσ using Submodule.span_induction with
    | mem σ hσ =>
      induction hτ using Submodule.span_induction with
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hσ
        obtain ⟨j, rfl⟩ := hτ
        exact Submodule.subset_span ⟨(i, j), rfl⟩
      | zero =>
        convert S.zero_mem using 1
        exact congrArg (toGS k _) (extSec_zero_right f M _)
      | add τ τ' _ _ h h' =>
        convert S.add_mem h h' using 1
        exact congrArg (toGS k _) (extSec_add_right f M _ _ _)
      | smul c τ _ h =>
        convert S.smul_mem c h using 1
        exact congrArg (toGS k _) (extSec_smul_right f M c _ _)
    | zero =>
      convert S.zero_mem using 1
      exact congrArg (toGS k _) (extSec_zero_left f M _)
    | add σ σ' _ _ h h' =>
      convert S.add_mem h h' using 1
      exact congrArg (toGS k _) (extSec_add_left f M _ _ _)
    | smul c σ _ h =>
      convert S.smul_mem c h using 1
      exact congrArg (toGS k _) (extSec_smul_left f M c _ _)
  rw [eq_top_iff]
  intro x hxtop
  clear hxtop
  have hx := mem_closure_extSec f f (finiteAffineCover Y) (finiteAffineCover Y) M M
    (x : Γ(externalTensorProduct f f M M, ⊤))
  induction hx using AddSubmonoid.closure_induction with
  | mem u hu =>
    obtain ⟨σ, τ, rfl⟩ := hu
    refine key σ τ ?_ ?_ <;> rw [hs] <;> exact Submodule.mem_top
  | zero => exact S.zero_mem
  | add u u' _ _ h h' => exact S.add_mem h h'

end Linear

end KLOS.MordellWeil.Height.Asm.Kun
end
