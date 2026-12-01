module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmKun1

set_option maxSynthPendingDepth 3

/-!
# Global sections of an external tensor product are sums of external products (node `HT-3`)

Via the Čech Künneth formula in degree `0` (`Stacks.CechKunneth`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TensorProduct TopologicalSpace Limits
open Stacks.CechKunneth Stacks.Tag01VSPullbackTensor

namespace KLOS.MordellWeil.Height.Asm.Kun

universe u

section Main

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))
  (CX : FiniteAffineCover X) (CY : FiniteAffineCover Y)
  [IsAffineHom (pullback.diagonal (terminal.from X))]
  [IsAffineHom (pullback.diagonal (terminal.from Y))]
  (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The external product of two global sections, as a global section of `F ⊠ G`. -/
def extSec (σ : Γ(F, ⊤)) (τ : Γ(G, ⊤)) : Γ(externalTensorProduct f g F G, ⊤) :=
  externalTensorSection f g F G σ τ ⊤ (by simp) (by simp)

/-- The Čech `0`-class of a global section of `F ⊠ G` for the product covering. -/
def glueE (u : Γ(externalTensorProduct f g F G, ⊤)) :=
  glue0 (externalTensorProduct f g F G) (structureRingHom (pullback.fst f g ≫ f))
    ((boxOpen f g).obj ∘ prodCover CX.U CY.U) u

theorem boxCup_glue0 (σ : Γ(F, ⊤)) (τ : Γ(G, ⊤)) :
    boxCup f g CX CY F G (⟨(0, 0), rfl⟩ : Idx 0)
      (glue0 F (structureRingHom f) CX.U σ) (glue0 G (structureRingHom g) CY.U τ) =
    glueE f g CX CY F G (extSec f g F G σ τ) := by
  funext s
  rw [boxCup_apply]
  refine (externalTensorSection_res f g F G (le_top : _ ≤ (⊤ : X.Opens))
    (le_top : _ ≤ (⊤ : Y.Opens)) σ τ _ _ _).trans ?_
  exact (externalTensorSection_presheaf_map f g F G σ τ _ _ _ _ _).symm

theorem cechEquivBox_tmul_glue0 (σ : Γ(F, ⊤)) (τ : Γ(G, ⊤)) :
    cechEquivBox f g CX CY F G 0
      (HcupT (zero_add 0) (Hmk _ _ (glue0 F (structureRingHom f) CX.U σ)
        (d_glue0 F _ CX.U σ) ⊗ₜ Hmk _ _ (glue0 G (structureRingHom g) CY.U τ)
        (d_glue0 G _ CY.U τ))) =
    Hmk _ _ (glueE f g CX CY F G (extSec f g F G σ τ)) (d_glue0 _ _ _ _) :=
  (show _ = Hmk _ _ (boxCup f g CX CY F G (⟨(0, 0), rfl⟩ : Idx 0)
      (glue0 F (structureRingHom f) CX.U σ) (glue0 G (structureRingHom g) CY.U τ))
      (d_boxCup f g CX CY F G _ (d_glue0 F _ CX.U σ) (d_glue0 G _ CY.U τ)) from rfl).trans
    (Hmk_congr _ _ (boxCup_glue0 f g CX CY F G σ τ) _ _)

/-- The set of external products of global sections. -/
def extSecSet : Set Γ(externalTensorProduct f g F G, ⊤) :=
  {u | ∃ (σ : Γ(F, ⊤)) (τ : Γ(G, ⊤)), u = extSec f g F G σ τ}

theorem exists_closure_of_class
    (w : H (sectionsK X (structureRingHom f) F) CX.U 0 ⊗[k]
      H (sectionsK Y (structureRingHom g) G) CY.U 0) :
    ∃ u ∈ AddSubmonoid.closure (extSecSet f g F G),
      cechEquivBox f g CX CY F G 0 (HcupT (zero_add 0) w) =
        Hmk _ _ (glueE f g CX CY F G u) (d_glue0 _ _ _ _) := by
  induction w using TensorProduct.induction_on with
  | zero =>
    refine ⟨0, AddSubmonoid.zero_mem _, ?_⟩
    rw [map_zero, map_zero]
    have h0 : glueE f g CX CY F G 0 = 0 := glue0_zero (externalTensorProduct f g F G) _ _
    exact ((Hmk_congr _ _ h0 _ (map_zero _)).trans (Hmk_zero _ _ 0)).symm
  | tmul x y =>
    obtain ⟨c, hc, rfl⟩ := Hmk_surjective _ _ x
    obtain ⟨e, he, rfl⟩ := Hmk_surjective _ _ y
    obtain ⟨σ, rfl⟩ := exists_glue0 F _ CX.U CX.iSup_eq c hc
    obtain ⟨τ, rfl⟩ := exists_glue0 G _ CY.U CY.iSup_eq e he
    exact ⟨extSec f g F G σ τ, AddSubmonoid.subset_closure ⟨σ, τ, rfl⟩,
      cechEquivBox_tmul_glue0 f g CX CY F G σ τ⟩
  | add w₁ w₂ h₁ h₂ =>
    obtain ⟨u₁, hu₁, e₁⟩ := h₁
    obtain ⟨u₂, hu₂, e₂⟩ := h₂
    refine ⟨u₁ + u₂, AddSubmonoid.add_mem _ hu₁ hu₂, ?_⟩
    rw [map_add, map_add, e₁, e₂]
    have h0 : glueE f g CX CY F G (u₁ + u₂) = glueE f g CX CY F G u₁ + glueE f g CX CY F G u₂ :=
      glue0_add (externalTensorProduct f g F G) _ _ _ _
    exact ((Hmk_congr _ _ h0 _ (by rw [← h0]; exact d_glue0 _ _ _ _)).trans
      (Hmk_add _ _ _ _ (d_glue0 _ _ _ _) (d_glue0 _ _ _ _))).symm

include CX CY in
/-- **Every global section of `F ⊠ G` is a finite sum of external products of global sections.** -/
theorem mem_closure_extSec (x : Γ(externalTensorProduct f g F G, ⊤)) :
    x ∈ AddSubmonoid.closure (extSecSet f g F G) := by
  obtain ⟨z, hz, hzy⟩ := Hmk_surjective _ _ ((cechEquivBox f g CX CY F G 0).symm
    (Hmk _ _ (glueE f g CX CY F G x) (d_glue0 _ _ _ _)))
  obtain ⟨w, hw⟩ := exists_HcupT_zero CX.U CY.U _ _ z hz
  have h1 : cechEquivBox f g CX CY F G 0 (HcupT (zero_add 0) w) =
      Hmk _ _ (glueE f g CX CY F G x) (d_glue0 _ _ _ _) := by
    rw [← hw, hzy]; simp
  obtain ⟨u, hu, hu'⟩ := exists_closure_of_class f g CX CY F G w
  rw [h1] at hu'
  have h2 : glueE f g CX CY F G x = glueE f g CX CY F G u := by
    have := Hmk_sub _ _ (glueE f g CX CY F G x) (glueE f g CX CY F G u)
      (d_glue0 _ _ _ _) (d_glue0 _ _ _ _)
    rw [hu', sub_self, Hmk_eq_zero_iff_zero, sub_eq_zero] at *
    exact this
  have h3 : x = u := glue0_injective (externalTensorProduct f g F G) _ _
    (iSup_boxOpen_prodCover f g CX.U CY.U CX.iSup_eq CY.iSup_eq) h2
  exact h3 ▸ hu

end Main

end KLOS.MordellWeil.Height.Asm.Kun
end
