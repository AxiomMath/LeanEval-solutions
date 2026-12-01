module

public import LeanEval.Ore.Lie.ExcResidue.TorusSplit
public import LeanEval.Ore.Lie.ExcResidue.WeylFlip

/-!
# Inversion of level torus elements by a level-flipping Weyl word (T-torus, part B)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

theorem nWord_nil : nWord τ K [] = 1 := by simp [nWord]

theorem nWord_cons (i : Fin τ.rank) (w : List (Fin τ.rank)) :
    nWord τ K (i :: w) = weylElt τ K i 1 * nWord τ K w := by simp [nWord]

theorem nWord_rootVec (w : List (Fin τ.rank)) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) :
    ∃ s : K, (nWord τ K w : Module.End K (RootModule τ K)) (rootVec τ K γ) =
      s • rootVec τ K (wordImage τ w γ) := by
  induction w with
  | nil => exact ⟨1, by simp [nWord_nil, wordImage]⟩
  | cons i w ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s * ((-1) ^ stringDown τ i (wordImage τ w γ) *
      (((1 : Kˣ) ^ (-∑ j, τ.cartan i j * (wordImage τ w γ) j) : Kˣ) : K)), ?_⟩
    rw [nWord_cons, Units.val_mul, Module.End.mul_apply, hs, map_smul,
      weylElt_rootVec i 1 (isRoot_wordImage w hγ), smul_smul]
    rfl

/-- the span of the `hVec`s -/
@[expose] def hSpan (τ : Tag) (K : Type) [Field K] : Submodule K (RootModule τ K) :=
  Submodule.span K (Set.range (hVec τ K))

theorem weylElt_hSpan (i : Fin τ.rank) {v : RootModule τ K} (hv : v ∈ hSpan τ K) :
    (weylElt τ K i 1 : Module.End K (RootModule τ K)) v ∈ hSpan τ K := by
  unfold hSpan at hv ⊢
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [weylElt_hVec]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem nWord_hSpan (w : List (Fin τ.rank)) {v : RootModule τ K} (hv : v ∈ hSpan τ K) :
    (nWord τ K w : Module.End K (RootModule τ K)) v ∈ hSpan τ K := by
  induction w with
  | nil => simpa [nWord_nil] using hv
  | cons i w ih =>
    rw [nWord_cons, Units.val_mul, Module.End.mul_apply]
    exact weylElt_hSpan i ih

theorem levelElt_hSpan (ζ : Kˣ) {v : RootModule τ K} (hv : v ∈ hSpan τ K) :
    (levelElt τ K ζ : Module.End K (RootModule τ K)) v = v := by
  unfold hSpan at hv
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact levelElt_hVec ζ j
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

/-- **Torus inversion.** A word flipping the `routePNode`-coordinate of every root inverts every
level torus element. -/
theorem nWord_levelElt (w : List (Fin τ.rank))
    (hw : ∀ β : Fin τ.rank → ℤ, IsRoot τ β →
      (wordImage τ w β) (routePNode τ) = -(β (routePNode τ))) (ζ : Kˣ) :
    nWord τ K w * levelElt τ K ζ * (nWord τ K w)⁻¹ = levelElt τ K ζ⁻¹ := by
  have key : nWord τ K w * levelElt τ K ζ = levelElt τ K ζ⁻¹ * nWord τ K w := by
    refine Units.ext (rootModule_end_ext (fun j => ?_) (fun α hα => ?_))
    · simp only [Units.val_mul, Module.End.mul_apply, levelElt_hVec]
      rw [levelElt_hSpan ζ⁻¹ (nWord_hSpan w (Submodule.subset_span ⟨j, rfl⟩))]
    · obtain ⟨s, hs⟩ := nWord_rootVec (K := K) w hα
      simp only [Units.val_mul, Module.End.mul_apply]
      rw [levelElt_rootVec ζ hα, map_smul, hs, map_smul,
        levelElt_rootVec ζ⁻¹ (isRoot_wordImage w hα), hw α hα, smul_smul, smul_smul]
      congr 1
      rw [mul_comm]
      congr 2
      rw [inv_zpow', zpow_neg]
      simp
  rw [key]; group

end CFSG.LeanEval.Ore.ExcResidue
