module

public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

set_option maxSynthPendingDepth 3

/-!
# Scheme-theoretic images: `toImage` is scheme-theoretically dominant

and a lifting property through closed immersions along scheme-theoretically dominant morphisms.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace KLOS.AV

theorem ker_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] : f.toImage.ker = ⊥ := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : f.image.affineOpens => U)
    (by simpa using iSup_affineOpens_eq_top f.image) fun U => ?_
  simp only [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  rw [← RingHom.injective_iff_ker_eq_bot, injective_iff_map_eq_zero]
  intro s hs
  refine f.image.IsSheaf.section_ext fun x hx ↦ ?_
  obtain ⟨W, hWo, hW⟩ := f.imageι.isEmbedding.isInducing.isOpen_iff.mp U.1.2
  have hxW : f.imageι x ∈ W := (Set.ext_iff.mp hW x).mpr hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxW hWo
  have hle : f.imageι ⁻¹ᵁ V ≤ U.1 := fun y hy => (Set.ext_iff.mp hW y).mp (hVW hy)
  refine ⟨f.imageι ⁻¹ᵁ V, hle, hxV, ?_⟩
  have hinj := f.toImage_app_injective ⟨V, hV⟩
  apply hinj
  have := f.toImage.naturality (homOfLE hle).op
  have h2 := congr(ConcreteCategory.hom $this s)
  simp only [CommRingCat.comp_apply] at h2
  refine h2.trans ?_
  rw [hs]
  simp

instance isSchemeTheoreticallyDominant_toImage {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] :
    IsSchemeTheoreticallyDominant f.toImage :=
  ⟨ker_toImage f⟩

/-- Lifting through a closed immersion along a scheme-theoretically dominant morphism. -/
theorem exists_lift_of_isSchemeTheoreticallyDominant {W X B Z : Scheme.{u}} (q : W ⟶ X)
    [IsSchemeTheoreticallyDominant q] (u : X ⟶ B) (v : W ⟶ Z) (i : Z ⟶ B) [IsClosedImmersion i]
    (h : q ≫ u = v ≫ i) : ∃ m : X ⟶ Z, m ≫ i = u := by
  have H : i.ker ≤ u.ker := by
    have h1 : (q ≫ u).ker = u.ker := by
      rw [Scheme.Hom.ker_comp, q.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    have h2 : i.ker ≤ (v ≫ i).ker := by
      rw [Scheme.Hom.ker_comp, ← Scheme.IdealSheafData.map_bot]
      exact Scheme.IdealSheafData.map_mono _ bot_le
    rw [← h1, h]
    exact h2
  exact ⟨IsClosedImmersion.lift i u H, IsClosedImmersion.lift_fac i u H⟩

@[reassoc (attr := simp)]
theorem pullback_map_fst {W X Y Z S T : Scheme.{u}} (f₁ : W ⟶ S) (f₂ : X ⟶ S) (g₁ : Y ⟶ T)
    (g₂ : Z ⟶ T) (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁)
    (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.fst g₁ g₂ = pullback.fst f₁ f₂ ≫ i₁ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pullback_map_snd {W X Y Z S T : Scheme.{u}} (f₁ : W ⟶ S) (f₂ : X ⟶ S) (g₁ : Y ⟶ T)
    (g₂ : Z ⟶ T) (i₁ : W ⟶ Y) (i₂ : X ⟶ Z) (i₃ : S ⟶ T) (e₁ : f₁ ≫ i₃ = i₁ ≫ g₁)
    (e₂ : f₂ ≫ i₃ = i₂ ≫ g₂) :
    pullback.map f₁ f₂ g₁ g₂ i₁ i₂ i₃ e₁ e₂ ≫ pullback.snd g₁ g₂ = pullback.snd f₁ f₂ ≫ i₂ :=
  pullback.lift_snd _ _ _

/-- Base change of `f : R ⟶ S` (over `X`) along `fst : S ×ₓ T ⟶ S`. -/
theorem isPullback_map_left {X R S T : Scheme.{u}} (rh : R ⟶ X) (sh : S ⟶ X) (th : T ⟶ X)
    (f : R ⟶ S) (hf : f ≫ sh = rh) :
    IsPullback (pullback.map rh th sh th f (𝟙 T) (𝟙 X) (by simp [hf]) (by simp))
      (pullback.fst rh th) (pullback.fst sh th) f := by
  have t : IsPullback (pullback.snd sh th) (pullback.fst sh th) th sh :=
    (IsPullback.of_hasPullback sh th).flip
  have s : IsPullback (pullback.map rh th sh th f (𝟙 T) (𝟙 X) (by simp [hf]) (by simp) ≫
      pullback.snd sh th) (pullback.fst rh th) th (f ≫ sh) := by
    rw [show pullback.map rh th sh th f (𝟙 T) (𝟙 X) (by simp [hf]) (by simp) ≫
      pullback.snd sh th = pullback.snd rh th by simp, hf]
    exact (IsPullback.of_hasPullback rh th).flip
  exact s.of_right (by simp) t

/-- Base change of `g : T ⟶ U` (over `X`) along `snd : S ×ₓ U ⟶ U`. -/
theorem isPullback_map_right {X S T U : Scheme.{u}} (sh : S ⟶ X) (th : T ⟶ X) (uh : U ⟶ X)
    (g : T ⟶ U) (hg : g ≫ uh = th) :
    IsPullback (pullback.map sh th sh uh (𝟙 S) g (𝟙 X) (by simp) (by simp [hg]))
      (pullback.snd sh th) (pullback.snd sh uh) g := by
  have t : IsPullback (pullback.fst sh uh) (pullback.snd sh uh) sh uh :=
    (IsPullback.of_hasPullback sh uh).flip.flip
  have s : IsPullback (pullback.map sh th sh uh (𝟙 S) g (𝟙 X) (by simp) (by simp [hg]) ≫
      pullback.fst sh uh) (pullback.snd sh th) sh (g ≫ uh) := by
    rw [show pullback.map sh th sh uh (𝟙 S) g (𝟙 X) (by simp) (by simp [hg]) ≫
      pullback.fst sh uh = pullback.fst sh th by simp, hg]
    exact (IsPullback.of_hasPullback sh th)
  exact s.of_right (by simp) t

/-- A product of scheme-theoretically dominant quasi-compact morphisms over a base, whose
structure morphisms are flat, is scheme-theoretically dominant. -/
theorem isSchemeTheoreticallyDominant_pullback_map {X R S T U : Scheme.{u}} (rh : R ⟶ X)
    (sh : S ⟶ X) (th : T ⟶ X) (uh : U ⟶ X) (f : R ⟶ S) (g : T ⟶ U) (hf : f ≫ sh = rh)
    (hg : g ≫ uh = th) [IsSchemeTheoreticallyDominant f] [QuasiCompact f]
    [IsSchemeTheoreticallyDominant g] [QuasiCompact g] [Flat sh] [Flat th] :
    IsSchemeTheoreticallyDominant
      (pullback.map rh th sh uh f g (𝟙 X) (by simp [hf]) (by simp [hg])) := by
  have h1 : IsSchemeTheoreticallyDominant
      (pullback.map rh th sh th f (𝟙 T) (𝟙 X) (by simp [hf]) (by simp)) :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_map_left rh sh th f hf).flip
  have h2 : IsSchemeTheoreticallyDominant
      (pullback.map sh th sh uh (𝟙 S) g (𝟙 X) (by simp) (by simp [hg])) :=
    IsSchemeTheoreticallyDominant.of_isPullback (isPullback_map_right sh th uh g hg).flip
  have : pullback.map rh th sh uh f g (𝟙 X) (by simp [hf]) (by simp [hg]) =
      pullback.map rh th sh th f (𝟙 T) (𝟙 X) (by simp [hf]) (by simp) ≫
        pullback.map sh th sh uh (𝟙 S) g (𝟙 X) (by simp) (by simp [hg]) := by
    ext <;> simp
  rw [this]
  infer_instance

end KLOS.AV

end
