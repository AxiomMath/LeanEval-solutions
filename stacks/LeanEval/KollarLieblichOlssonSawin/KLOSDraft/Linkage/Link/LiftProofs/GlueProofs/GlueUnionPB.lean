module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.GlueUnionR
public import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ClosedImmersionIdealSheaves

set_option maxSynthPendingDepth 3

/-!
# Comparing restriction on `S` and on `X` (gluing helper)

For a closed immersion `ι : S ⟶ X` and `M = ι^* T` we compare restriction maps of `M` on `S`
(pushed forward along `ι`) with the restriction maps of `T` on `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Link.Lift.GU

variable {X S : Scheme.{u}} (T : X.Modules) (ι : S ⟶ X)

/-- The isomorphism `ι_* i_* i^* ι^* T ≅ (i ≫ ι)_* (i ≫ ι)^* T`. -/
def Psi {A : Scheme.{u}} (i : A ⟶ S) :
    (Scheme.Modules.pushforward ι).obj (Qm ((Scheme.Modules.pullback ι).obj T) i) ⟶
      Qm T (i ≫ ι) :=
  (Scheme.Modules.pushforwardComp i ι).hom.app _ ≫
    (Scheme.Modules.pushforward (i ≫ ι)).map ((Scheme.Modules.pullbackComp i ι).hom.app T)

instance {A : Scheme.{u}} (i : A ⟶ S) : IsIso (Psi T ι i) := by
  unfold Psi; infer_instance

variable [IsClosedImmersion ι]

theorem tR_eq_Psi {A : Scheme.{u}} (i : A ⟶ S) [IsClosedImmersion i] :
    tR T i ι rfl = (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i) ≫ Psi T ι i := by
  exact Stacks.AffineClosedUnion.twistedRestrict_eq_unitRestrict i ι T

theorem epi_theta {A : Scheme.{u}} (i : A ⟶ S) [IsClosedImmersion i] :
    Epi (eta T ι ≫ (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i)) := by
  have h : (eta T ι ≫ (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i)) ≫ Psi T ι i = eta T (i ≫ ι) := by
    rw [Category.assoc, ← tR_eq_Psi, eta_tR]
  have e : (eta T ι ≫ (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i)) = eta T (i ≫ ι) ≫ inv (Psi T ι i) := by
    rw [← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  infer_instance

/-- The restriction maps of `M = ι^* T` on `S` (pushed forward by `ι`) and those of `T` on `X`
agree under `Psi`. -/
theorem map_tR_Psi {A C : Scheme.{u}} (h : C ⟶ A) (i : A ⟶ S) {k : C ⟶ S} (hk : h ≫ i = k)
    [IsClosedImmersion i] [IsClosedImmersion k] (hk' : h ≫ i ≫ ι = k ≫ ι) :
    (Scheme.Modules.pushforward ι).map (tR ((Scheme.Modules.pullback ι).obj T) h i hk) ≫
      Psi T ι k = Psi T ι i ≫ tR T h (i ≫ ι) hk' := by
  have := epi_theta T ι i
  rw [← cancel_epi (eta T ι ≫ (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i))]
  have e1 : (eta T ι ≫ (Scheme.Modules.pushforward ι).map
      (eta ((Scheme.Modules.pullback ι).obj T) i)) ≫ Psi T ι i = eta T (i ≫ ι) := by
    rw [Category.assoc, ← tR_eq_Psi, eta_tR]
  rw [← Category.assoc, ← Category.assoc, Category.assoc (eta T ι), ← Functor.map_comp,
    eta_tR, Category.assoc, ← Category.assoc, Category.assoc, ← tR_eq_Psi, eta_tR]
  rw [e1, eta_tR]

open Scheme.IdealSheafData in
/-- **The pullback square on `X`** for the union of two closed subschemes of `S` with
`I₁ ⊓ I₂ = ⊥`, from the twisted square of `StacksDraft` on `S` for `M = ι^* T`. -/
theorem isPullback_ideal
    [AlgebraicGeometry.SheafOfModules.IsInvertible S.toRingedSpace.presheaf
      (structureSheafRing S.toRingedSpace).property ((Scheme.Modules.pullback ι).obj T)]
    (I₁ I₂ : S.IdealSheafData) (h : I₁ ⊓ I₂ = ⊥)
    (hk₁ : inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂) ≫ I₁.subschemeι ≫ ι =
      (I₁ ⊔ I₂).subschemeι ≫ ι)
    (hk₂ : inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂) ≫ I₂.subschemeι ≫ ι =
      (I₁ ⊔ I₂).subschemeι ≫ ι) :
    IsPullback (tR T I₁.subschemeι ι rfl) (tR T I₂.subschemeι ι rfl)
      (tR T (inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂)) (I₁.subschemeι ≫ ι) hk₁)
      (tR T (inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂)) (I₂.subschemeι ≫ ι) hk₂) := by
  have H := (Stacks.AffineClosedUnion.isPullback_twistedUnit_of_inf_eq_bot I₁ I₂ h
    ((Scheme.Modules.pullback ι).obj T)).map (Scheme.Modules.pushforward ι)
  refine H.of_iso (Iso.refl _) (asIso (Psi T ι I₁.subschemeι)) (asIso (Psi T ι I₂.subschemeι))
    (asIso (Psi T ι (I₁ ⊔ I₂).subschemeι)) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, asIso_hom]
    rw [tR_eq_Psi, Stacks.AffineClosedUnion.twistedUnit_eq_unit]
  · simp only [Iso.refl_hom, Category.id_comp, asIso_hom]
    rw [tR_eq_Psi, Stacks.AffineClosedUnion.twistedUnit_eq_unit]
  · exact map_tR_Psi T ι _ I₁.subschemeι (inclusion_subschemeι _) hk₁
  · exact map_tR_Psi T ι _ I₂.subschemeι (inclusion_subschemeι _) hk₂

theorem tR_congr {A B : Scheme.{u}} {g g' : B ⟶ A} (hg : g = g') (u : A ⟶ X) {k : B ⟶ X}
    (hk : g ≫ u = k) (hk' : g' ≫ u = k) [IsClosedImmersion u] [IsClosedImmersion k] :
    tR T g u hk = tR T g' u hk' := by
  subst hg; rfl

open Scheme.IdealSheafData in
/-- **Gluing square for two closed subschemes `A`, `B` of `S` with `ker j₁ ⊓ ker j₂ = ⊥`** and
`P = A ×_S B`: the square of restriction maps `T ⟶ z_* z^* T` etc. is cartesian. -/
theorem isPullback_glue
    [AlgebraicGeometry.SheafOfModules.IsInvertible S.toRingedSpace.presheaf
      (structureSheafRing S.toRingedSpace).property ((Scheme.Modules.pullback ι).obj T)]
    {A B P : Scheme.{u}} (j₁ : A ⟶ S) (j₂ : B ⟶ S) [IsClosedImmersion j₁] [IsClosedImmersion j₂]
    (k₁ : P ⟶ A) (k₂ : P ⟶ B) (hP : IsPullback k₁ k₂ j₁ j₂) (hker : j₁.ker ⊓ j₂.ker = ⊥)
    {z : A ⟶ X} {w : B ⟶ X} {p : P ⟶ X} (hz : j₁ ≫ ι = z) (hw : j₂ ≫ ι = w)
    (hp₁ : k₁ ≫ z = p) (hp₂ : k₂ ≫ w = p)
    [IsClosedImmersion z] [IsClosedImmersion w] [IsClosedImmersion p] :
    IsPullback (tR T j₁ ι hz) (tR T j₂ ι hw) (tR T k₁ z hp₁) (tR T k₂ w hp₂) := by
  set I₁ := j₁.ker with hI₁
  set I₂ := j₂.ker with hI₂
  let e₁ : A ≅ I₁.subscheme := asIso j₁.toImage
  let e₂ : B ≅ I₂.subscheme := asIso j₂.toImage
  have he₁ : e₁.hom ≫ I₁.subschemeι = j₁ := Scheme.Hom.toImage_imageι j₁
  have he₂ : e₂.hom ≫ I₂.subschemeι = j₂ := Scheme.Hom.toImage_imageι j₂
  have hPS := isPullback_subscheme_sup S I₁ I₂
  have hP' : IsPullback (k₁ ≫ e₁.hom) (k₂ ≫ e₂.hom) I₁.subschemeι I₂.subschemeι :=
    hP.of_iso (Iso.refl P) e₁ e₂ (Iso.refl S) (by simp) (by simp) (by simpa using he₁.symm)
      (by simpa using he₂.symm)
  let e₃ : P ≅ (I₁ ⊔ I₂).subscheme := hP'.isoIsPullback _ _ hPS
  have he₃₁ : e₃.hom ≫ inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂) = k₁ ≫ e₁.hom :=
    hP'.isoIsPullback_hom_fst _ _ hPS
  have he₃₂ : e₃.hom ≫ inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂) = k₂ ≫ e₂.hom :=
    hP'.isoIsPullback_hom_snd _ _ hPS
  have hk₁ : inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂) ≫ I₁.subschemeι ≫ ι =
      (I₁ ⊔ I₂).subschemeι ≫ ι := by rw [← Category.assoc, inclusion_subschemeι]
  have hk₂ : inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂) ≫ I₂.subschemeι ≫ ι =
      (I₁ ⊔ I₂).subschemeι ≫ ι := by rw [← Category.assoc, inclusion_subschemeι]
  have hz' : e₁.hom ≫ I₁.subschemeι ≫ ι = z := by rw [← Category.assoc, he₁, hz]
  have hw' : e₂.hom ≫ I₂.subschemeι ≫ ι = w := by rw [← Category.assoc, he₂, hw]
  have hp' : e₃.hom ≫ (I₁ ⊔ I₂).subschemeι ≫ ι = p := by
    calc e₃.hom ≫ (I₁ ⊔ I₂).subschemeι ≫ ι
        = e₃.hom ≫ inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂) ≫ I₁.subschemeι ≫ ι := by rw [hk₁]
      _ = (k₁ ≫ e₁.hom) ≫ I₁.subschemeι ≫ ι := by rw [← Category.assoc, he₃₁]
      _ = k₁ ≫ z := by rw [Category.assoc, hz']
      _ = p := hp₁
  have hp'' : e₃.hom ≫ (I₁ ⊔ I₂).subschemeι ≫ ι = p := hp'
  have hA₁ : (e₃.hom ≫ inclusion (le_sup_left : I₁ ≤ I₁ ⊔ I₂)) ≫ I₁.subschemeι ≫ ι = p := by
    rw [Category.assoc, hk₁, hp']
  have hA₂ : (e₃.hom ≫ inclusion (le_sup_right : I₂ ≤ I₁ ⊔ I₂)) ≫ I₂.subschemeι ≫ ι = p := by
    rw [Category.assoc, hk₂, hp']
  have H := isPullback_ideal T ι I₁ I₂ hker hk₁ hk₂
  refine H.of_iso (Iso.refl _) (asIso (tR T e₁.hom (I₁.subschemeι ≫ ι) hz'))
    (asIso (tR T e₂.hom (I₂.subschemeι ≫ ι) hw'))
    (asIso (tR T e₃.hom ((I₁ ⊔ I₂).subschemeι ≫ ι) hp')) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp, asIso_hom]
    rw [tR_comp e₁.hom I₁.subschemeι ι rfl hz' (by rw [he₁, hz])]
    exact tR_congr T he₁ ι _ _
  · simp only [Iso.refl_hom, Category.id_comp, asIso_hom]
    rw [tR_comp e₂.hom I₂.subschemeι ι rfl hw' (by rw [he₂, hw])]
    exact tR_congr T he₂ ι _ _
  · simp only [asIso_hom]
    rw [tR_comp e₃.hom _ _ hk₁ hp' hA₁, tR_comp k₁ e₁.hom _ hz' hp₁ (by rw [Category.assoc, hz', hp₁])]
    exact tR_congr T he₃₁ _ _ _
  · simp only [asIso_hom]
    rw [tR_comp e₃.hom _ _ hk₂ hp' hA₂, tR_comp k₂ e₂.hom _ hw' hp₂ (by rw [Category.assoc, hw', hp₂])]
    exact tR_congr T he₃₂ _ _ _

end KLOS.Link.Lift.GU

end
