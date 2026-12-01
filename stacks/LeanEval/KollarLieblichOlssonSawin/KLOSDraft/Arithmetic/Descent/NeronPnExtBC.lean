module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTD
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.NeronLines

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Base change bookkeeping for the `K`-version of the induction on lines

`bcK K s = X ×_k Spec K` for `s : X ⟶ Spec k`, `bcMap g hg` the induced map of base changes
(it is `fibreKι` for `g = fibreι`), and `bcGen` the map induced by a tower of field extensions
`k ⊆ k₁`, `K ⊆ K₁`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji

universe u

namespace KLOS.Descent.PnExt

section Basic

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K]

/-- The base change `X_K = X ×_k Spec K` of a `k`-scheme. -/
abbrev bcK {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) : Scheme.{u} := pullback s (specExt k K)

variable {X Y Z : Scheme.{u}} {sX : X ⟶ Spec (.of k)} {sY : Y ⟶ Spec (.of k)}
  {sZ : Z ⟶ Spec (.of k)}

/-- The map `X_K ⟶ Y_K` induced by a morphism over `Spec k`. -/
def bcMap (g : X ⟶ Y) (hg : g ≫ sY = sX) : bcK K sX ⟶ bcK K sY :=
  pullback.lift (pullback.fst _ _ ≫ g) (pullback.snd _ _) (by
    rw [Category.assoc, hg]; exact pullback.condition)

@[reassoc (attr := simp)]
theorem bcMap_fst (g : X ⟶ Y) (hg : g ≫ sY = sX) :
    bcMap K g hg ≫ pullback.fst sY (specExt k K) = pullback.fst sX (specExt k K) ≫ g :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem bcMap_snd (g : X ⟶ Y) (hg : g ≫ sY = sX) :
    bcMap K g hg ≫ pullback.snd sY (specExt k K) = pullback.snd sX (specExt k K) :=
  pullback.lift_snd _ _ _

theorem bcMap_comp (g : X ⟶ Y) (hg : g ≫ sY = sX) (g' : Y ⟶ Z) (hg' : g' ≫ sZ = sY) :
    bcMap K g hg ≫ bcMap K g' hg' = bcMap K (g ≫ g') (by rw [Category.assoc, hg', hg]) := by
  refine pullback.hom_ext ?_ ?_ <;> simp

theorem bcMap_congr {g g' : X ⟶ Y} (e : g = g') (hg : g ≫ sY = sX) (hg' : g' ≫ sY = sX) :
    bcMap K g hg = bcMap K g' hg' := by
  subst e; rfl

theorem bcMap_id : bcMap K (𝟙 X) (Category.id_comp sX) = 𝟙 (bcK K sX) := by
  refine pullback.hom_ext ?_ ?_ <;> simp

theorem isPullback_bcMap (g : X ⟶ Y) (hg : g ≫ sY = sX) :
    IsPullback (pullback.fst sX (specExt k K)) (bcMap K g hg) g
      (pullback.fst sY (specExt k K)) := by
  have outer : IsPullback (bcMap K g hg ≫ pullback.snd sY (specExt k K))
      (pullback.fst sX (specExt k K)) (specExt k K) (g ≫ sY) := by
    rw [bcMap_snd, hg]; exact (IsPullback.of_hasPullback sX (specExt k K)).flip
  exact (IsPullback.of_right outer (bcMap_fst K g hg)
    (IsPullback.of_hasPullback sY (specExt k K)).flip).flip

instance bcMap_isOpenImmersion (g : X ⟶ Y) [IsOpenImmersion g] (hg : g ≫ sY = sX) :
    IsOpenImmersion (bcMap K g hg) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (isPullback_bcMap K g hg) ‹_›

theorem fibreKι_eq_bcMap (p : X ⟶ Spec (.of k)) (π : Y ⟶ X) (u : Spec (.of k) ⟶ X)
    (hu : u ≫ p = 𝟙 _) :
    fibreKι p π u hu K = bcMap K (fibreι π u) (fibreι_comp p π u hu) := rfl

theorem pic_chain {X Y Z W : Scheme.{u}} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ W) (d : W ⟶ Z)
    (h : a ≫ b = c ≫ d) (x : Z.picardGroup) (hx : pullbackPicardHom d x = 0) :
    pullbackPicardHom a (pullbackPicardHom b x) = 0 := by
  rw [← pullbackPicardHom_comp_apply, h, pullbackPicardHom_comp_apply, hx, map_zero]

end Basic

end KLOS.Descent.PnExt

end
