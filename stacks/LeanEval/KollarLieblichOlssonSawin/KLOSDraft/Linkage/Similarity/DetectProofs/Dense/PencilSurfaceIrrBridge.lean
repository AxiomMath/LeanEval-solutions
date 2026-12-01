module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceIrrDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf C: bridge lemmas between `k`-rational sections and their base changes to `K'`

* `algebraMapΓ_bc` : the two ways of viewing `c ∈ k` as a global function on `Z_{K'}` agree;
* `bcSec_add`, `bcSec_smul` : `bcSec` is additive and compatible with scalars;
* `bcSec_expand` : for a `k`-basis `b`, `bcSec s = bcComb b (coordinates of s)`;
* `bcComb_add_smul` : `bcComb` is `K'`-linear in the coordinates;
* `zeroSetOf_bcSec` : `bcP⁻¹ Z(s) = Z(bcSec s)`;
* `bcP_surjective`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Lsim.Dense

section Bridge

variable {Z : Scheme.{u}} {k : Type u} [Field k] (gS : Z ⟶ Spec (.of k)) (K' : Type u) [Field K']
  [Algebra k K'] (L : Z.Modules)

theorem algebraMapΓ_comp' {X Y : Scheme.{u}} {F : Type u} [Field F] (f : X ⟶ Y)
    (g : Y ⟶ Spec (.of F)) (t : F) : algebraMapΓ (f ≫ g) t = f.appTop (algebraMapΓ g t) := by
  simp only [algebraMapΓ, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]

theorem algebraMapΓ_bc (c : k) :
    algebraMapΓ (bcP gS K' ≫ gS) c = algebraMapΓ (bcQ gS K') (algebraMap k K' c) := by
  have h : bcP gS K' ≫ gS = bcQ gS K' ≫ Spec.map (CommRingCat.ofHom (algebraMap k K')) :=
    pullback.condition
  rw [h, algebraMapΓ_comp']
  have h2 := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k K'))
  have h3 := congrArg (fun φ => φ.hom c) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h3
  simp only [algebraMapΓ, RingHom.comp_apply]
  rw [← h3]
  rfl

theorem bcSec_add (s t : Γ(L, ⊤)) : bcSec gS K' L (s + t) = bcSec gS K' L s + bcSec gS K' L t :=
  resSec_add _ _ _ _

/-- `bcSec` as an additive homomorphism. -/
def bcSecHom : Γ(L, ⊤) →+ Γ(bcMod gS K' L, ⊤) :=
  AddMonoidHom.mk' (bcSec gS K' L) (bcSec_add gS K' L)

theorem bcSec_smul (c : k) (s : Γ(L, ⊤)) :
    bcSec gS K' L (algebraMapΓ gS c • s) =
      algebraMapΓ (bcQ gS K') (algebraMap k K' c) • bcSec gS K' L s := by
  unfold bcSec
  rw [resSec_algebraMap_smul gS (bcP gS K') L c s, algebraMapΓ_bc]

theorem zeroSetOf_bcSec [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L]
    (s : Γ(L, ⊤)) :
    bcP gS K' ⁻¹' zeroSetOf L s = zeroSetOf (bcMod gS K' L) (bcSec gS K' L s) :=
  (zeroSetOf_resSec (bcP gS K') L s).symm

theorem bcP_surjective : Function.Surjective (bcP gS K') := by
  have : Surjective (pullback.fst gS (Spec.map (CommRingCat.ofHom (algebraMap k K')))) :=
    inferInstance
  exact this.surj

theorem bcP_image_preimage (Y : Set Z) : bcP gS K' '' (bcP gS K' ⁻¹' Y) = Y :=
  Set.image_preimage_eq Y (bcP_surjective gS K')

theorem bcComb_add_smul {J : Type} [Fintype J] (b : J → Γ(L, ⊤)) (c d : J → K') (u : K') :
    bcComb gS K' L b c + algebraMapΓ (bcQ gS K') u • bcComb gS K' L b d =
      bcComb gS K' L b (fun i => c i + u * d i) := by
  unfold bcComb
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_mul, add_smul, mul_smul]

theorem bcSec_expand {J : Type} [Fintype J]
    (b : letI := kModule gS L; Module.Basis J k Γ(L, ⊤)) (s : Γ(L, ⊤)) :
    letI := kModule gS L
    bcSec gS K' L s = bcComb gS K' L (fun i => b i) (fun i => algebraMap k K' (b.repr s i)) := by
  letI := kModule gS L
  conv_lhs => rw [← b.sum_repr s]
  show bcSecHom gS K' L (∑ i, b.repr s i • b i) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact bcSec_smul gS K' L (b.repr s i) (b i)

end Bridge

section Fin

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] (ι : Zs ⟶ X) [IsClosedImmersion ι]
  (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]

/-- Global sections of `ι^* A^{m}` on a closed subscheme `Zs` of an `NPVar` are finite dimensional. -/
theorem finiteDimensional_Γ_res' (hX : NPVar X k f) (m : ℕ) :
    FiniteDimensional k (Stacks.Bertini.globalSections k (ι ≫ f) (resMod ι A m)) := by
  haveI := hX.isProper
  haveI : IsProper (ι ≫ f) := inferInstance
  have : (resMod ι A m).IsCoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible Zs _
  have := AlgebraicGeometry.finiteDimensional_globalSectionsOverField (k := k) (f := ι ≫ f)
    (resMod ι A m)
  exact LinearEquiv.finiteDimensional
    (Stacks.Chow.BertiniChain.globalSectionsLinearEquiv k (ι ≫ f) _).symm

theorem finiteDimensional_Γ_res (hX : NPVar X k f) (m : ℕ) :
    letI := kModule (ι ≫ f) (resMod ι A m); FiniteDimensional k Γ(resMod ι A m, ⊤) :=
  finiteDimensional_Γ_res' ι A hX m

end Fin

end KLOS.Lsim.Dense

end
