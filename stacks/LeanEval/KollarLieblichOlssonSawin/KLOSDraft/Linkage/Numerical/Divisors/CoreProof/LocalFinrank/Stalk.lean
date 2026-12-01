module

public import StacksFrontier.AlgebraicGeometry.ClosedImmersionStalkLength
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Support.FibreStalkBridges
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Defs

set_option maxSynthPendingDepth 3

/-!
# Stalks of the scheme-theoretic intersection `I ∩ V`

For ideal sheaves `I, V` on `X`, the scheme `(I.comap V.ι).subscheme` is the scheme-theoretic
intersection `V(I) ∩ V(V)`, and `compι I V = (I.comap V.ι).ι ≫ V.ι` is a closed immersion into `X`
with kernel `I ⊔ V`.  At a point `w` the stalk is `𝒪_{X,x} / (I_x + V_x)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.CoreProof.LocalFinrank

variable {X : Scheme.{u}} (I V : X.IdealSheafData)

/-- The closed immersion `V(I.comap V.ι) ⟶ V(V) ⟶ X`. -/
abbrev compι : (I.comap V.subschemeι).subscheme ⟶ X :=
  (I.comap V.subschemeι).subschemeι ≫ V.subschemeι

/-- `ker (stalkMap (compι I V) w) = I_x ⊔ V_x`. -/
theorem ker_stalkMap_compι (w : (I.comap V.subschemeι).subscheme) :
    RingHom.ker ((compι I V).stalkMap w).hom =
      IdealSheafData.stalk I (compι I V w) ⊔ IdealSheafData.stalk V (compι I V w) := by
  have hq : Function.Surjective (V.subschemeι.stalkMap ((I.comap V.subschemeι).subschemeι w)).hom :=
    Scheme.Hom.stalkMap_surjective _ _
  have h1 : (compι I V).stalkMap w = V.subschemeι.stalkMap ((I.comap V.subschemeι).subschemeι w) ≫
      (I.comap V.subschemeι).subschemeι.stalkMap w := Scheme.Hom.stalkMap_comp _ _ _
  have h2 := Scheme.IdealSheafData.ker_stalkMap_subschemeι (I.comap V.subschemeι) w
  have h3 := Scheme.IdealSheafData.ker_stalkMap_subschemeι V
    ((I.comap V.subschemeι).subschemeι w)
  have key : RingHom.ker ((compι I V).stalkMap w).hom =
      Ideal.comap (V.subschemeι.stalkMap ((I.comap V.subschemeι).subschemeι w)).hom
        (RingHom.ker ((I.comap V.subschemeι).subschemeι.stalkMap w).hom) := by
    ext y
    have := congrArg (fun f => f.hom y) h1
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    simp only [RingHom.mem_ker, Ideal.mem_comap]
    exact Iff.of_eq (congrArg (· = 0) this)
  rw [key, h2]
  change _ = IdealSheafData.stalk I (V.subschemeι ((I.comap V.subschemeι).subschemeι w)) ⊔
    IdealSheafData.stalk V (V.subschemeι ((I.comap V.subschemeι).subschemeι w))
  simp only [Scheme.IdealSheafData.stalkIdeal_eq_stalk] at h3 ⊢
  rw [IdealSheafData.stalk_comap, Ideal.comap_map_of_surjective _ hq,
    ← RingHom.ker_eq_comap_bot, h3]


/-- `ℓ(𝒪_{T,w}) = ℓ_R(R / (I_x + V_x))` for `R = 𝒪_{X,x}`. -/
theorem length_stalk_compι (w : (I.comap V.subschemeι).subscheme) :
    Module.length ((I.comap V.subschemeι).subscheme.presheaf.stalk w)
        ((I.comap V.subschemeι).subscheme.presheaf.stalk w) =
      Module.length (X.presheaf.stalk (compι I V w))
        (X.presheaf.stalk (compι I V w) ⧸
          (IdealSheafData.stalk I (compι I V w) ⊔ IdealSheafData.stalk V (compι I V w))) := by
  rw [← ker_stalkMap_compι I V w]
  exact AlgebraicGeometry.Module.length_self_eq_length_quotient_ker _
    (Scheme.Hom.stalkMap_surjective (compι I V) w)

/-- If the intersection scheme is reduced, so is `R / (I_x + V_x)`. -/
theorem isReduced_quotient_stalk_sup [IsReduced (I.comap V.subschemeι).subscheme]
    (w : (I.comap V.subschemeι).subscheme) :
    _root_.IsReduced (X.presheaf.stalk (compι I V w) ⧸
          (IdealSheafData.stalk I (compι I V w) ⊔ IdealSheafData.stalk V (compι I V w))) := by
  rw [← ker_stalkMap_compι I V w]
  let e := RingHom.quotientKerEquivOfSurjective (Scheme.Hom.stalkMap_surjective (compι I V) w)
  exact isReduced_of_injective e.toRingHom e.injective

theorem range_compι : Set.range (compι I V) = (I.support : Set X) ∩ (V.support : Set X) := by
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_comap,
    TopologicalSpace.Closeds.coe_preimage, Set.image_preimage_eq_inter_range,
    Scheme.IdealSheafData.range_subschemeι, Set.inter_comm]

/-- Every point of `V(I) ∩ V(V)` comes from the intersection scheme. -/
theorem exists_compι_eq {x : X} (hI : x ∈ I.support) (hV : x ∈ V.support) :
    ∃ w, compι I V w = x := by
  have : x ∈ Set.range (compι I V) := by
    rw [range_compι]; exact ⟨hI, hV⟩
  exact this

end KLOS.CoreProof.LocalFinrank

end
