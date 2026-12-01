module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Defs
import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedConnected

set_option maxSynthPendingDepth 3

/-!
# Step (4) of `lisci_geomConnected`: from a geometrically connected scheme structure on `W`
to `k[W] = k`.

If `C` is an ideal sheaf with support `W` (closed), `C.subscheme` geometrically connected and
`f` proper over a field `k` of characteristic `0`, then `Γ(redSub W, ⊤) = k`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits

universe u

namespace KLOS.Link.ExternalProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The inclusion of the reduced structure on the support into `C.subscheme`. -/
theorem exists_incl (C : X.IdealSheafData) (W : Set X) (hW : IsClosed W)
    (hC : (C.support : Set X) = W) :
    ∃ i : redSub W ⟶ C.subscheme, i ≫ C.subschemeι = redSubι W ∧ Function.Surjective i := by
  have hcl : closure W = W := hW.closure_eq
  have hle : C ≤ redIdeal W := by
    refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp ?_
    intro x hx
    have : x ∈ closure W := hx
    rw [hcl] at this
    show x ∈ (C.support : Set X)
    rw [hC]; exact this
  refine ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle, ?_⟩
  intro x
  have h1 : C.subschemeι x ∈ Set.range (redSubι W) := by
    have : C.subschemeι x ∈ (C.support : Set X) := by
      rw [← C.range_subschemeι]; exact ⟨x, rfl⟩
    rw [hC] at this
    have h2 : Set.range (redSubι W) = W := by
      show Set.range (redIdeal W).subschemeι = W
      rw [Scheme.IdealSheafData.range_subschemeι]
      unfold redIdeal
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
      exact hcl
    rw [h2]; exact this
  obtain ⟨t, ht⟩ := h1
  refine ⟨t, ?_⟩
  have hi := Scheme.IdealSheafData.inclusion_subschemeι hle
  have : C.subschemeι (Scheme.IdealSheafData.inclusion hle t) = C.subschemeι x := by
    have h3 : C.subschemeι (Scheme.IdealSheafData.inclusion hle t) =
        (redIdeal W).subschemeι t := by
      rw [← hi]; rfl
    exact h3.trans ht
  exact C.subschemeι.isEmbedding.injective this

theorem redSubι_isClosedImmersion (W : Set X) : IsClosedImmersion (redSubι W) :=
  inferInstanceAs (IsClosedImmersion (Scheme.IdealSheafData.vanishingIdeal
    (⟨closure W, isClosed_closure⟩ : TopologicalSpace.Closeds X)).subschemeι)

/-- Geometric connectedness transfers along a surjective closed immersion. -/
theorem geometricallyConnected_comp_of_surjective {T C S : Scheme.{u}} (i : T ⟶ C)
    [IsClosedImmersion i] [Surjective i] (g : C ⟶ S) [GeometricallyConnected g] :
    GeometricallyConnected (i ≫ g) := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have hP : IsPullback (pullback.fst g y) (pullback.snd g y) g y := IsPullback.of_hasPullback g y
  have hrect : IsPullback fst snd (i ≫ g) y := h
  have hw : (fst ≫ i) ≫ g = snd ≫ y := by rw [Category.assoc]; exact h.w
  let φ : Z ⟶ pullback g y := pullback.lift (fst ≫ i) snd hw
  have hφ1 : φ ≫ pullback.fst g y = fst ≫ i := pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd g y = snd := pullback.lift_snd _ _ _
  have hL : IsPullback φ fst (pullback.fst g y) i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd g y) (v₁₂ := pullback.fst g y) ?_ hφ1 hP.flip
    rw [hφ2]; exact hrect.flip
  have hci : IsClosedImmersion φ := MorphismProperty.of_isPullback hL.flip (inferInstance : IsClosedImmersion i)
  have hsu : Surjective φ := MorphismProperty.of_isPullback hL.flip (inferInstance : Surjective i)
  have hC : ConnectedSpace ↥(pullback g y) :=
    ‹GeometricallyConnected g›.geometrically_connectedSpace y _ _ hP
  let e : Z ≃ₜ ↥(pullback g y) := φ.isEmbedding.toHomeomorphOfSurjective hsu.surj
  exact e.symm.surjective.connectedSpace e.symm.continuous

open Stacks.AlgebraicGeometry.ProperSectionsGeom Stacks.AlgebraicGeometry in
/-- For a proper geometrically connected scheme over a field of characteristic zero, which is
reduced, `k → Γ(X, ⊤)` is bijective. -/
theorem bijective_of_geometricallyConnected [CharZero k] {T : Scheme.{u}} (g : T ⟶ Spec (.of k))
    [IsProper g] [IsReduced T] [GeometricallyConnected g] :
    letI := gammaAlg g
    Function.Bijective (algebraMap k Γ(T, ⊤)) := by
  letI alg : Algebra k Γ(T, ⊤) := gammaAlg g
  have hint : Algebra.IsIntegral k Γ(T, ⊤) := ⟨fun x => by
    rw [_root_.IsIntegral]
    exact ProperGeomConnected.isIntegral_toSpecΓ_algebraMap g x⟩
  letI fieldΓ : Field Γ(T, ⊤) := (isField_globalSections_of_geometricallyConnected k g).toField
  have halg : Algebra.IsAlgebraic k Γ(T, ⊤) := Algebra.IsIntegral.isAlgebraic
  have hpi : IsPurelyInseparable k Γ(T, ⊤) :=
    (separableClosure.eq_bot_iff (F := k) (E := Γ(T, ⊤))).1
      ((separableClosure.eq_bot_iff_geometricallyIrreducible k Γ(T, ⊤)).2
        (isGeometricallyIrreducible_globalSections_of_isProper k g))
  have hsep : Algebra.IsSeparable k Γ(T, ⊤) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable k Γ(T, ⊤)

theorem geomConn_of_ideal [CharZero k] (hf : IsProper f) (C : X.IdealSheafData) (W : Set X)
    (hW : IsClosed W) (hC : (C.support : Set X) = W)
    (hconn : GeometricallyConnected (C.subschemeι ≫ f)) :
    letI := gammaAlg (redSubι W ≫ f)
    Function.Bijective (algebraMap k Γ(redSub W, ⊤)) := by
  obtain ⟨i, hi, hsurj⟩ := exists_incl C W hW hC
  haveI : Surjective i := ⟨hsurj⟩
  haveI : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ C.subschemeι) := by
      rw [hi]; exact redSubι_isClosedImmersion W
    exact IsClosedImmersion.of_comp i C.subschemeι
  haveI : GeometricallyConnected (redSubι W ≫ f) := by
    rw [← hi, Category.assoc]
    exact geometricallyConnected_comp_of_surjective i _
  haveI : IsProper (redSubι W ≫ f) := by
    haveI : IsClosedImmersion (redSubι W) := redSubι_isClosedImmersion W
    infer_instance
  haveI : IsReduced (redSub W) := by
    unfold redSub redIdeal; infer_instance
  exact bijective_of_geometricallyConnected (redSubι W ≫ f)

end KLOS.Link.ExternalProofs

end
