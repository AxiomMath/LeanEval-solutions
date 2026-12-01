module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaiseXfer
public import CFSG.LieType.Steinberg.Isogeny.TwistedE6

/-!
# ²E₆ base case, lower step: the adjoint image of `yy j w`

`e6IsogenyFixed` sends `yy j w` to the product of the `xUnit` operators of the `E₆` simple roots in the
orbit of the relative node (`w` for a fixed node, `(w, θ w)` for a pair).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Isogeny MinData.Valid CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem vSL_eq_slLower {K : Type*} [Field K] (c : K) :
    vSL c = slLower K c := by
  apply Subtype.ext; rfl

theorem e6Isogeny_ym (i : Fin (Tag.rank .E6)) (c : k) :
    ((e6IsogenyT k (e6Data_valid.xm k (-Pi.single i 1) c) : adjointGroup TwistTag.E6.tag k) :
      ModGL TwistTag.E6.tag k) = yUnit Tag.E6 k i c := by
  have h : e6IsogenyT k (e6Data_valid.xm k (-Pi.single i 1) c) =
      (rootOperatorFamily .E6).eltElement (-simpleRoot .E6 i) c := e6Isogeny_xm_neg_single k i c
  rw [h, eltElement_neg_simpleRoot_E6]
  rfl

theorem e6IsoFixed_slFixed_lower {a : Fin (Tag.rank .E6)} (ha : rhoPerm a = a)
    (w : ↥(fixedFieldE6 θ)) :
    (e6IsogenyFixed θ (slFixedHom θ ha (vSL w)) : ModGL TwistTag.E6.tag k) =
      yUnit Tag.E6 k a (w : k) := by
  have h : (slFixedHom θ ha (vSL w) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single a 1) (w : k) := by
    rw [slFixedHom_val, vSL_eq_slLower]
    have : Matrix.SpecialLinearGroup.map (fixedFieldE6 θ).subtype (slLower ↥(fixedFieldE6 θ) w) =
        slLower k (w : k) := by
      apply Subtype.ext
      ext x y
      rw [Matrix.SpecialLinearGroup.map_apply_coe]
      fin_cases x <;> fin_cases y <;> simp [slLower, RingHom.mapMatrix_apply]
    rw [this]; exact slE_lower a _
  rw [e6IsogenyFixed_apply]
  change ((e6IsogenyT k (slFixedHom θ ha (vSL w) : e6Data_valid.minGroup k) :
    adjointGroup TwistTag.E6.tag k) : ModGL TwistTag.E6.tag k) = _
  rw [h]; exact e6Isogeny_ym a _

theorem e6IsoFixed_slOrbit_lower {a b : Fin (Tag.rank .E6)}
    (hab : (a = nd 2 ∧ b = nd 4) ∨ (a = nd 0 ∧ b = nd 5)) (w : k) :
    (e6IsogenyFixed θ (slOrbitHom θ hθ hab (vSL w)) : ModGL TwistTag.E6.tag k) =
      yUnit Tag.E6 k a w * yUnit Tag.E6 k b (θ w) := by
  have h : (slOrbitHom θ hθ hab (vSL w) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single a 1) w * e6Data_valid.xm k (-Pi.single b 1) (θ w) := by
    rw [vSL_eq_slLower]; exact slOrbitHom_lower θ hθ hab w
  rw [e6IsogenyFixed_apply]
  change ((e6IsogenyT k (slOrbitHom θ hθ hab (vSL w) : e6Data_valid.minGroup k) :
    adjointGroup TwistTag.E6.tag k) : ModGL TwistTag.E6.tag k) = _
  rw [h, map_mul]
  change ((e6IsogenyT k _ : adjointGroup TwistTag.E6.tag k) : ModGL TwistTag.E6.tag k) *
    ((e6IsogenyT k _ : adjointGroup TwistTag.E6.tag k) : ModGL TwistTag.E6.tag k) = _
  rw [e6Isogeny_ym a w, e6Isogeny_ym b (θ w)]
  rfl

end CFSG.LeanEval.Ore.TwistedE6Core
