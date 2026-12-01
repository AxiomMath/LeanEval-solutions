module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEnd
public import CFSG.LieType.HighestRoot.CentTwistedE6Three

/-!
# ²E₆ item I3(C), layer 0b: `psiAd` of the rank-one elements `xx j a`, `yy j a`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Isogeny
  CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Minuscule.MinData.Valid

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem psiAd_mul_coe (g h : fixedGroup k θ) : psiAd (g * h) = psiAd g * psiAd h := map_mul _ g h

/-- orbit nodes (`j = 0`: `{α₁, α₆}`; `j = 1`: `{α₃, α₅}`) -/
theorem psiAd_xx_0 {h0 : 0 < Tag.rank .F4} (a : k) :
    psiAd (xx hθ ⟨0, h0⟩ a) = xUnit Tag.E6 k (nd 0) a * xUnit Tag.E6 k (nd 5) (θ a) := by
  have h : ((xx hθ ⟨0, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 0) 1) a * e6Data_valid.xm k (Pi.single (nd 5) 1) (θ a) :=
    slOrbitHom_upper θ hθ (Or.inr ⟨rfl, rfl⟩) a
  rw [psiAd_apply, h, map_mul, Subgroup.coe_mul, e6Isogeny_xm_single, e6Isogeny_xm_single,
    eltElement_simpleRoot, eltElement_simpleRoot]
  rfl

theorem psiAd_xx_1 {h0 : 1 < Tag.rank .F4} (a : k) :
    psiAd (xx hθ ⟨1, h0⟩ a) = xUnit Tag.E6 k (nd 2) a * xUnit Tag.E6 k (nd 4) (θ a) := by
  have h : ((xx hθ ⟨1, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 2) 1) a * e6Data_valid.xm k (Pi.single (nd 4) 1) (θ a) :=
    slOrbitHom_upper θ hθ (Or.inl ⟨rfl, rfl⟩) a
  rw [psiAd_apply, h, map_mul, Subgroup.coe_mul, e6Isogeny_xm_single, e6Isogeny_xm_single,
    eltElement_simpleRoot, eltElement_simpleRoot]
  rfl

theorem psiAd_yy_0 {h0 : 0 < Tag.rank .F4} (a : k) :
    psiAd (yy hθ ⟨0, h0⟩ a) = yUnit Tag.E6 k (nd 0) a * yUnit Tag.E6 k (nd 5) (θ a) := by
  have h : ((yy hθ ⟨0, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single (nd 0) 1) a * e6Data_valid.xm k (-Pi.single (nd 5) 1) (θ a) :=
    slOrbitHom_lower θ hθ (Or.inr ⟨rfl, rfl⟩) a
  rw [psiAd_apply, h, map_mul, Subgroup.coe_mul, e6Isogeny_xm_neg_single, e6Isogeny_xm_neg_single]
  simp only [RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

theorem psiAd_yy_1 {h0 : 1 < Tag.rank .F4} (a : k) :
    psiAd (yy hθ ⟨1, h0⟩ a) = yUnit Tag.E6 k (nd 2) a * yUnit Tag.E6 k (nd 4) (θ a) := by
  have h : ((yy hθ ⟨1, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single (nd 2) 1) a * e6Data_valid.xm k (-Pi.single (nd 4) 1) (θ a) :=
    slOrbitHom_lower θ hθ (Or.inl ⟨rfl, rfl⟩) a
  rw [psiAd_apply, h, map_mul, Subgroup.coe_mul, e6Isogeny_xm_neg_single, e6Isogeny_xm_neg_single]
  simp only [RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

/-- fixed nodes (`j = 2`: `α₄`, `j = 3`: `α₂`) -/
theorem psiAd_xx_2 {h0 : 2 < Tag.rank .F4} (a : fixedFieldE6 θ) :
    psiAd (xx hθ ⟨2, h0⟩ a) = xUnit Tag.E6 k (nd 3) (a : k) := by
  have h : ((xx hθ ⟨2, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 3) 1) (a : k) := by
    change (slFixedHom θ (a := nd 3) (by decide) (slUpper (fixedFieldE6 θ) a) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val]
    exact slE_upper (nd 3) (a : k)
  rw [psiAd_apply, h, e6Isogeny_xm_single, eltElement_simpleRoot]
  rfl

theorem psiAd_xx_3 {h0 : 3 < Tag.rank .F4} (a : fixedFieldE6 θ) :
    psiAd (xx hθ ⟨3, h0⟩ a) = xUnit Tag.E6 k (nd 1) (a : k) := by
  have h : ((xx hθ ⟨3, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (Pi.single (nd 1) 1) (a : k) := by
    change (slFixedHom θ (a := nd 1) (by decide) (slUpper (fixedFieldE6 θ) a) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val]
    exact slE_upper (nd 1) (a : k)
  rw [psiAd_apply, h, e6Isogeny_xm_single, eltElement_simpleRoot]
  rfl

theorem psiAd_yy_2 {h0 : 2 < Tag.rank .F4} (a : fixedFieldE6 θ) :
    psiAd (yy hθ ⟨2, h0⟩ a) = yUnit Tag.E6 k (nd 3) (a : k) := by
  have h : ((yy hθ ⟨2, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single (nd 3) 1) (a : k) := by
    change (slFixedHom θ (a := nd 3) (by decide) (slLower (fixedFieldE6 θ) a) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val]
    exact slE_lower (nd 3) (a : k)
  rw [psiAd_apply, h, e6Isogeny_xm_neg_single]
  simp only [RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

theorem psiAd_yy_3 {h0 : 3 < Tag.rank .F4} (a : fixedFieldE6 θ) :
    psiAd (yy hθ ⟨3, h0⟩ a) = yUnit Tag.E6 k (nd 1) (a : k) := by
  have h : ((yy hθ ⟨3, h0⟩ a : fixedGroup k θ) : e6Data_valid.minGroup k) =
      e6Data_valid.xm k (-Pi.single (nd 1) 1) (a : k) := by
    change (slFixedHom θ (a := nd 1) (by decide) (slLower (fixedFieldE6 θ) a) :
      e6Data_valid.minGroup k) = _
    rw [slFixedHom_val]
    exact slE_lower (nd 1) (a : k)
  rw [psiAd_apply, h, e6Isogeny_xm_neg_single]
  simp only [RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

end CFSG.LeanEval.Ore.TwistedE6Core
