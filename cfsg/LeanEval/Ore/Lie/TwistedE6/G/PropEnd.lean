module

public import LeanEval.Ore.Lie.TwistedE6.G.Inst
public import CFSG.LieType.Steinberg.Isogeny.E6
public import LeanEval.Ore.Lie.F4.GaussH2Base

/-!
# ²E₆ item I3(C), layer 0: the adjoint matrix of a twisted element

`psiAd : fixedGroup k θ →* ModGL E6 k` is the composite of the inclusion into `minGroup`, the isogeny
`e6Isogeny` and the inclusion into `GL(E₆-root module)`.  On the rank-one elements it is a product of
untwisted `xUnit`/`yUnit`, so the untwisted adjoint root calculus (`GaussH2*`) applies.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Isogeny
  CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

/-- the adjoint `E₆` matrix group element of a twisted element -/
@[expose] def psiAd : fixedGroup k θ →* ModGL Tag.E6 k :=
  ((adjointGroup Tag.E6 k).subtype.comp (e6Isogeny k)).comp (fixedGroup k θ).subtype

theorem psiAd_apply (U : fixedGroup k θ) :
    psiAd U = ((e6Isogeny k (U : e6Data_valid.minGroup k) : adjointGroup Tag.E6 k) : ModGL Tag.E6 k) :=
  rfl

theorem psiAd_xm_single (i : Fin (Tag.rank .E6)) (c : k) (h : e6Data_valid.xm k (Pi.single i 1) c ∈ fixedGroup k θ) :
    psiAd (⟨e6Data_valid.xm k (Pi.single i 1) c, h⟩ : fixedGroup k θ) = xUnit Tag.E6 k i c := by
  rw [psiAd_apply]
  change ((e6Isogeny k (e6Data_valid.xm k (Pi.single i 1) c) : adjointGroup Tag.E6 k) :
    ModGL Tag.E6 k) = _
  rw [e6Isogeny_xm_single, eltElement_simpleRoot]
  rfl


theorem psiAd_xm_neg_single (i : Fin (Tag.rank .E6)) (c : k)
    (h : e6Data_valid.xm k (-Pi.single i 1) c ∈ fixedGroup k θ) :
    psiAd (⟨e6Data_valid.xm k (-Pi.single i 1) c, h⟩ : fixedGroup k θ) = yUnit Tag.E6 k i c := by
  rw [psiAd_apply]
  change ((e6Isogeny k (e6Data_valid.xm k (-Pi.single i 1) c) : adjointGroup Tag.E6 k) :
    ModGL Tag.E6 k) = _
  rw [e6Isogeny_xm_neg_single]
  simp only [RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

/-- the parameter of the relative simple root `j`, viewed in `k` -/
@[expose] def aKp (θ : k →+* k) : (j : Fin (Tag.rank .F4)) → Apar θ j → k
  | ⟨0, _⟩ => fun a => a
  | ⟨1, _⟩ => fun a => a
  | ⟨2, _⟩ => fun (a : ↥(fixedFieldE6 θ)) => (a : k)
  | ⟨3, _⟩ => fun (a : ↥(fixedFieldE6 θ)) => (a : k)

theorem aKp_injective (j : Fin (Tag.rank .F4)) : Function.Injective (aKp θ j) := by
  rcases j with ⟨_ | _ | _ | _ | n, hn⟩
  · exact fun a b h => h
  · exact fun a b h => h
  · exact fun (a b : ↥(fixedFieldE6 θ)) h => Subtype.ext h
  · exact fun (a b : ↥(fixedFieldE6 θ)) h => Subtype.ext h
  · have : Tag.rank .F4 = 4 := rfl
    omega

end CFSG.LeanEval.Ore.TwistedE6Core
