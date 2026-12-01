module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEdgeH1
public import LeanEval.Ore.Lie.TwistedE6.G.DirtConj

/-!
# ²E₆ propagation across an orbit–orbit edge: the dirt affine function (H2)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem edge_H2 {js jt : Fin (Tag.rank .F4)} {v : Fin e6Data.d} (hF : EdgeFacts js jt v)
    (hne : js ≠ jt) (hadj2 : adj2 js jt = 0) {bad}
    {U1 : fixedGroup k θ} {bk : Apar θ js} (hCk : (e6tCore hθ bad).Coord js U1 bk)
    (hΦ : entry v (vW js jt v) (mat U1) ≠ 0) :
    ∃ κ e0 : k, ¬(κ = 0 ∧ e0 = 0) ∧ ∀ (x : Apar θ js) (c : Apar θ jt),
      (e6tCore hθ bad).Coord jt ((e6tCore hθ bad).y js (-x) *
        (U1 * (e6tCore hθ bad).x js (-bk)) * (e6tCore hθ bad).y js x) c →
        par jt c = e0 + κ * par js x := by
  obtain ⟨c1, c2, c3, c4a, c4b, c4c, c5, c4d, c7⟩ := hF
  obtain ⟨q0, hq0, hU⟩ := hCk
  have hq0' : q0 ∈ Rad (θ := θ) js := hq0
  have hUq : U1 * (e6tCore hθ bad).x js (-bk) = q0 := by
    rw [hU, mul_assoc, ← (e6tCore hθ bad).x_add, add_neg_cancel, (e6tCore hθ bad).x_zero, mul_one]
  have hwt : e6Data.wt (vW js jt v) =
      e6Data.wt (vM js jt v) + MinData.toWeight (Pi.single (nodeR jt) 1) := by
    rw [vW, e6Data_valid.wt_sRefl, MinData.reflectWeight_eq_add_of_eq_neg_one c2]
  obtain ⟨k01, k11, h1, h2, h3⟩ := conj_gen hθ js jt hne hq0' (vM js jt v) (vW js jt v) hwt
  obtain ⟨hk01, hk11⟩ := h2 hadj2
  set Q := mat q0 with hQ
  -- κ = Q[w,v]
  have hm1 : e6Data.wt (vM js jt v) (nodeR js) = 1 := by
    rw [vM, e6Data_valid.wt_sRefl_self, c1]; rfl
  have eκ1 : entry (vM js jt v) (vW js jt v) (Q * Fo k js) = entry v (vW js jt v) Q := by
    rw [entry_apply, Module.End.mul_apply, Fo_single js hm1]
    have : e6Data_valid.sRefl (nodeR js) (vM js jt v) = v := by
      rw [vM, e6Data_valid.sRefl_sRefl]
    rw [this]; rfl
  have eκ2 : entry (vM js jt v) (vW js jt v) (Fo k js * Q) = 0 := by
    rw [entry_apply, Module.End.mul_apply, Fo_apply, if_neg c7]
  refine ⟨entry v (vW js jt v) Q, entry (vM js jt v) (vW js jt v) Q, ?_, ?_⟩
  · rintro ⟨hκ, he⟩
    apply hΦ
    rw [hU, mat_mul, entry_apply]
    have hx : (e6tCore hθ bad).x js bk = xx hθ js bk := rfl
    have hX1 : (1 + par' js bk • Eo' k js) (Finsupp.single v 1) = Finsupp.single v 1 := by
      rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Eo'_single js c3,
        smul_zero, add_zero]
    rw [hx, mat_xx hθ, Module.End.mul_apply, Module.End.mul_apply, hX1, LinearMap.add_apply,
      Module.End.one_apply, LinearMap.smul_apply, Eo_single js c1, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply]
    have e1 : (Q (Finsupp.single v 1)) (vW js jt v) = entry v (vW js jt v) Q := rfl
    have e2 : (Q (Finsupp.single (e6Data_valid.sRefl (nodeR js) v) 1)) (vW js jt v) =
        entry (vM js jt v) (vW js jt v) Q := rfl
    rw [smul_eq_mul]
    change entry v (vW js jt v) Q + par js bk * entry (vM js jt v) (vW js jt v) Q = 0
    rw [hκ, he]; ring
  · intro x c hC
    rw [hUq] at hC
    have hc : entry (vM js jt v) (vW js jt v)
        (mat ((e6tCore hθ bad).y js (-x) * q0 * (e6tCore hθ bad).y js x)) = par jt c :=
      coordT_gen hθ jt c2 c5 hC
    have h3x := h3 x
    rw [hk01, hk11, eκ1, eκ2] at h3x
    change entry (vM js jt v) (vW js jt v) (mat (yy hθ js (-x) * q0 * yy hθ js x)) = par jt c at hc
    rw [h3x] at hc
    rw [← hc]; ring

end CFSG.LeanEval.Ore.TwistedE6Core
