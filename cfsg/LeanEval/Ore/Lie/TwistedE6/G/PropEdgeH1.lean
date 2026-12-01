module

public import LeanEval.Ore.Lie.TwistedE6.G.PropEdgeLem

/-!
# ²E₆ propagation across an orbit–orbit edge: the affine functional `Φ = entry v w` (H1)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LeanEval.Ore.GaussAbstract CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Universal MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem vW_wt_self {js jt : Fin (Tag.rank .F4)} {v : Fin e6Data.d}
    (h : e6Data.wt (vM js jt v) (nodeR jt) = -1) : e6Data.wt (vW js jt v) (nodeR jt) = 1 := by
  rw [vW, e6Data_valid.wt_sRefl_self, h]; rfl

theorem sRefl_vW (js jt : Fin (Tag.rank .F4)) (v : Fin e6Data.d) :
    e6Data_valid.sRefl (nodeR jt) (vW js jt v) = vM js jt v := by
  rw [vW, e6Data_valid.sRefl_sRefl]

theorem edge_H1 {js jt : Fin (Tag.rank .F4)} {v : Fin e6Data.d} (hF : EdgeFacts js jt v) {bad}
    (U : fixedGroup k θ) (a s : Apar θ jt) (b : Apar θ js)
    (hC : (e6tCore hθ bad).Coord js U b) :
    entry v (vW js jt v) (mat ((e6tCore hθ bad).x jt a * U * (e6tCore hθ bad).x jt (-s))) =
      entry v (vW js jt v) (mat U) + par jt a * par js b := by
  obtain ⟨c1, c2, c3, c4a, c4b, c4c, c5, c4d, c7⟩ := hF
  have hcoord : entry v (vM js jt v) (mat U) = par js b := coordT_gen hθ js c1 c3 hC
  have hx : ∀ c, (e6tCore hθ bad).x jt c = xx hθ jt c := fun c => rfl
  rw [hx, hx, entry_apply, mat_mul, mat_mul, Module.End.mul_apply, Module.End.mul_apply,
    mat_xx_single hθ jt c4a c4b (-s), mat_xx hθ jt a, Module.End.mul_apply]
  set u := mat U (Finsupp.single v 1) with hu
  have hy : ∀ x : Fin e6Data.d →₀ k, ((1 + par' jt a • Eo' k jt) x) (vW js jt v) =
      x (vW js jt v) := by
    intro x
    rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Eo'_apply_zero jt x c4d, smul_zero, add_zero]
  have hym : ∀ x : Fin e6Data.d →₀ k, ((1 + par' jt a • Eo' k jt) x) (vM js jt v) =
      x (vM js jt v) := by
    intro x
    rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, Eo'_apply_zero jt x c4c, smul_zero, add_zero]
  rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Finsupp.add_apply,
    Finsupp.smul_apply, hy, Eo_apply, if_pos (vW_wt_self c2), sRefl_vW, hym, smul_eq_mul]
  have e1 : u (vW js jt v) = entry v (vW js jt v) (mat U) := rfl
  have e2 : u (vM js jt v) = entry v (vM js jt v) (mat U) := rfl
  rw [e1, e2, hcoord]

end CFSG.LeanEval.Ore.TwistedE6Core
