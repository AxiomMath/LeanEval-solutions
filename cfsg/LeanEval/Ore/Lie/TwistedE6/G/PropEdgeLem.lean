module

public import LeanEval.Ore.Lie.TwistedE6.G.PropVec

/-!
# ²E₆ propagation: root operators of an orbit on weight basis vectors
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
  MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem Eo_apply (j : Fin (Tag.rank .F4)) (x : Fin e6Data.d →₀ k) (w : Fin e6Data.d) :
    Eo k j x w = if e6Data.wt w (nodeR j) = 1 then x (e6Data_valid.sRefl (nodeR j) w) else 0 :=
  rootOp_pos_apply _ _ _

theorem Fo_apply (j : Fin (Tag.rank .F4)) (x : Fin e6Data.d →₀ k) (w : Fin e6Data.d) :
    Fo k j x w = if e6Data.wt w (nodeR j) = -1 then x (e6Data_valid.sRefl (nodeR j) w) else 0 :=
  rootOp_neg_apply _ _ _

theorem Eo_single_zero (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d}
    (h : e6Data.wt v (nodeR j) ≠ -1) : Eo k j (Finsupp.single v 1) = 0 := by
  rw [Eo, e6Data_valid.rootOp_single, e6Data_valid.toEnd_simpleE_single, if_neg h]

theorem Fo_single (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d}
    (h : e6Data.wt v (nodeR j) = 1) :
    Fo k j (Finsupp.single v 1) = Finsupp.single (e6Data_valid.sRefl (nodeR j) v) 1 := by
  rw [Fo, e6Data_valid.rootOp_neg_single, e6Data_valid.toEnd_simpleF_single, if_pos h]

theorem Eo'_apply_zero (j : Fin (Tag.rank .F4)) (x : Fin e6Data.d →₀ k) {w : Fin e6Data.d}
    (h : ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt w i ≠ 1) : Eo' k j x w = 0 := by
  have key : ∀ j : Fin (Tag.rank .F4), j.val < 2 → nodeS j ≠ nodeR j := by decide +kernel
  match j, h with
  | ⟨0, hj⟩, h =>
    rw [Eo', rootOp_pos_apply, if_neg (h _ (nodeS_mem ⟨0, hj⟩) (key _ (by simp)))]
  | ⟨1, hj⟩, h =>
    rw [Eo', rootOp_pos_apply, if_neg (h _ (nodeS_mem ⟨1, hj⟩) (key _ (by simp)))]
  | ⟨2, hj⟩, _ => rfl
  | ⟨3, hj⟩, _ => rfl

theorem mat_xx_single (j : Fin (Tag.rank .F4)) {v : Fin e6Data.d}
    (h1 : e6Data.wt v (nodeR j) ≠ -1)
    (h2 : ∀ i ∈ orbNodes j, i ≠ nodeR j → e6Data.wt v i ≠ -1) (c : Apar θ j) :
    mat (xx hθ j c) (Finsupp.single v 1) = Finsupp.single v 1 := by
  have hX1 : (1 + par' j c • Eo' k j) (Finsupp.single v 1) = Finsupp.single v 1 := by
    rw [LinearMap.add_apply, Module.End.one_apply, LinearMap.smul_apply, Eo'_single j h2,
      smul_zero, add_zero]
  rw [mat_xx hθ, Module.End.mul_apply, hX1, LinearMap.add_apply, Module.End.one_apply,
    LinearMap.smul_apply, Eo_single_zero j h1, smul_zero, add_zero]

end CFSG.LeanEval.Ore.TwistedE6Core
