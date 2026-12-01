module

public import LeanEval.FiveTransitive.D4TwRad7

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

attribute [local instance] commutatorElement

namespace D4Tw

section Hom

variable {K : Type} [Field K] (σ : K →+* K)

/-- the fixed subfield. -/
abbrev F0 : Subfield K := RingHom.eqLocusField σ (RingHom.id K)

theorem hF0 (c : F0 σ) : σ c = c := RingHom.mem_eqLocusField.1 c.2

/-- the group `³D₄(q)` as the fixed-point root group. -/
noncomputable abbrev G : Subgroup (ModGL TwistTag.D4.tag K) := graphFixedRootGroup TwistTag.D4 K σ

/-- inclusion `F0 → K` on multiplicative copies. -/
@[expose] def incl : Multiplicative (F0 σ) →* Multiplicative K :=
  AddMonoidHom.toMultiplicative ((F0 σ).subtype : F0 σ →+* K).toAddMonoidHom

theorem incl_apply (c : Multiplicative (F0 σ)) :
    incl σ c = Multiplicative.ofAdd ((c.toAdd : F0 σ) : K) := rfl

variable (hσ3 : ∀ c, σ (σ (σ c)) = c)
include hσ3

/-- the root group of a fixed radical root as a homomorphism into `G`. -/
@[expose] noncomputable def xFix (i : Fin 8) (hi : rho i = i) : Multiplicative (F0 σ) →* G σ :=
  ((pinnedHom TwistTag.D4.tag K (rad i)).comp (incl σ)).codRestrict (G σ) (fun c =>
    X_mem_G σ hσ3 hi (hF0 σ c.toAdd))

/-- `Z = x_θ(F_q)` -/
@[expose] noncomputable def zG : Multiplicative (F0 σ) →* G σ :=
  ((pinnedHom TwistTag.D4.tag K theta).comp (incl σ)).codRestrict (G σ) (fun c =>
    Xθ_mem_G σ hσ3 (hF0 σ c.toAdd))

/-- the homomorphism `c ↦ Y m c`. -/
@[expose] noncomputable def YHom {m : Fin 8} (hm : m = 2 ∨ m = 5) : Multiplicative K →* G σ where
  toFun c := ⟨Y σ m c.toAdd, Y_mem_G σ hσ3 hm _⟩
  map_one' := Subtype.ext (by
    simp only [toAdd_one, Y, map_zero, mul_zero]
    change X m 0 * X (rho m) 0 * X (rho (rho m)) 0 = 1
    simp [X, pinnedX_zero])
  map_mul' c d := Subtype.ext (Y_add hm c.toAdd d.toAdd)

theorem coe_xFix (i : Fin 8) (hi : rho i = i) (c : F0 σ) :
    ((xFix σ hσ3 i hi (Multiplicative.ofAdd c) : G σ) : ModGL TwistTag.D4.tag K) = X i (c : K) := rfl

theorem coe_zG (c : F0 σ) :
    ((zG σ hσ3 (Multiplicative.ofAdd c) : G σ) : ModGL TwistTag.D4.tag K) =
      pinnedX TwistTag.D4.tag K theta (c : K) := rfl

theorem coe_YHom {m : Fin 8} (hm : m = 2 ∨ m = 5) (c : K) :
    ((YHom σ hσ3 hm (Multiplicative.ofAdd c) : G σ) : ModGL TwistTag.D4.tag K) = Y σ m c := rfl

theorem zG_injective : Function.Injective (zG σ hσ3) := by
  intro a b h
  have h1 := congrArg Subtype.val h
  change pinnedX TwistTag.D4.tag K theta _ = pinnedX TwistTag.D4.tag K theta _ at h1
  have := pinnedX_injective _ _ _ h1
  exact Multiplicative.toAdd.injective (Subtype.ext this)

end Hom

end D4Tw

end CFSG.Applications.LeanEval.FiveTransitive
