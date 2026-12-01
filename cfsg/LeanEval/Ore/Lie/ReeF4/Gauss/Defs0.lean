module

public import LeanEval.Ore.Lie.ReeF4.Assembly
public import CFSG.LieType.Simplicity.ReeLarge

/-!
# ²F₄ Gauss: basic definitions shared by `Steps` and the `H2*` files (import-cycle breaker)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- `V = w₀ U w₀⁻¹`, the opposite unipotent radical inside `²F₄(K)`. -/
@[expose] def reeF4V (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K ReeTag.F4.prime] :
    Subgroup (reeFixed ReeTag.F4 K m) :=
  (reeUnipPart ReeTag.F4 K m).map (MulAut.conj (reeLongRep ReeTag.F4 K m)).toMonoidHom

/-- `U ≤ B` in the fixed group. -/
theorem reeUnip_le_reeBorel : reeUnipPart ReeTag.F4 K m ≤ reeBorelPart ReeTag.F4 K m :=
  fun _ hx => (nativeData ReeTag.F4.tag K).U_le_B hx

/-- Simple-root coordinates nonzero: the `α₁/α₄` coordinate (index 0) of the `U`-part. -/
@[expose] def SimpleNeU (x : Fin 12 → K) : Prop := x 0 ≠ 0

end CFSG.LeanEval.Ore
