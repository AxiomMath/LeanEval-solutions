module

public import LeanEval.Ore.Lie.TwistedE6.G.Core
public import CFSG.LieType.Steinberg.TwistedE6.Unipotent

/-!
# ²E₆ base case (I3-base), torus layer 0: `torusHom u` acts on root groups by characters, and a torus
element acting trivially on the simple root groups is scalar on the 27-dimensional module
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k]

/-- the character of the root `γ` on `torusHom u` -/
@[expose] def chi (u : Fin (Tag.rank .E6) → kˣ) (γ : Fin (Tag.rank .E6) → ℤ) : k :=
  ((Additive.toMul (MinData.Valid.charHom k u (MinData.toWeight γ)) : kˣ) : k)

theorem torusHom_mul_xm (u : Fin (Tag.rank .E6) → kˣ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (c : k) :
    torusHom k u * e6Data_valid.xm k γ c = e6Data_valid.xm k γ (chi u γ * c) * torusHom k u := by
  apply e6Data_valid.endo_injective k
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm,
    endo_torusHom, diagHom_apply]
  have h := diagOp_mul_of_isSignedMap (e6Data_valid.isSignedMap_rootOp (R := k) hγ)
    (μ := fun a => ((Additive.toMul (MinData.Valid.charHom k u (e6Data.wt a)) : kˣ) : k))
    (μ' := fun a => ((Additive.toMul (MinData.Valid.charHom k u (e6Data.wt a)) : kˣ) : k))
    (c := chi u γ) (fun a b hab => by
      rw [hab, map_add, toMul_add, Units.val_mul, chi, mul_comm])
  rw [mul_add, mul_one, add_mul, one_mul, mul_smul_comm, h, smul_smul, smul_mul_assoc, mul_comm c]

theorem torusHom_conj_xm (u : Fin (Tag.rank .E6) → kˣ) {γ : Fin (Tag.rank .E6) → ℤ} (hγ : IsRoot .E6 γ) (c : k) :
    torusHom k u * e6Data_valid.xm k γ c * (torusHom k u)⁻¹ = e6Data_valid.xm k γ (chi u γ * c) := by
  rw [torusHom_mul_xm u hγ c, mul_inv_cancel_right]

end CFSG.LeanEval.Ore.TwistedE6Core
