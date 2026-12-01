module

public import LeanEval.Ore.Lie.TwistedE6.G.SU6Root

/-!
# Unitary root elements of `SU₆(k)` in characteristic 2 (the `SU₆` embedding)

* `tau_tv6`: `τ (1 + c E_{ab}) = 1 + θ c E_{5-b,5-a}`;
* fixed roots (`a + b = 5`): `1 + c E_{ab} ∈ SU₆` iff `θ c = c`;
* paired roots: `(1 + c E_{ab})(1 + θ c E_{5-b,5-a}) ∈ SU₆`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedE6
  Matrix
open scoped MatrixGroups commutatorElement

theorem rho_gam : ∀ a b : Fin 6, a ≠ b → CFSG.LieType.Steinberg.TwistedE6.rho (gam a b) = gam b.rev a.rev := by
  unfold gam gamPos su6Node; decide +kernel

theorem gam_inj : ∀ a b a' b' : Fin 6, a ≠ b → a' ≠ b' → gam a b = gam a' b' → a = a' ∧ b = b' := by
  unfold gam gamPos su6Node; decide +kernel

theorem gam_surj : ∀ γ, IsRoot .E6 γ → γ (nd 1) = 0 → ∃ a b : Fin 6, a ≠ b ∧ γ = gam a b := by
  intro γ hγ h1
  rw [← mem_e6L_iff] at hγ
  revert γ
  unfold gam gamPos su6Node; decide +kernel

theorem su6_conj_gen : ∀ a b : Fin 6,
    Jz * Eint b a * -Jz = Eint b.rev a.rev ∨ Jz * Eint b a * -Jz = -Eint b.rev a.rev := by
  unfold Jz Eint; decide +kernel

variable {k : Type*} [Field k] (θ : k →+* k)

theorem neg_eq_self_char2 (h2 : (2 : k) = 0) (x : k) : -x = x := by linear_combination (-x) * h2

theorem tau_tv6 (h2 : (2 : k) = 0) (a b : Fin 6) (hab : a ≠ b) (c : k) :
    tau θ (tv6 a b hab c) =
      tv6 b.rev a.rev (fun h => hab (Fin.rev_injective h).symm) (θ c) := by
  apply Subtype.ext
  rw [tau_val, tauM_tv6, coe_tv6, single_eq_map]
  rcases su6_conj_gen a b with h | h
  · rw [h, neg_eq_self_char2 h2]
  · rw [h, map_negM, smul_neg, neg_smul, neg_neg]

end CFSG.LeanEval.Ore.TwistedE6Core
