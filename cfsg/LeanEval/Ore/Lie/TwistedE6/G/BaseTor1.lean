module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseTor0

/-!
# ²E₆ base case (I3-base), torus layer 1: trivial on the simple roots ⇒ central
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule
  CFSG.LieType.Steinberg.TwistedE6

variable {k : Type} [Field k]

/-- every weight of the 27-dimensional module is the lowest one plus an element of the root lattice -/
@[expose] def gammaTab27 : Fin 27 → Fin (Tag.rank .E6) → ℤ := ![
  ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![-1, 0, -1, 0, 0, 0], ![-1, 0, -1, -1, 0, 0],
  ![-1, -1, -1, -1, 0, 0], ![-1, 0, -1, -1, -1, 0], ![-1, -1, -1, -1, -1, 0],
  ![-1, 0, -1, -1, -1, -1], ![-1, -1, -1, -2, -1, 0], ![-1, -1, -1, -1, -1, -1],
  ![-1, -1, -2, -2, -1, 0], ![-1, -1, -1, -2, -1, -1], ![-2, -1, -2, -2, -1, 0],
  ![-1, -1, -2, -2, -1, -1], ![-1, -1, -1, -2, -2, -1], ![-2, -1, -2, -2, -1, -1],
  ![-1, -1, -2, -2, -2, -1], ![-2, -1, -2, -2, -2, -1], ![-1, -1, -2, -3, -2, -1],
  ![-2, -1, -2, -3, -2, -1], ![-1, -2, -2, -3, -2, -1], ![-2, -2, -2, -3, -2, -1],
  ![-2, -1, -3, -3, -2, -1], ![-2, -2, -3, -3, -2, -1], ![-2, -2, -3, -4, -2, -1],
  ![-2, -2, -3, -4, -3, -1], ![-2, -2, -3, -4, -3, -2]]

theorem gammaTab27_spec : ∀ (a : Fin 27) (j : Fin (Tag.rank .E6)),
    e6Data.wt (a : ℕ) j = e6Data.wt 0 j + MinData.toWeight (τ := .E6) (gammaTab27 a) j := by
  decide +kernel

theorem e6d : e6Data.d = 27 := rfl

@[expose] def gammaTab (a : Fin e6Data.d) : Fin (Tag.rank .E6) → ℤ := gammaTab27 (Fin.cast e6d a)

theorem gammaTab_spec (a : Fin e6Data.d) (j : Fin (Tag.rank .E6)) :
    e6Data.wt a j = e6Data.wt 0 j + MinData.toWeight (τ := .E6) (gammaTab a) j := by
  have := gammaTab27_spec (Fin.cast e6d a) j
  simpa [gammaTab] using this

theorem toWeight_eq_sum (γ : Fin (Tag.rank .E6) → ℤ) :
    MinData.toWeight (τ := .E6) γ = ∑ i, γ i • MinData.toWeight (τ := .E6) (Pi.single i 1) := by
  funext j
  simp only [MinData.toWeight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.single_apply]
  ring

theorem charHom_toWeight_zero (u : Fin (Tag.rank .E6) → kˣ)
    (h : ∀ i, chi u (Pi.single i 1) = 1) (γ : Fin (Tag.rank .E6) → ℤ) :
    MinData.Valid.charHom k u (MinData.toWeight (τ := .E6) γ) = 0 := by
  rw [toWeight_eq_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : MinData.Valid.charHom k u (MinData.toWeight (τ := .E6) (Pi.single i 1)) = 0 := by
    have := h i
    unfold chi at this
    have h2 : (Additive.toMul (MinData.Valid.charHom k u (MinData.toWeight (τ := .E6) (Pi.single i 1))) : kˣ) = 1 :=
      Units.ext this
    exact Additive.toMul.injective (by rw [h2]; rfl)
  rw [map_zsmul, h1, smul_zero]

theorem diagOp_const (c : k) {d : ℕ} : diagOp (fun _ : Fin d => c) = c • (1 : Module.End k (Fin d →₀ k)) :=
  ext_single fun a => by rw [diagOp_single, LinearMap.smul_apply, Module.End.one_apply]

/-- a torus element acting trivially on the simple root characters is scalar on the 27-dimensional module -/
theorem endo_torusHom_scalar (u : Fin (Tag.rank .E6) → kˣ) (h : ∀ i, chi u (Pi.single i 1) = 1) :
    ∃ c : k, e6Data_valid.endo k (torusHom k u) = c • 1 := by
  refine ⟨((Additive.toMul (MinData.Valid.charHom k u (e6Data.wt 0)) : kˣ) : k), ?_⟩
  rw [endo_torusHom, diagHom_apply, ← diagOp_const]
  congr 1
  funext a
  have hw : e6Data.wt a = e6Data.wt 0 + MinData.toWeight (τ := .E6) (gammaTab a) :=
    funext (gammaTab_spec a)
  rw [hw, map_add, charHom_toWeight_zero u h (gammaTab a), add_zero]

theorem torusHom_central (u : Fin (Tag.rank .E6) → kˣ) (h : ∀ i, chi u (Pi.single i 1) = 1)
    (g : e6Data_valid.minGroup k) : g * torusHom k u = torusHom k u * g := by
  obtain ⟨c, hc⟩ := endo_torusHom_scalar u h
  apply e6Data_valid.endo_injective k
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

end CFSG.LeanEval.Ore.TwistedE6Core
