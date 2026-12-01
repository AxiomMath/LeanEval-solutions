module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevi
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Torus

/-!
# ²E₆ route P: the torus element realising conjugation by `diag(d, 1)` on the `A₁(q)` factor

`symList θ t0 1 (t0²) (t0³)` with `t0³ = d⁻¹ ∈ F_q^×`: trivial character on the four `A₂` simple roots,
character `d` on `α₂` (the `A₁` root).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LeanEval.Ore.TwistedE6G

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem toWeight_neg' (v : Fin (Tag.rank .E6) → ℤ) (j : Fin (Tag.rank .E6)) :
    MinData.toWeight (-v) j = - MinData.toWeight v j := by
  simp [MinData.toWeight, Finset.sum_neg_distrib]

theorem HLchar_symList_neg (t0 t1 t2 t3 : kˣ) (γ : Fin (Tag.rank .E6) → ℤ) :
    HLchar (symList θ t0 t1 t2 t3) (-γ) = (HLchar (symList θ t0 t1 t2 t3) γ)⁻¹ := by
  simp only [HLchar_symList, toWeight_neg', zpow_neg, mul_inv]

section chars

variable (θ) (t0 t1 t2 t3 : kˣ)

theorem sym_nd0 : HLchar (symList θ t0 t1 t2 t3) (Pi.single (nd 0) 1) = t0 ^ 2 * t2⁻¹ := by
  have h0 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 0) = 2 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 2) = -1 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 3) = 0 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 0) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp [mul_comm]

theorem sym_nd2 : HLchar (symList θ t0 t1 t2 t3) (Pi.single (nd 2) 1) = t0⁻¹ * t2 ^ 2 * t3⁻¹ := by
  have h0 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 0) = -1 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 2) = 2 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 2) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp [mul_comm, mul_left_comm]

theorem sym_nd4 : HLchar (symList θ t0 t1 t2 t3) (Pi.single (nd 4) 1) =
    t3⁻¹ * (Units.map (θ : k →* k) t2) ^ 2 * (Units.map (θ : k →* k) t0)⁻¹ := by
  have h0 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 4) = 2 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 4) (1 : ℤ)) (nd 5) = -1 := by decide +kernel
  rw [HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp

theorem sym_nd5 : HLchar (symList θ t0 t1 t2 t3) (Pi.single (nd 5) 1) =
    (Units.map (θ : k →* k) t2)⁻¹ * (Units.map (θ : k →* k) t0) ^ 2 := by
  have h0 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 1) = 0 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 3) = 0 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 4) = -1 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 5) (1 : ℤ)) (nd 5) = 2 := by decide +kernel
  rw [HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp

theorem sym_nd1 : HLchar (symList θ t0 t1 t2 t3) (Pi.single (nd 1) 1) = t1 ^ 2 * t3⁻¹ := by
  have h0 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 0) = 0 := by decide +kernel
  have h1 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 1) = 2 := by decide +kernel
  have h2 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 2) = 0 := by decide +kernel
  have h3 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 3) = -1 := by decide +kernel
  have h4 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 4) = 0 := by decide +kernel
  have h5 : MinData.toWeight (Pi.single (nd 1) (1 : ℤ)) (nd 5) = 0 := by decide +kernel
  rw [HLchar_symList, h0, h1, h2, h3, h4, h5]
  simp [mul_comm]

end chars

end CFSG.LeanEval.Ore.TwistedE6Core
