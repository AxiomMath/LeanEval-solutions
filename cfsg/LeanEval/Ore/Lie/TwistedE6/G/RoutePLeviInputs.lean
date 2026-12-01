module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevi
public import LeanEval.Ore.Lie.TwistedE6.G.SL2FiveAdapt
public import LeanEval.Ore.Lie.TwistedE6.G.FixedCard
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviAdapt
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviTor3
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviDecomp
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2LeviRho
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviMat
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLeviTransv

/-!
# ²E₆(5), route P: the Levi factorisation `levi_factor_e6t`, wired from its pieces

Proved inputs: `negL_decomp`, `posL_decomp`, `exists_xx`, `exists_yy`, `commute_rho_psi`,
`rho_mem_LeviP`, `psi_mem_LeviP`.  All three former stubs are proved: `e6t_hS3` via `RoutePLeviMat`, `e6t_hS2` via `SL2FiveAdapt`, `e6t_htor` via `RoutePLeviTor*.lean`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups

variable {k : Type} [Field k] {θ : k →+* k}

/-- **stub 1 (item 5).** `SL₃(F₂₅)`: `L U = B (n B⁻¹ n⁻¹)` with `B^5 = 1`, `n ∈ SL₃`. -/
theorem e6t_hS3 [Finite k] (hk : Nat.card k = 5 ^ 2) (hFr : ∀ c, θ c = c ^ 5) :
    ∀ L ∈ LowerUT k, ∀ U ∈ UpperUT k, ∃ B n : SL(3, k), B ^ 5 = 1 ∧
      L * U = B * (n * B⁻¹ * n⁻¹) := by
  intro L hL U hU
  obtain ⟨hL0, hL1⟩ := lowerUT_isLowerUnit hL
  obtain ⟨hU0, hU1⟩ := upperUT_isUpperUnit hU
  exact TwistedE6G.LeviMat.sl3_LU_factor hk (fun A hd hr => TwistedE6G.LeviMat.good_transv hd hr)
    L U hL0 hL1 hU0 hU1

/-- **stub 2 (item 6, proved).** `SL₂(F_q)`, `q = 5`: `v(a) u(b) = Bs (Sg · conj_d Bs⁻¹ · Sg⁻¹)`. -/
theorem e6t_hS2 [Finite k] (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) :
    ∀ a b : Apar θ j3, ∃ (Bs Sg : SL(2, Apar θ j3)) (d : (Apar θ j3)ˣ), Bs ^ 5 = 1 ∧
      vSL a * uSL b = Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹) := by
  intro a b
  have hc : Nat.card (Apar θ j3) = 5 :=
    card_eqLocusField_eq (θ := θ) (q := 5) (by norm_num) hk hFr
  exact sl2_five_hS2 hc a b

/-- **stub 3 (item 7).** Torus element acting on A₁ by `diag(d, 1)` and centralising `ψ(SL₃)`. -/
theorem e6t_htor [Finite k] (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) :
    ∀ d : (Apar θ j3)ˣ, ∃ t ∈ LeviP k θ hθ,
      (∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD d M)) ∧ ∀ g, Commute t (psiLevi θ hθ g) := by
  exact e6t_htor_proof hθ hk hFr

/-- **Levi factorisation** (statement of `levi_factor_e6t`). -/
theorem levi_factor_e6t' [Finite k] (hθ : ∀ c, θ (θ c) = c) (hk : Nat.card k = 5 ^ 2)
    (hFr : ∀ c, θ c = c ^ 5) :
    ∀ v ∈ NegL k θ, ∀ u ∈ PosL k θ, ∃ b₁ ∈ LeviP k θ hθ, ∃ n ∈ LeviP k θ hθ,
      IsUnip 5 b₁ ∧ v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  refine levi_assembly hθ ?_ ?_ (commute_rho_psi hθ) (e6t_hS3 hk hFr)
    (e6t_hS2 hθ hk hFr) (e6t_htor hθ hk hFr) (rho_mem_LeviP hθ) (psi_mem_LeviP hθ)
  · intro v hv
    obtain ⟨x, hx, L, hL, rfl⟩ := negL_decomp hθ hv
    obtain ⟨a, rfl⟩ := exists_yy hθ x hx
    exact ⟨a, L, hL, rfl⟩
  · intro u hu
    obtain ⟨x, hx, U, hU, rfl⟩ := posL_decomp hθ hu
    obtain ⟨a, rfl⟩ := exists_xx hθ x hx
    exact ⟨a, U, hU, rfl⟩

end CFSG.LeanEval.Ore.TwistedE6Core
