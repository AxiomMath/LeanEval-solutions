module

public import LeanEval.Ore.Lie.TwistedE6.G.RoutePA2Psi
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDecomp
public import LeanEval.Ore.Lie.TwistedE6.G.Core
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePDefs

/-!
# ²E₆ route P: assembly of the Levi factorisation `v u = b₁ (n b₁⁻¹ n⁻¹)`

Inputs (separate pieces): the decomposition of `NegL`, `PosL` into the A₁(q) rank-one part and the
twisted A₂ `ψ(SL₃)`; their commutation; the two matrix factorisations; the torus element acting on
A₁ by `diag(d, 1)`.  This file proves the formal assembly from those inputs.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.TwistedE6 Matrix
open scoped MatrixGroups

/-- `diag(d, 1)` and its inverse -/
@[expose] def dMat {F : Type*} [Field F] (d : F) : Matrix (Fin 2) (Fin 2) F := !![d, 0; 0, 1]

theorem dMat_mul_inv {F : Type*} [Field F] (d : Fˣ) :
    dMat ((d⁻¹ : Fˣ) : F) * dMat (d : F) = 1 := by
  have h : ((d⁻¹ : Fˣ) : F) * (d : F) = 1 := by rw [← Units.val_mul]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, h]

theorem dMat_inv_mul {F : Type*} [Field F] (d : Fˣ) :
    dMat (d : F) * dMat ((d⁻¹ : Fˣ) : F) = 1 := by
  have h : (d : F) * ((d⁻¹ : Fˣ) : F) = 1 := by rw [← Units.val_mul]; simp
  ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, h]

/-- conjugation of `SL₂(F)` by `diag(d, 1)` -/
@[expose] def conjD {F : Type*} [Field F] (d : Fˣ) : SL(2, F) →* SL(2, F) where
  toFun M := ⟨dMat (d : F) * (M : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F), by
    rw [Matrix.det_mul, Matrix.det_mul, M.2, mul_one, ← Matrix.det_mul, dMat_inv_mul,
      Matrix.det_one]⟩
  map_one' := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_one, mul_one]
    exact dMat_inv_mul d
  map_mul' M N := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    calc dMat (d : F) * ((M : Matrix (Fin 2) (Fin 2) F) * N) * dMat ((d⁻¹ : Fˣ) : F)
        = dMat (d : F) * M * (dMat ((d⁻¹ : Fˣ) : F) * dMat (d : F)) * N *
            dMat ((d⁻¹ : Fˣ) : F) := by rw [dMat_mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (dMat (d : F) * (M : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F)) *
            (dMat (d : F) * (N : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F)) := by
        simp only [Matrix.mul_assoc]

/-- group-theoretic bookkeeping: commuting `A`-part and `P`-part -/
theorem key_assembly {G : Type*} [Group G] (x a y q : G) (hxy : Commute x y) (hxq : Commute x q)
    (hay : Commute a y) (haq : Commute a q) :
    x * y * (a * q * (x * y)⁻¹ * (a * q)⁻¹) = (x * (a * x⁻¹ * a⁻¹)) * (y * (q * y⁻¹ * q⁻¹)) := by
  have hx : Commute x⁻¹ (y * q * y⁻¹) :=
    (hxy.inv_left.mul_right hxq.inv_left).mul_right hxy.inv_left.inv_right
  have ha : Commute a⁻¹ (y * q * y⁻¹ * q⁻¹) :=
    ((hay.inv_left.mul_right haq.inv_left).mul_right hay.inv_left.inv_right).mul_right
      haq.inv_left.inv_right
  calc x * y * (a * q * (x * y)⁻¹ * (a * q)⁻¹)
      = x * (y * a) * q * y⁻¹ * x⁻¹ * q⁻¹ * a⁻¹ := by group
    _ = x * (a * y) * q * y⁻¹ * x⁻¹ * q⁻¹ * a⁻¹ := by rw [← hay.eq]
    _ = x * a * (y * q * y⁻¹) * x⁻¹ * q⁻¹ * a⁻¹ := by group
    _ = x * a * x⁻¹ * (y * q * y⁻¹) * q⁻¹ * a⁻¹ := by rw [mul_assoc (x * a), ← hx.eq, ← mul_assoc]
    _ = x * a * x⁻¹ * (y * q * y⁻¹ * q⁻¹) * a⁻¹ := by group
    _ = x * a * x⁻¹ * (a⁻¹ * (y * q * y⁻¹ * q⁻¹)) := by rw [mul_assoc (x * a * x⁻¹), ← ha.eq]
    _ = _ := by group

/-- the `F₄` node `0` (E₆ node 1, fixed, parameter field `F_q`) has `GaussCore` index `3` -/
@[expose] def j3 : Fin (Tag.rank .F4) := ⟨3, by decide⟩

variable {k : Type} [Field k] {θ : k →+* k}

/-- **Assembly of the Levi factorisation** from the pieces. -/
theorem levi_assembly (hθ : ∀ c, θ (θ c) = c)
    (hdecN : ∀ v ∈ NegL k θ, ∃ a : Apar θ j3, ∃ L ∈ LowerUT k, v = yy hθ j3 a * psiLevi θ hθ L)
    (hdecP : ∀ u ∈ PosL k θ, ∃ b : Apar θ j3, ∃ U ∈ UpperUT k, u = xx hθ j3 b * psiLevi θ hθ U)
    (hcomm : ∀ (M : SL(2, Apar θ j3)) (g : SL(3, k)), Commute (rho hθ j3 M) (psiLevi θ hθ g))
    (hS3 : ∀ L ∈ LowerUT k, ∀ U ∈ UpperUT k, ∃ B n : SL(3, k), B ^ 5 = 1 ∧
      L * U = B * (n * B⁻¹ * n⁻¹))
    (hS2 : ∀ a b : Apar θ j3, ∃ (Bs Sg : SL(2, Apar θ j3)) (d : (Apar θ j3)ˣ), Bs ^ 5 = 1 ∧
      vSL a * uSL b = Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹))
    (htor : ∀ d : (Apar θ j3)ˣ, ∃ t ∈ LeviP k θ hθ,
      (∀ M, t * rho hθ j3 M * t⁻¹ = rho hθ j3 (conjD d M)) ∧ ∀ g, Commute t (psiLevi θ hθ g))
    (hLeviR : ∀ M, rho hθ j3 M ∈ LeviP k θ hθ) (hLeviP : ∀ g, psiLevi θ hθ g ∈ LeviP k θ hθ) :
    ∀ v ∈ NegL k θ, ∀ u ∈ PosL k θ, ∃ b₁ ∈ LeviP k θ hθ, ∃ n ∈ LeviP k θ hθ,
      IsUnip 5 b₁ ∧ v * u = b₁ * (n * b₁⁻¹ * n⁻¹) := by
  intro v hv u hu
  obtain ⟨a, L, hL, rfl⟩ := hdecN v hv
  obtain ⟨b, U, hU, rfl⟩ := hdecP u hu
  obtain ⟨Bs, Sg, d, hBs5, hS2eq⟩ := hS2 a b
  obtain ⟨B, n, hB5, hLU⟩ := hS3 L hL U hU
  obtain ⟨t, htL, htconj, htcomm⟩ := htor d
  have hxB : Commute (rho hθ j3 Bs) (psiLevi θ hθ B) := hcomm _ _
  have hxn : Commute (rho hθ j3 Bs) (psiLevi θ hθ n) := hcomm _ _
  have haB : Commute (rho hθ j3 Sg * t) (psiLevi θ hθ B) := (hcomm _ _).mul_left (htcomm _)
  have han : Commute (rho hθ j3 Sg * t) (psiLevi θ hθ n) := (hcomm _ _).mul_left (htcomm _)
  refine ⟨rho hθ j3 Bs * psiLevi θ hθ B, mul_mem (hLeviR _) (hLeviP _),
    rho hθ j3 Sg * t * psiLevi θ hθ n, mul_mem (mul_mem (hLeviR _) htL) (hLeviP _), ⟨1, ?_⟩, ?_⟩
  · rw [pow_one, hxB.mul_pow, ← map_pow, ← map_pow, hBs5, hB5, map_one, map_one, one_mul]
  · rw [key_assembly _ _ _ _ hxB hxn haB han]
    have e1 : yy hθ j3 a * psiLevi θ hθ L * (xx hθ j3 b * psiLevi θ hθ U) =
        rho hθ j3 (vSL a * uSL b) * psiLevi θ hθ (L * U) := by
      rw [map_mul, map_mul]
      change rho hθ j3 (vSL a) * psiLevi θ hθ L * (rho hθ j3 (uSL b) * psiLevi θ hθ U) = _
      calc rho hθ j3 (vSL a) * psiLevi θ hθ L * (rho hθ j3 (uSL b) * psiLevi θ hθ U)
          = rho hθ j3 (vSL a) * (psiLevi θ hθ L * rho hθ j3 (uSL b)) * psiLevi θ hθ U := by
            simp only [mul_assoc]
        _ = rho hθ j3 (vSL a) * (rho hθ j3 (uSL b) * psiLevi θ hθ L) * psiLevi θ hθ U := by
            rw [(hcomm (uSL b) L).eq]
        _ = _ := by simp only [mul_assoc]
    have e2 : rho hθ j3 (Sg * conjD d Bs⁻¹ * Sg⁻¹) =
        rho hθ j3 Sg * t * (rho hθ j3 Bs)⁻¹ * (rho hθ j3 Sg * t)⁻¹ := by
      have h1 := htconj Bs⁻¹
      rw [map_inv] at h1
      rw [map_mul, map_mul, ← h1, map_inv]
      group
    have eR : rho hθ j3 (Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹)) =
        rho hθ j3 Bs * (rho hθ j3 Sg * t * (rho hθ j3 Bs)⁻¹ * (rho hθ j3 Sg * t)⁻¹) := by
      rw [map_mul, e2]
    have eP : psiLevi θ hθ (B * (n * B⁻¹ * n⁻¹)) =
        psiLevi θ hθ B * (psiLevi θ hθ n * (psiLevi θ hθ B)⁻¹ * (psiLevi θ hθ n)⁻¹) := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
    rw [e1, hS2eq, hLU, eR, eP]

end CFSG.LeanEval.Ore.TwistedE6Core
