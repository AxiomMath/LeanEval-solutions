module

public import LeanEval.Ore.Lie.TwistedE6.G.SL2Five
public import LeanEval.Ore.Lie.TwistedE6.G.RoutePLevi

/-!
# ²E₆(5), route P, piece (ii): the `SL₂(F)` input `hS2` of `levi_assembly`, for `|F| = 5`

`sl2_five_hS2`: for a field `F` with 5 elements and `a b : F`, `vSL a * uSL b = Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹)`
with `Bs ^ 5 = 1`.  Transported from `SL2Five.sl2_five_factor` along `ZMod 5 ≃+* F`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Chevalley Matrix
open scoped MatrixGroups

instance fact_prime_five : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- `diag(d,1)` as an element of `GL₂` -/
@[expose] def dGL {F : Type*} [Field F] (d : Fˣ) : GL (Fin 2) F :=
  ⟨dMat (d : F), dMat ((d⁻¹ : Fˣ) : F), dMat_inv_mul d, dMat_mul_inv d⟩

theorem toGL_conjD {F : Type*} [Field F] (d : Fˣ) (X : SL(2, F)) :
    ((conjD d X : SL(2, F)) : GL (Fin 2) F) = dGL d * (X : GL (Fin 2) F) * (dGL d)⁻¹ := by
  apply Units.ext
  simp only [Units.val_mul]
  rfl

theorem five_core (A : SL(2, ZMod 5))
    (hA : A ∉ Subgroup.center (SL(2, ZMod 5))) :
    ∃ (Bs Sg : SL(2, ZMod 5)) (d : (ZMod 5)ˣ), Bs ^ 5 = 1 ∧
      A = Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹) := by
  obtain ⟨B, -, hB5, N, hN⟩ := SL2Five.sl2_five_factor A hA
  obtain ⟨d, m, hdm⟩ := SL2Five.gl_eq_mul_diag N
  have hNe : N = (m : GL (Fin 2) (ZMod 5)) * dGL d := Units.ext hdm
  refine ⟨B, m, d, hB5, ?_⟩
  apply Subtype.ext
  have h : (A : GL (Fin 2) (ZMod 5)) = ((B * (m * conjD d B⁻¹ * m⁻¹) : SL(2, ZMod 5)) :
      GL (Fin 2) (ZMod 5)) := by
    rw [hN, hNe]
    simp only [map_mul, map_inv, toGL_conjD]
    group
  exact congrArg (fun g : GL (Fin 2) (ZMod 5) => (g : Matrix (Fin 2) (Fin 2) (ZMod 5))) h

section Transport

variable {F : Type} [Field F]

theorem coe_conjD (d : Fˣ) (X : SL(2, F)) :
    ((conjD d X : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      dMat (d : F) * (X : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F) := rfl

theorem mapMatrix_dMat (f : F →+* ZMod 5) (d : F) :
    f.mapMatrix (dMat d) = dMat (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, RingHom.mapMatrix_apply]

theorem map_conjD (f : F →+* ZMod 5) (d : Fˣ) (X : SL(2, F)) :
    SpecialLinearGroup.map f (conjD d X) =
      conjD (Units.map (f : F →* ZMod 5) d) (SpecialLinearGroup.map f X) := by
  apply Subtype.ext
  rw [coe_conjD, SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.map_apply_coe, coe_conjD,
    map_mul, map_mul, mapMatrix_dMat, mapMatrix_dMat]
  simp

theorem map_uSL (f : F →+* ZMod 5) (b : F) :
    SpecialLinearGroup.map f (uSL b) = uSL (f b) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_uSL, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]

theorem map_vSL (f : F →+* ZMod 5) (b : F) :
    SpecialLinearGroup.map f (vSL b) = vSL (f b) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_vSL, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]

theorem map_injective (f : F →+* ZMod 5) (hf : Function.Injective f) :
    Function.Injective (SpecialLinearGroup.map f : SL(2, F) →* SL(2, ZMod 5)) := by
  intro x y h
  apply Subtype.ext; ext i j
  have := congrFun (congrFun (congrArg Subtype.val h) i) j
  simp only [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply] at this
  exact hf this

end Transport

/-- **The input `hS2` of `levi_assembly`** for a field with five elements. -/
theorem sl2_five_hS2 {F : Type} [Field F] (hF : Nat.card F = 5) (a b : F) :
    ∃ (Bs Sg : SL(2, F)) (d : Fˣ), Bs ^ 5 = 1 ∧
      vSL a * uSL b = Bs * (Sg * conjD d Bs⁻¹ * Sg⁻¹) := by
  haveI : Finite F := Nat.finite_of_card_ne_zero (by omega)
  haveI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 5 := by rw [← Nat.card_eq_fintype_card]; exact hF
  let e : ZMod 5 ≃+* F := ZMod.ringEquivOfPrime F Nat.prime_five hc
  let f : F →+* ZMod 5 := e.symm.toRingHom
  let g : ZMod 5 →+* F := e.toRingHom
  have hfi : Function.Injective f := e.symm.injective
  have hfg : ∀ x, f (g x) = x := fun x => e.symm_apply_apply x
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    refine ⟨1, 1, 1, one_pow _, ?_⟩
    rw [vSL_zero, uSL_zero]
    apply Subtype.ext
    simp [conjD, dMat]
  · set A : SL(2, ZMod 5) := SpecialLinearGroup.map f (vSL a * uSL b) with hA
    have hnc : A ∉ Subgroup.center (SL(2, ZMod 5)) := by
      intro hc'
      rw [Matrix.SpecialLinearGroup.mem_center_iff] at hc'
      obtain ⟨r, -, hr⟩ := hc'
      have h01 := congrFun (congrFun hr 0) 1
      have h10 := congrFun (congrFun hr 1) 0
      simp [hA, map_vSL, map_uSL, coe_vSL, coe_uSL, SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
      apply hab
      constructor
      · apply hfi; rw [map_zero]; exact h10.symm
      · apply hfi; rw [map_zero]; exact h01.symm
    obtain ⟨Bs0, Sg0, d0, h5, hEq⟩ := five_core A hnc
    let Φ' : SL(2, ZMod 5) →* SL(2, F) := SpecialLinearGroup.map g
    have hΦ : ∀ x : SL(2, ZMod 5), SpecialLinearGroup.map f (Φ' x) = x := by
      intro x; apply Subtype.ext; ext i j
      simp [Φ', SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, hfg]
    refine ⟨Φ' Bs0, Φ' Sg0, Units.map (g : ZMod 5 →* F) d0, ?_, ?_⟩
    · apply map_injective f hfi
      rw [map_pow, hΦ, map_one, h5]
    · apply map_injective f hfi
      have hd : Units.map (f : F →* ZMod 5) (Units.map (g : ZMod 5 →* F) d0) = d0 :=
        Units.ext (hfg _)
      calc SpecialLinearGroup.map f (vSL a * uSL b) = A := rfl
        _ = Bs0 * (Sg0 * conjD d0 Bs0⁻¹ * Sg0⁻¹) := hEq
        _ = _ := by simp only [map_mul, map_inv, map_conjD, hΦ, hd]

end CFSG.LeanEval.Ore.TwistedE6Core
