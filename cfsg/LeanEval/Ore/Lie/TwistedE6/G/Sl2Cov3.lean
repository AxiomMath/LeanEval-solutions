module

public import LeanEval.Ore.Lie.TwistedE6.G.Sl2Cov3Zmod
public import LeanEval.Ore.Lie.TwistedE6.G.SL2FiveAdapt

/-!
# `SL₂(F)`, `|F| = 3`: the twisted class-product cover, transported from `ZMod 3`
-/

public section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open scoped MatrixGroups
open Matrix

section Map

variable {F G : Type*} [Field F] [Field G]

theorem mapMatrix_dMat' (f : F →+* G) (d : F) : f.mapMatrix (dMat d) = dMat (f d) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, RingHom.mapMatrix_apply]

theorem coe_conjD' (d : Fˣ) (X : SL(2, F)) :
    ((conjD d X : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      dMat (d : F) * (X : Matrix (Fin 2) (Fin 2) F) * dMat ((d⁻¹ : Fˣ) : F) := rfl

theorem map_conjD' (f : F →+* G) (d : Fˣ) (X : SL(2, F)) :
    SpecialLinearGroup.map f (conjD d X) =
      conjD (Units.map (f : F →* G) d) (SpecialLinearGroup.map f X) := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe, coe_conjD', coe_conjD',  SpecialLinearGroup.map_apply_coe,
    map_mul, map_mul, mapMatrix_dMat', mapMatrix_dMat']
  simp

theorem map_tw (f : F →+* G) (a : Bool) (X : SL(2, F)) :
    SpecialLinearGroup.map f (tw a X) = tw a (SpecialLinearGroup.map f X) := by
  cases a
  · rfl
  · simp only [tw, if_true, map_conjD']
    congr 1
    ext; simp

theorem map_srcC1A (f : F →+* G) : SpecialLinearGroup.map f (srcC1A : SL(2, F)) = srcC1A := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [srcC1A, RingHom.mapMatrix_apply]

theorem map_srcC1B (f : F →+* G) : SpecialLinearGroup.map f (srcC1B : SL(2, F)) = srcC1B := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [srcC1B, RingHom.mapMatrix_apply]

theorem map_neg_one (f : F →+* G) : SpecialLinearGroup.map f (-1 : SL(2, F)) = -1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.map_apply_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]

theorem map_symm_map (e : F ≃+* G) (x : SL(2, F)) :
    SpecialLinearGroup.map e.symm.toRingHom (SpecialLinearGroup.map e.toRingHom x) = x := by
  apply Subtype.ext; ext i j
  simp [SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply]

end Map

variable {F : Type*} [Field F] [Finite F]

theorem ringEquiv_zmod3 (hF : Nat.card F = 3) : Nonempty (F ≃+* ZMod 3) := by
  classical
  haveI : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card] at hF
  exact ⟨FiniteField.ringEquivOfCardEq (by rw [hF, ZMod.card])⟩

theorem sl2A_card3 (hF : Nat.card F = 3) (l : SL(2, F)) (hl : l ≠ -1) :
    ∃ a b : Bool, ∃ P Q : SL(2, F), l = tw a (P * srcC1A * P⁻¹) * tw b (Q * srcC1A⁻¹ * Q⁻¹) := by
  obtain ⟨e⟩ := ringEquiv_zmod3 hF
  have hl' : SpecialLinearGroup.map e.toRingHom l ≠ -1 := by
    intro h
    apply hl
    have := congrArg (SpecialLinearGroup.map e.symm.toRingHom) h
    rwa [map_symm_map, map_neg_one] at this
  obtain ⟨a, b, P, Q, h⟩ := sl2A_zmod _ hl'
  refine ⟨a, b, SpecialLinearGroup.map e.symm.toRingHom P, SpecialLinearGroup.map e.symm.toRingHom Q, ?_⟩
  have := congrArg (SpecialLinearGroup.map e.symm.toRingHom) h
  rw [map_symm_map] at this
  rw [this]
  simp only [map_mul, map_inv, map_tw, map_srcC1A]

theorem sl2B_card3 (hF : Nat.card F = 3) :
    ∃ a b : Bool, ∃ P Q : SL(2, F), (-1 : SL(2, F)) = tw a (P * srcC1B * P⁻¹) * tw b (Q * srcC1B⁻¹ * Q⁻¹) := by
  obtain ⟨e⟩ := ringEquiv_zmod3 hF
  obtain ⟨a, b, P, Q, h⟩ := sl2B_zmod
  refine ⟨a, b, SpecialLinearGroup.map e.symm.toRingHom P, SpecialLinearGroup.map e.symm.toRingHom Q, ?_⟩
  have := congrArg (SpecialLinearGroup.map e.symm.toRingHom) h
  rw [map_neg_one] at this
  rw [this]
  simp only [map_mul, map_inv, map_tw, map_srcC1B]

end CFSG.LeanEval.Ore.TwistedE6Core
