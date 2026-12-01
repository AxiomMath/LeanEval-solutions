module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group

/-!
# F4(3), Levi `a`: the group `L ≅ SL₃(3) × GL₂(3)` and the involutive automorphism `thetaW`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

/-- The field `𝔽₃`. -/
abbrev F3 := ZMod 3

/-- The Levi `L ≅ SL₃(3) × GL₂(3)`. -/
abbrev LGrp := Matrix.SpecialLinearGroup (Fin 3) F3 × GL (Fin 2) F3

/-- `z = h_{α3}(-1) ↦ (1, diag(1,-1))`. -/
@[expose] def zL : LGrp := (1, ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by decide, by decide⟩)

/-- Inclusion `G1 = SL₃ × SL₂ ↪ L`. -/
@[expose] def incG1 : Matrix.SpecialLinearGroup (Fin 3) F3 × Matrix.SpecialLinearGroup (Fin 2) F3 →* LGrp :=
  (MonoidHom.id _).prodMap Matrix.SpecialLinearGroup.toGL

/-- the antidiagonal sign matrix of the `A₂` graph flip -/
@[expose] def Jm : Matrix (Fin 3) (Fin 3) F3 := !![0, 0, 1; 0, -1, 0; 1, 0, 0]

theorem Jm_mul_self : Jm * Jm = 1 := by decide

theorem det_thetaMat (A : Matrix.SpecialLinearGroup (Fin 3) F3) :
    (Jm * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose * Jm).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, (A⁻¹).2, mul_one, ← Matrix.det_mul,
    Jm_mul_self, Matrix.det_one]

/-- the graph flip on `SL₃`: `A ↦ J A⁻ᵀ J` -/
@[expose] def thetaSL : Matrix.SpecialLinearGroup (Fin 3) F3 →* Matrix.SpecialLinearGroup (Fin 3) F3 :=
  MonoidHom.mk' (fun A => ⟨Jm * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) :
      Matrix (Fin 3) (Fin 3) F3).transpose * Jm, det_thetaMat A⟩) (by
    intro A B
    refine Subtype.ext ?_
    show Jm * ((((A * B)⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3)) : Matrix (Fin 3) (Fin 3) F3).transpose * Jm =
      (Jm * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose * Jm) *
        (Jm * ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose * Jm)
    rw [mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul]
    calc Jm * (((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose *
          ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose) * Jm
        = Jm * ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose *
            (Jm * Jm) * ((B⁻¹ : Matrix.SpecialLinearGroup (Fin 3) F3) : Matrix (Fin 3) (Fin 3) F3).transpose *
              Jm := by rw [Jm_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc])

/-- The action of `ω` on `L` (W2's lattice computation, `ω z ω⁻¹ = z · h_{α4}(-1)`): graph flip on `SL₃`,
`B ↦ det B · B` on `GL₂` (identity on `SL₂`, `diag(1,-1) ↦ diag(-1,1)`). -/
@[expose] def thetaW (c : LGrp) : LGrp :=
  (thetaSL c.1, c.2 * Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
      (Matrix.GeneralLinearGroup.det c.2))

theorem thetaW_one : thetaW 1 = 1 := by
  refine Prod.ext (map_one thetaSL) ?_
  simp [thetaW]

theorem thetaW_mul (c d : LGrp) : thetaW (c * d) = thetaW c * thetaW d := by
  refine Prod.ext (map_mul thetaSL _ _) ?_
  show c.2 * d.2 * _ = (c.2 * _) * (d.2 * _)
  have hc : ∀ s : GL (Fin 2) F3, ∀ x : (Matrix (Fin 2) (Fin 2) F3)ˣ,
      Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
        (Matrix.GeneralLinearGroup.det s) * x = x *
        Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
        (Matrix.GeneralLinearGroup.det s) := by
    intro s x
    refine Units.ext ?_
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe]
    exact (Algebra.commutes _ _)
  rw [Prod.snd_mul, map_mul, map_mul]
  calc c.2 * d.2 * (Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
        (Matrix.GeneralLinearGroup.det c.2) * Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
          (Matrix.GeneralLinearGroup.det d.2))
      = c.2 * (d.2 * Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
          (Matrix.GeneralLinearGroup.det c.2)) * Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
            (Matrix.GeneralLinearGroup.det d.2) := by group
    _ = c.2 * (Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
          (Matrix.GeneralLinearGroup.det c.2) * d.2) * Units.map (algebraMap F3 (Matrix (Fin 2) (Fin 2) F3)).toMonoidHom
            (Matrix.GeneralLinearGroup.det d.2) := by rw [hc c.2 d.2]
    _ = _ := by group

/-- `thetaW` as a monoid hom -/
@[expose] def thetaHom : LGrp →* LGrp := MonoidHom.mk' thetaW thetaW_mul

/-- The partner of a source: option `false` = `c⁻¹`, option `true` = `thetaW c⁻¹`. -/
@[expose] def partner (opt : Bool) (c : LGrp) : LGrp := if opt then thetaW c⁻¹ else c⁻¹

end CFSG.LeanEval.Ore.ExcResidue.F4Three
