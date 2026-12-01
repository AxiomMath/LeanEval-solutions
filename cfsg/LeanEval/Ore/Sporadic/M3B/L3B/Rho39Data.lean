module

public import LeanEval.Ore.Sporadic.M3B.Rho
public import LeanEval.Ore.Sporadic.M3B.L3B.Rho39Lin

/-!
# An explicit element `y0` of order 13 in `ρ(H0)` and its centraliser

`y0 = gen1 gen3 gen2 gen2 gen3 gen1` has order 13, a cyclic vector `e₁`, and is killed by
`Φ₁₃`; hence (`eq_one_of_cyclic`) no element of order 3 of `GL₁₂(𝔽₃)` commutes with it.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace CFSG.LeanEval.Ore.M3B

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance.ThreeBNF CFSG.AGLEmbedding.Norton.MON5_7
  CFSG.Monster.B.Pinned Polynomial Matrix

/-- explicit order-13 element `gen1 gen3 gen2 gen2 gen3 gen1` of the image (rows) -/
def y0Rows : List (List ℕ) :=
  [[1, 1, 1, 2, 0, 0, 2, 1, 2, 2, 0, 0],
    [0, 2, 0, 1, 1, 0, 0, 2, 0, 2, 1, 0],
    [2, 2, 1, 2, 0, 1, 0, 1, 2, 1, 2, 2],
    [0, 1, 1, 2, 0, 1, 0, 1, 2, 0, 2, 2],
    [2, 1, 0, 0, 1, 2, 0, 2, 2, 1, 0, 0],
    [2, 0, 1, 0, 0, 2, 2, 0, 1, 1, 0, 1],
    [1, 1, 0, 0, 1, 1, 1, 2, 0, 2, 1, 1],
    [0, 2, 2, 0, 0, 1, 2, 1, 0, 0, 0, 1],
    [0, 1, 0, 1, 0, 2, 1, 2, 0, 1, 0, 0],
    [2, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0],
    [0, 0, 2, 1, 2, 2, 2, 0, 0, 2, 1, 1],
    [2, 2, 2, 1, 2, 0, 0, 1, 2, 1, 2, 1]]

/-- inverse of the Krylov matrix of `y0` at `e₁` (rows) -/
def y0KiRows : List (List ℕ) :=
  [[0, 1, 2, 2, 1, 2, 2, 2, 1, 0, 0, 1],
    [1, 0, 0, 0, 2, 2, 2, 1, 1, 2, 1, 1],
    [0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 1, 0],
    [0, 0, 2, 2, 1, 1, 2, 2, 1, 0, 0, 2],
    [0, 0, 1, 2, 1, 1, 2, 0, 2, 0, 2, 0],
    [2, 0, 0, 2, 2, 1, 2, 1, 0, 1, 0, 1],
    [2, 0, 2, 1, 0, 2, 1, 2, 1, 0, 1, 1],
    [0, 0, 1, 2, 0, 1, 2, 0, 0, 2, 1, 0],
    [2, 0, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2],
    [0, 0, 2, 0, 2, 1, 0, 1, 1, 0, 2, 0],
    [2, 0, 0, 1, 1, 0, 0, 2, 0, 0, 0, 2],
    [1, 0, 0, 1, 0, 2, 1, 1, 1, 2, 2, 0]]

/-- The explicit order-13 matrix `y0` as a plain matrix. -/
def y0Mat : Matrix (Fin 12) (Fin 12) (ZMod 3) := tbMat y0Rows
/-- Explicit left inverse of the Krylov matrix of `y0Mat` at `e1`. -/
def y0Ki : Matrix (Fin 12) (Fin 12) (ZMod 3) := tbMat y0KiRows
/-- The Krylov start vector (second standard basis vector). -/
def e1 : Fin 12 → ZMod 3 := fun i => if i = 1 then 1 else 0

/-- the explicit element of order 13 -/
noncomputable def y0 : GL (Fin 12) (ZMod 3) := gen1 * gen3 * gen2 * gen2 * gen3 * gen1

/-- The group element `y0` has underlying matrix `y0Mat`. -/
theorem y0_val : (y0 : Matrix (Fin 12) (Fin 12) (ZMod 3)) = y0Mat := by
  have hXi : ((tbXU⁻¹ : GL (Fin 12) (ZMod 3)) : Matrix (Fin 12) (Fin 12) (ZMod 3)) =
      rowsMat 3 12 tbXiRows := rfl
  have hX : (tbXU : Matrix (Fin 12) (Fin 12) (ZMod 3)) = tbXMat := rfl
  have hY : (tbYU : Matrix (Fin 12) (Fin 12) (ZMod 3)) = tbYMat := rfl
  simp only [y0, gen1, gen2, gen3, Units.val_mul, Units.val_pow_eq_pow_val, hXi, hX, hY]
  unfold y0Mat y0Rows
  decide +kernel

theorem y0Mat_pow : y0Mat ^ 13 = 1 := by unfold y0Mat y0Rows; decide +kernel

theorem y0Mat_ne : y0Mat ≠ 1 := by unfold y0Mat y0Rows; decide +kernel

/-- `y0Ki` is a left inverse of the Krylov matrix: `e1` is a cyclic vector for `y0Mat`. -/
theorem y0_ki : y0Ki * krylov y0Mat e1 = 1 := by
  unfold y0Ki y0KiRows krylov y0Mat y0Rows e1; decide +kernel

/-- `Φ₁₃` -/
noncomputable def phi13 : (ZMod 3)[X] :=
  X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem phi13_monic : phi13.Monic := by unfold phi13; monicity!

theorem phi13_natDegree : phi13.natDegree = 12 := by unfold phi13; compute_degree!

theorem phi13_mul : phi13 * (X - 1) = X ^ 13 - C 1 := by unfold phi13; simp only [map_one]; ring

theorem phi13_squarefree : Squarefree phi13 := by
  have hs : Separable (X ^ 13 - C (1 : ZMod 3)) :=
    separable_X_pow_sub_C (n := 13) 1 (by decide) one_ne_zero
  exact hs.squarefree.squarefree_of_dvd ⟨X - 1, phi13_mul.symm⟩

theorem y0_phi : aeval y0Mat phi13 = 0 := by
  simp only [phi13, map_add, map_pow, aeval_X, map_one]
  unfold y0Mat y0Rows; decide +kernel

/-- Any `B` of order dividing `3` commuting with `y0` is trivial. -/
theorem y0_cent (B : GL (Fin 12) (ZMod 3)) (h : B * y0 = y0 * B) (h3 : B ^ 3 = 1) : B = 1 := by
  have h' : (B : Matrix (Fin 12) (Fin 12) (ZMod 3)) * y0Mat = y0Mat * B := by
    have := congrArg Units.val h
    rw [Units.val_mul, Units.val_mul, y0_val] at this
    exact this
  have := eq_one_of_cyclic y0_ki phi13_monic phi13_natDegree y0_phi phi13_squarefree h'
    (by rw [← Units.val_pow_eq_pow_val, h3]; rfl)
  exact Units.ext this

/-- `y0` has order `13`. -/
theorem orderOf_y0 : orderOf y0 = 13 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  refine orderOf_eq_prime ?_ ?_
  · apply Units.ext; rw [Units.val_pow_eq_pow_val, y0_val]; exact y0Mat_pow
  · intro h; apply y0Mat_ne; rw [← y0_val, h]; rfl

end CFSG.LeanEval.Ore.M3B
