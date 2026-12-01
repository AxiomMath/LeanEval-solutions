module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SL
public import Mathlib

/-!
# Change of basis in `SL` (node `w-idx2`, step B)
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Module Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]

/-- If `M` is the matrix of `u` in the basis `b` of `ι → K`, then `u` is a `GL`-conjugate of `M`. -/
theorem exists_slConj_of_basis (u M : SpecialLinearGroup ι K) (b : Basis ι K (ι → K))
    (h : LinearMap.toMatrix b b (Matrix.toLin' (u : Matrix ι ι K)) = (M : Matrix ι ι K)) :
    ∃ Q : (Matrix ι ι K)ˣ, u = slConj Q M := by
  let std := Pi.basisFun K ι
  let P : Matrix ι ι K := std.toMatrix b
  let P' : Matrix ι ι K := b.toMatrix std
  have h1 : P * P' = 1 := Basis.toMatrix_mul_toMatrix_flip std b
  have h2 : P' * P = 1 := Basis.toMatrix_mul_toMatrix_flip b std
  refine ⟨⟨P, P', h1, h2⟩, ?_⟩
  apply Subtype.ext
  have h3 := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix std b std b
    (Matrix.toLin' (u : Matrix ι ι K))
  rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin', h] at h3
  rw [slConj_coe]
  exact h3.symm

end NikolovSegal.Quasisimple.Width
