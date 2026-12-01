module

public import CFSG.Sporadic.HS
public import LeanEval.Ore.Sporadic.Class.Dfs

/-!
# HS: kernel-friendly matrix layer over the corpus group `J hsData`

Group elements are represented by *column forms*: `C` with `rowsMatrix d C = (mat g)ᵀ`, so a
vector (a number `< 2^20`) is moved by `vecMulN d C`.
-/

public section

namespace CFSG.LeanEval.Ore.HS

open CFSG.Sporadic.SmallF2 CFSG.Sporadic.SmallF2.Native CFSG.Sporadic.HS.Native Matrix

abbrev D0 : VecData := hsData ()

abbrev G0 : Type := J D0

abbrev matG (g : G0) : Matrix (Fin D0.d) (Fin D0.d) (ZMod 2) :=
  ((g : GL (Fin D0.d) (ZMod 2)) : Matrix (Fin D0.d) (Fin D0.d) (ZMod 2))

theorem matG_one : matG 1 = 1 := rfl

theorem matG_mul (g g' : G0) : matG (g * g') = matG g * matG g' := rfl

theorem hB : BaseFacts D0 := CFSG.Sporadic.HS.hsFacts.toBaseFacts

/-- An element datum: column forms of `g` and `g⁻¹`. -/
structure Elt where
  C : Array ℕ
  Ci : Array ℕ
deriving Inhabited

@[expose] def RepE (e : Elt) (g : G0) : Prop :=
  rowsMatrix D0.d e.C = (matG g)ᵀ ∧ rowsMatrix D0.d e.Ci = (matG g⁻¹)ᵀ

theorem toVec_vecMulN {C : Array ℕ} {g : G0} (h : rowsMatrix D0.d C = (matG g)ᵀ) (v : ℕ) :
    toVecD D0.d (vecMulN D0.d C v) = g • toVecD D0.d v := by
  rw [toVecD_vecMulN, h, Matrix.vecMul_transpose, smul_vec]

theorem RepE.vec {e : Elt} {g : G0} (h : RepE e g) (v : ℕ) :
    toVecD D0.d (vecMulN D0.d e.C v) = g • toVecD D0.d v := toVec_vecMulN h.1 v

theorem RepE.vec_inv {e : Elt} {g : G0} (h : RepE e g) (v : ℕ) :
    toVecD D0.d (vecMulN D0.d e.Ci v) = g⁻¹ • toVecD D0.d v := toVec_vecMulN h.2 v

theorem RepE.one : RepE ⟨idRows D0.d, idRows D0.d⟩ 1 := by
  refine ⟨?_, ?_⟩ <;> simp [rowsMatrix_idRows, matG_one]

theorem RepE.mul {e e' : Elt} {g g' : G0} (h : RepE e g) (h' : RepE e' g') :
    RepE ⟨mulRows D0.d e'.C e.C, mulRows D0.d e.Ci e'.Ci⟩ (g * g') := by
  refine ⟨?_, ?_⟩
  · simp only [rowsMatrix_mulRows, h.1, h'.1]
    rw [matG_mul, Matrix.transpose_mul]
  · simp only [rowsMatrix_mulRows, h.2, h'.2]
    have : (g * g')⁻¹ = g'⁻¹ * g⁻¹ := mul_inv_rev g g'
    rw [this, matG_mul, Matrix.transpose_mul]

end CFSG.LeanEval.Ore.HS
