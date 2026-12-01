module

public import LeanEval.Ore.Lie.TwistedE6.G.FourCert5
public import LeanEval.Ore.Lie.TwistedE6.G.FourSrc
public import LeanEval.Ore.Lie.TwistedE6.G.FourFpfDefs2

/-!
# ²E₆(4), node 0: the matrix of the concrete source `fSrc` over `GF16`, and `su6_cert` for it
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.LieType.Steinberg.Minuscule CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.ExcResidue
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.SUn Matrix
open scoped MatrixGroups

/-- `diag(B, J (B^*)⁻¹ J)` over `GF16` (Frobenius `x ↦ x⁴`) -/
@[expose] def Gsrc : Matrix (Fin 6) (Fin 6) GF16 :=
  blocks6 B16 0 0 (J3 * (B16i.map (fun x => x ^ 4))ᵀ * J3)

@[expose] def Gsrci : Matrix (Fin 6) (Fin 6) GF16 :=
  blocks6 B16i 0 0 (J3 * (B16.map (fun x => x ^ 4))ᵀ * J3)

set_option maxRecDepth 100000 in
theorem Gsrc_eq : matL 6 6 G0rows = Gsrc := by
  unfold Gsrc matL G0rows; decide +kernel

set_option maxRecDepth 100000 in
theorem Gsrci_eq : matL 6 6 G0irows = Gsrci := by
  unfold Gsrci matL G0irows; decide +kernel

section Src

variable {k : Type} [Field k] [Finite k] {θ : k →+* k}

theorem blocks6_map {K L : Type} [Field K] [Field L] (e : K → L) (A B C D : Matrix (Fin 3) (Fin 3) K) :
    (blocks6 A B C D).map e = blocks6 (A.map e) (B.map e) (C.map e) (D.map e) := by
  unfold blocks6
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map]

theorem J3_map {K L : Type} [Field K] [Field L] (e : K ≃+* L) :
    (J3 : Matrix (Fin 3) (Fin 3) K).map e = J3 := by
  ext i j
  simp only [J3, Jn, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

variable (hk : Nat.card k = 16)

include hk in
theorem fSrc_val (hFr : ∀ c, θ c = c ^ 4) :
    ((fSrc hk hFr : SU6 θ) : SL(6, k)).val = Gsrc.map (e16 hk) := by
  have h := congrArg (fun y : SUn θ 6 => ((y.1 : GL (Fin 6) k) : Matrix (Fin 6) (Fin 6) k))
    (su6Equiv_fSrc hk hFr)
  simp only [su6EquivSUn_val'] at h
  rw [h]
  show blocks6 (B16K (e16 hk)) 0 0 (J3 * adjN θ (B16iK (e16 hk)) * J3) = _
  unfold Gsrc
  rw [blocks6_map]
  congr 1
  · rw [Matrix.map_zero _ (map_zero _)]
  · rw [Matrix.map_zero _ (map_zero _)]
  · rw [Matrix.map_mul, Matrix.map_mul, J3_map]
    congr 2
    unfold adjN
    rw [Matrix.transpose_map]
    congr 1
    ext i j
    simp only [B16iK, Matrix.map_apply]
    rw [hFr]
    simp [map_pow]

end Src

end CFSG.LeanEval.Ore.TwistedE6Core
