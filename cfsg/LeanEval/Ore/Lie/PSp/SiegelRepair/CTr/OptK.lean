module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CTr.Serv
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move


/-!
# `CTrans`, option K: `B₀ = w ζᵀ + ζ wᵀ` with `C w = 0`
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- general one-move: `B₀ C = w zᵀ` with `z ⬝ w = 0`, `u ∦ w`, `v ∦ z` -/
theorem ctrans_gen [Finite K] (hn3 : Nat.card K = 3 → n = 3) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hD : SiegelData0 g C B A) (u v : Fin n → K)
    (hr : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (B0 : Matrix (Fin n) (Fin n) K) (hB0 : B0ᵀ = B0) (w z : Fin n → K)
    (hBC : B0 * C = vecMulVec w z) (hzw : z ⬝ᵥ w = 0) (huw : Mn u w) (hvz : Mn v z) :
    SiegelCell n K g := by
  obtain ⟨hCs, hBs, hdet, k0, hk⟩ := hD
  have hA : (A : Matrix (Fin n) (Fin n) K) = 1 + vecMulVec u v := by rw [hr]; abel
  have hvu : v ⬝ᵥ u = 0 := by
    have := det_one_add_vecMulVec' u v
    rw [← hA, hdet] at this
    linear_combination -this
  set z' : Fin n → K := z + (z ⬝ᵥ u) • v with hz'def
  have hP : (1 + B0 * C) * (A : Matrix (Fin n) (Fin n) K) =
      1 + vecMulVec u v + vecMulVec w z' := by
    rw [hBC, hA, hz'def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      vecMulVec_mul_vecMulVec']
    have e : vecMulVec w (z + (z ⬝ᵥ u) • v) = vecMulVec w z + (z ⬝ᵥ u) • vecMulVec w v := by
      ext i j; simp [vecMulVec_apply, mul_add]; ring
    rw [e]
  have hvz' : Mn v z' := by
    obtain ⟨i, j, hij⟩ := hvz
    refine ⟨i, j, ?_⟩
    simp only [hz'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    intro h; apply hij; linear_combination h
  have hdetP : ((1 + B0 * C) * (A : Matrix (Fin n) (Fin n) K)).det = 1 := by
    rw [Matrix.det_mul, hdet, mul_one, hBC, det_one_add_vecMulVec', hzw]; simp
  let A' : GL (Fin n) K := Matrix.GeneralLinearGroup.mkOfDetNeZero
    ((1 + B0 * C) * (A : Matrix (Fin n) (Fin n) K)) (by rw [hdetP]; exact one_ne_zero)
  have hA' : (A' : Matrix (Fin n) (Fin n) K) = (1 + B0 * C) * (A : Matrix (Fin n) (Fin n) K) := rfl
  exact siegelCell_of_up g hg k0 C B A hk B0 hB0 1 (Or.inl rfl) A' (by rw [hA']; exact hdetP)
    (by rw [hA', hP]; exact serv_two hn3 hvu huw hvz' rfl (by rw [← hP]; exact hdetP))
    (by rw [hA', one_smul])

lemma vecMul_symm {C : Matrix (Fin n) (Fin n) K} (hCs : Cᵀ = C) (x : Fin n → K) :
    x ᵥ* C = C *ᵥ x := by
  rw [← hCs, Matrix.vecMul_transpose, hCs]

/-- option K: `B₀ = w ζᵀ + ζ wᵀ` with `C w = 0` -/
theorem ctrans_optK [Finite K] (hn3 : Nat.card K = 3 → n = 3) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hD : SiegelData0 g C B A) (u v : Fin n → K)
    (hr : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (w ζ : Fin n → K) (hCw : C *ᵥ w = 0) (huw : Mn u w) (hvz : Mn v (C *ᵥ ζ)) :
    SiegelCell n K g := by
  have hCs : Cᵀ = C := hD.1
  refine ctrans_gen hn3 g hg C B A hD u v hr (vecMulVec w ζ + vecMulVec ζ w) ?_ w (C *ᵥ ζ) ?_ ?_ huw hvz
  · rw [Matrix.transpose_add, Matrix.transpose_vecMulVec, Matrix.transpose_vecMulVec, add_comm]
  · rw [Matrix.add_mul, vecMulVec_mul, vecMulVec_mul, vecMul_symm hCs ζ, vecMul_symm hCs w, hCw]
    simp
  · rw [dotProduct_comm, Matrix.dotProduct_mulVec, vecMul_symm hCs w, hCw]; simp

/-- option X: `B₀ = y yᵀ`, `y` isotropic for `C` -/
theorem ctrans_optX [Finite K] (hn3 : Nat.card K = 3 → n = 3) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hD : SiegelData0 g C B A) (u v : Fin n → K)
    (hr : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1)
    (y : Fin n → K) (hiso : y ⬝ᵥ (C *ᵥ y) = 0) (huy : Mn u y) (hvz : Mn v (C *ᵥ y)) :
    SiegelCell n K g := by
  have hCs : Cᵀ = C := hD.1
  refine ctrans_gen hn3 g hg C B A hD u v hr (vecMulVec y y) ?_ y (C *ᵥ y) ?_ ?_ huy hvz
  · rw [Matrix.transpose_vecMulVec]
  · rw [vecMulVec_mul, vecMul_symm hCs y]
  · rw [dotProduct_comm]; exact hiso

end CFSG.LeanEval.Ore
