module

public import LeanEval.Ore.Lie.PSU.RankGauss.Defs

/-!
# SU_n rank induction: the rank-one subgroup

Part of the Gauss-decomposition proof that every element of `SU_n(q)` is a commutator up to scalars (see `PSU.RankGaussCore`).  Main declarations: `ugl`, `lgl`, `wgl`, `Un`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K]

/-- upper unitriangular -/
@[expose] def ugl (u : K) : GL (Fin 2) K :=
  ⟨!![1, u; 0, 1], !![1, -u; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- lower unitriangular -/
@[expose] def lgl (v : K) : GL (Fin 2) K :=
  ⟨!![1, 0; v, 1], !![1, 0; -v, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- diagonal -/
@[expose] def dgl (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) : GL (Fin 2) K :=
  ⟨!![s, 0; 0, t], !![s⁻¹, 0; 0, t⁻¹], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs, ht],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hs, ht]⟩

/-- Weyl element -/
@[expose] def wgl : GL (Fin 2) K :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

@[simp] theorem ugl_val (u : K) : ((ugl u : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, u; 0, 1] := rfl
@[simp] theorem lgl_val (u : K) : ((lgl u : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, 0; u, 1] := rfl
@[simp] theorem dgl_val (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    ((dgl s t hs ht : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![s, 0; 0, t] := rfl
@[simp] theorem wgl_val : ((wgl : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![0, 1; 1, 0] := rfl
@[simp] theorem ugl_inv_val (u : K) : (((ugl u)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, -u; 0, 1] := rfl
@[simp] theorem lgl_inv_val (u : K) : (((lgl u)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1, 0; -u, 1] := rfl
@[simp] theorem dgl_inv_val (s t : K) (hs : s ≠ 0) (ht : t ≠ 0) :
    (((dgl s t hs ht)⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![s⁻¹, 0; 0, t⁻¹] := rfl
@[simp] theorem wgl_inv_val : (((wgl : GL (Fin 2) K))⁻¹ : GL (Fin 2) K).val = !![0, 1; 1, 0] := rfl

theorem ugl_mul (u v : K) : ugl u * ugl v = ugl (u + v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem ugl_inv (u : K) : (ugl u)⁻¹ = ugl (-u) := Units.ext rfl

theorem wgl_mul_self : (wgl : GL (Fin 2) K) * wgl = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem wgl_ugl_wgl (c : K) : (wgl : GL (Fin 2) K) * ugl c * wgl = lgl c := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem ugl_mul_lgl (b c : K) :
    ((ugl b * lgl c : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) = !![1 + b * c, b; c, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

section Unitary
variable {σ : K →+* K}

theorem ugl_mem_Un {u : K} (hu : σ u = -u) : ugl u ∈ Un σ 2 := by
  show adjN σ _ * Jn 2 * _ = Jn 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjN, Jn, Matrix.mul_apply, Fin.sum_univ_two, hu]

theorem lgl_mem_Un {u : K} (hu : σ u = -u) : lgl u ∈ Un σ 2 := by
  show adjN σ _ * Jn 2 * _ = Jn 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjN, Jn, Matrix.mul_apply, Fin.sum_univ_two, hu]

theorem wgl_mem_Un : (wgl : GL (Fin 2) K) ∈ Un σ 2 := by
  show adjN σ _ * Jn 2 * _ = Jn 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjN, Jn, Matrix.mul_apply, Fin.sum_univ_two]

theorem dgl_mem_Un (hσσ : ∀ x, σ (σ x) = x) {s : K} (hs : s ≠ 0) (hs' : σ s ≠ 0) :
    dgl s (σ s)⁻¹ hs (inv_ne_zero hs') ∈ Un σ 2 := by
  show adjN σ _ * Jn 2 * _ = Jn 2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjN, Jn, Matrix.mul_apply, Fin.sum_univ_two, hσσ, hs, hs']

end Unitary
end CFSG.LeanEval.Ore.SUn
