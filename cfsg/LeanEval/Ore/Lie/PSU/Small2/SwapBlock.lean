module

public import LeanEval.Ore.Lie.PSU.Small.Swap3
public import LeanEval.Ore.Lie.GLNielsen.DetFix

/-!
# Block matrices with a split coordinate (swap data for P2)

`blk C0 c` is `c ⊕ C0` on `Fin (1 + n)`, with the coordinate `0` split off.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix Polynomial CFSG.LeanEval.Ore.GLCore CFSG.LeanEval.Ore.GLNielsen

variable {K : Type} [Field K] {n : ℕ}

@[expose] def blk (C0 : Matrix (Fin n) (Fin n) K) (c : K) : Matrix (Fin (1 + n)) (Fin (1 + n)) K :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) K)) 0 0 C0)

@[expose] def e0 (n : ℕ) : Fin (1 + n) := finSumFinEquiv (Sum.inl 0)

theorem blk_apply (C0 : Matrix (Fin n) (Fin n) K) (c : K) (s t : Fin 1 ⊕ Fin n) :
    blk C0 c (finSumFinEquiv s) (finSumFinEquiv t) =
      fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) K)) 0 0 C0 s t := by
  simp [blk]

theorem blk_mul_P0 (C0 : Matrix (Fin n) (Fin n) K) (c : K) :
    blk C0 c * P0 K (e0 n) = c • P0 K (e0 n) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  rw [mul_P0_apply, Matrix.smul_apply, P0_apply]
  have h1 : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim a 0
  rcases s with a | a <;> rcases t with b | b <;>
    (try obtain rfl := h1 a) <;> (try obtain rfl := h1 b) <;>
    simp only [e0, blk_apply, Equiv.apply_eq_iff_eq] <;> simp

theorem P0_mul_blk (C0 : Matrix (Fin n) (Fin n) K) (c : K) :
    P0 K (e0 n) * blk C0 c = c • P0 K (e0 n) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  rw [P0_mul_apply, Matrix.smul_apply, P0_apply]
  have h1 : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim a 0
  rcases s with a | a <;> rcases t with b | b <;>
    (try obtain rfl := h1 a) <;> (try obtain rfl := h1 b) <;>
    simp only [e0, blk_apply, Equiv.apply_eq_iff_eq] <;> simp

theorem blk_add_P0 (C0 : Matrix (Fin n) (Fin n) K) (c c' : K) :
    blk C0 c' = blk C0 c + (c' - c) • P0 K (e0 n) := by
  ext i j
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨t, rfl⟩ := finSumFinEquiv.surjective j
  rw [Matrix.add_apply, Matrix.smul_apply, P0_apply]
  have h1 : ∀ a : Fin 1, a = 0 := fun a => Subsingleton.elim a 0
  rcases s with a | a <;> rcases t with b | b <;>
    (try obtain rfl := h1 a) <;> (try obtain rfl := h1 b) <;>
    simp only [e0, blk_apply, Equiv.apply_eq_iff_eq] <;> simp

theorem isCyc_blk {C0 : Matrix (Fin n) (Fin n) K} {g0 : K[X]} (hC : IsCyc C0 g0) (c : K)
    (hcop : IsCoprime (X - C c) g0) : IsCyc (blk C0 c) ((X - C c) * g0) := by
  have h1 : IsCyc (c • (1 : Matrix (Fin 1) (Fin 1) K)) (X - C c) := by
    have hc : (c • (1 : Matrix (Fin 1) (Fin 1) K)).charpoly = X - C c := by
      simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_unique]
    refine ⟨hc, ?_⟩
    have : (c • (1 : Matrix (Fin 1) (Fin 1) K)) = algebraMap K (Matrix (Fin 1) (Fin 1) K) c := by
      rw [Algebra.algebraMap_eq_smul_one]
    rw [this]; exact minpoly.eq_X_sub_C_of_algebraMap_inj c (algebraMap K (Matrix (Fin 1) (Fin 1) K)).injective
  exact isCyc_reindex (isCyc_upper_coprime hcop _ h1 _ hC 0) finSumFinEquiv

end CFSG.LeanEval.Ore.SUn.Cell
