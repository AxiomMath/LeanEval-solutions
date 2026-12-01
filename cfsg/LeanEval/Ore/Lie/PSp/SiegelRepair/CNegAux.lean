module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Defs
public import LeanEval.Ore.Lie.PSp.SiegelRepair.Move
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Auxiliary lemmas for `repair_C_neg` (q = 3)
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `m < n` linear functionals on `Kⁿ` have a common non-zero zero. -/
lemma exists_common_ker {m : ℕ} (hm : m < n) (f : Fin m → Fin n → K) :
    ∃ a : Fin n → K, a ≠ 0 ∧ ∀ i, f i ⬝ᵥ a = 0 := by
  let M : Matrix (Fin m) (Fin n) K := Matrix.of f
  have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have h2 : Module.finrank K (LinearMap.range (Matrix.mulVecLin M)) ≤ m := by
    simpa using Submodule.finrank_le (LinearMap.range (Matrix.mulVecLin M))
  have h3 : Module.finrank K (LinearMap.ker (Matrix.mulVecLin M)) ≠ 0 := by
    simp at h1; omega
  have hne : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊥ := fun h => h3 (by simp [h])
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨a, ha0, fun i => ?_⟩
  have : M *ᵥ a = 0 := by simpa using ha
  exact congrFun this i

lemma three_zero_two_ne (hq : Nat.card K = 3) : (3 : K) = 0 ∧ (2 : K) ≠ 0 := by
  have h3 : (3 : K) = 0 := by
    have := card_nsmul_eq_zero' (G := K) (x := 1)
    rw [hq] at this
    simpa using this
  refine ⟨h3, fun h2 => ?_⟩
  have : (1 : K) = 0 := by
    calc (1 : K) = 3 - 2 := by norm_num
      _ = 0 := by rw [h3, h2]; simp
  exact one_ne_zero this

/-- `SiegelCell` from an explicit `up(B₀)` move, with the new block given as a matrix of determinant `1`. -/
lemma cell_up_mat [Finite K] (g : GL (Fin n ⊕ Fin n) K) (hg : g ∈ StatedSp n K)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (B₀ : Matrix (Fin n) (Fin n) K) (hB₀ : B₀ᵀ = B₀) (ε : K) (hε : ε = 1 ∨ ε = -1)
    (A' : Matrix (Fin n) (Fin n) K) (hdet : A'.det = 1) (hS : SiegelServable n K A')
    (h : (1 + B₀ * C) * (A : Matrix (Fin n) (Fin n) K) = ε • A') : SiegelCell n K g :=
  siegelCell_of_up g hg k0 C B A hform B₀ hB₀ ε hε
    (Matrix.GeneralLinearGroup.mkOfDetNeZero A' (by rw [hdet]; exact one_ne_zero))
    (by simpa using hdet) (by simpa using hS) (by simpa using h)

end CFSG.LeanEval.Ore
