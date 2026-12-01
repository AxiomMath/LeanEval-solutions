module

public import LeanEval.Ore.Lie.PSU.Three.Reduce
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# PSU_3: final cases

`cell_comm` (elements with `g₃₃ = 1` are commutators) and `comm_of_nonscalar` (non-scalar elements of `SU_3(q)`), using the Weyl element `wG`.
-/

public section

namespace CFSG.LeanEval.Ore.SU3

open Matrix

variable {K : Type} [Field K] [Finite K] {q : ℕ} {σ : K →+* K}

theorem wG_inv : (wG : GL (Fin 3) K)⁻¹ = wG := inv_eq_of_mul_eq_one_right wG_mul_self

theorem wG_entry20 (N : Matrix (Fin 3) (Fin 3) K) :
    (wM * N * wM : Matrix (Fin 3) (Fin 3) K) 2 0 = N 0 2 := by
  simp [wM, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul, dotProduct]

theorem cell_comm (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2)
    (hq : 3 ≤ q) {g : GL (Fin 3) K} (hg : g ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (h33 : (g : Matrix (Fin 3) (Fin 3) K) 2 2 = 1) : IsCommIn (SU σ Jm) g := by
  obtain ⟨l, hl0, hl1, hl2⟩ := exists_regular σ hσ hK hq
  obtain ⟨x, hx, y, hy, rfl⟩ := cell_decomp hσσ hg h33
  exact eg_cell hσσ ⟨hl0, hl1, hl2⟩ x hx y hy

theorem comm_of_nonscalar (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q) {g : GL (Fin 3) K}
    (hg : g ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K))
    (hns : ¬ ∃ s : K, (g : Matrix (Fin 3) (Fin 3) K) = s • (1 : Matrix (Fin 3) (Fin 3) K)) :
    IsCommIn (SU σ Jm) g := by
  have hN := norm_surj σ hσ hK hq
  have hT := trace_surj σ hσ hσσ hK hq
  have hk := exists_trace_zero_ne σ hσ hσσ hK hq
  have hP := poly_zero σ hσ hK hq
  -- find a conjugator `c` with `(c g c⁻¹) 2 2 = 1`
  have key : ∃ c ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K),
      (((c * g * c⁻¹ : GL (Fin 3) K)) : Matrix (Fin 3) (Fin 3) K) 2 2 = 1 := by
    by_cases h20 : (g : Matrix (Fin 3) (Fin 3) K) 2 0 = 0
    · obtain ⟨x, hx, hx0⟩ := exists_conj_moves hσσ hT hk hP hg h20 hns
      set g1 := x * g * x⁻¹ with hg1
      have hxS := Q_le_SU hσσ hx
      have hg1S : g1 ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) :=
        (SU σ Jm).mul_mem ((SU σ Jm).mul_mem hxS hg) ((SU σ Jm).inv_mem hxS)
      set g2 := wG * g1 * wG with hg2
      have hg2S : g2 ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) :=
        (SU σ Jm).mul_mem ((SU σ Jm).mul_mem (wG_mem hσσ) hg1S) (wG_mem hσσ)
      have h2 : (g2 : Matrix (Fin 3) (Fin 3) K) 2 0 ≠ 0 := by
        change (wM * (g1 : Matrix (Fin 3) (Fin 3) K) * wM : Matrix (Fin 3) (Fin 3) K) 2 0 ≠ 0
        rw [wG_entry20]; exact hx0
      obtain ⟨x2, hx2, hx20⟩ := reduce_outside hσσ hN h2
      refine ⟨x2⁻¹ * wG * x, ?_, ?_⟩
      · exact (SU σ Jm).mul_mem ((SU σ Jm).mul_mem ((SU σ Jm).inv_mem (Q_le_SU hσσ hx2))
          (wG_mem hσσ)) hxS
      · have : x2⁻¹ * wG * x * g * (x2⁻¹ * wG * x)⁻¹ = x2⁻¹ * g2 * x2 := by
          rw [hg2, hg1]
          have := wG_inv (K := K)
          simp only [_root_.mul_inv_rev, this, inv_inv]
          group
        rw [this]; exact hx20
    · obtain ⟨x, hx, hx0⟩ := reduce_outside hσσ hN h20
      refine ⟨x⁻¹, (SU σ Jm).inv_mem (Q_le_SU hσσ hx), ?_⟩
      simpa using hx0
  obtain ⟨c, hc, hcg⟩ := key
  have hg' : c * g * c⁻¹ ∈ SU σ (Jm : Matrix (Fin 3) (Fin 3) K) :=
    (SU σ Jm).mul_mem ((SU σ Jm).mul_mem hc hg) ((SU σ Jm).inv_mem hc)
  have := (cell_comm hσ hσσ hK hq hg' hcg).conj ((SU σ Jm).inv_mem hc)
  rwa [show c⁻¹ * (c * g * c⁻¹) * c⁻¹⁻¹ = g by group] at this

end CFSG.LeanEval.Ore.SU3
