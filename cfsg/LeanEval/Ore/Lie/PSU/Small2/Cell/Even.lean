module

public import LeanEval.Ore.Lie.PSU.Small2.Cell.ImproveTwo
public import LeanEval.Ore.Lie.PSU.Small.EvenAssembly

/-!
# Cell adjustment, even case (piece C1): `cell_adjust_even`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem cell_adjust_even {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (hm : 2 ≤ m) (g : GL (Fin (m + m)) K) (hg : g ∈ SUn σ (m + m))
    (hnc : ∀ a : K, (g : Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ a • 1) :
    (∃ c ∈ SUn σ (m + m), ∃ x ∈ radU σ m, ∃ z ∈ radV σ m, ∃ l : GL (Fin m) K,
      (l : Matrix (Fin m) (Fin m) K).det = σ (l : Matrix (Fin m) (Fin m) K).det ∧
      (∀ a : K, (l : Matrix (Fin m) (Fin m) K) ≠ a • 1) ∧
      c * g * c⁻¹ = x * levElt σ m l * z) ∨
    (q = 2 ∧ ((g : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank = 1) := by
  obtain ⟨c0, hc0, hc0s⟩ := exists_skew_const hσ (exists_not_fixed hσq hK hq)
  obtain ⟨z0, hz0, hD⟩ := cell_even hσ c0 hc0 hc0s g hg.1
  set g1 := z0 * g * z0⁻¹ with hg1def
  have hg1 : g1 ∈ SUn σ (m + m) :=
    (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem hz0 hg) ((SUn σ (m + m)).inv_mem hz0)
  obtain ⟨x, hx, z, hz, l, hgl, -⟩ := ldu_even hσ g1 hg1 hD
  have hnc1 : ∀ a : K, ((x * levElt σ m l * z : GL (Fin (m + m)) K) :
      Matrix (Fin (m + m)) (Fin (m + m)) K) ≠ a • 1 := by
    intro a h
    apply hnc a
    rw [← hgl] at h
    have : (g : Matrix (Fin (m + m)) (Fin (m + m)) K) =
        ((z0⁻¹ : GL (Fin (m + m)) K) : Matrix _ _ K) * (g1 : Matrix _ _ K) *
          (z0 : Matrix _ _ K) := by
      rw [hg1def]; simp [Matrix.mul_assoc]
    rw [this, h]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  have hg' : x * levElt σ m l * z ∈ SUn σ (m + m) := by rw [← hgl]; exact hg1
  have hrk : (((x * levElt σ m l * z : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank =
      ((g : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank := by
    rw [← hgl, hg1def]
    have h1 : ((z0 * g * z0⁻¹ : GL (Fin (m + m)) K) : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1 =
        (z0 : Matrix _ _ K) * ((g : Matrix _ _ K) - 1) * ((z0⁻¹ : GL (Fin (m + m)) K) : Matrix _ _ K) := by
      have hzz : (z0 : Matrix (Fin (m + m)) (Fin (m + m)) K) *
          ((z0⁻¹ : GL (Fin (m + m)) K) : Matrix _ _ K) = 1 := by rw [← Units.val_mul]; simp
      rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hzz]
    rw [h1, Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit z0⁻¹)), Matrix.rank_mul_eq_right_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).1 (Units.isUnit z0))]
  have key : ReachGood σ m (x * levElt σ m l * z) ∨ (q = 2 ∧ ((g : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank = 1) := by
    by_cases hq3 : 3 ≤ q
    · refine Or.inl ?_
      obtain ⟨c, hc, x', hx', z', hz', l', hl', e⟩ := improve_ge3 hσq hσ hK hq3 hm hx hz hg' hnc1
      exact ⟨c, hc, x', hx', z', hz', l', hl', e⟩
    · have hq2 : q = 2 := by omega
      by_cases hr : ((g : Matrix (Fin (m + m)) (Fin (m + m)) K) - 1).rank = 1
      · exact Or.inr ⟨hq2, hr⟩
      · refine Or.inl ?_
        exact improve_two hσq hσ hK hq2 hm hx hz hg' hnc1 (by rw [hrk]; exact hr)
  rcases key with ⟨c, hc, x', hx', z', hz', l', hl', e⟩ | hr
  · refine Or.inl ⟨c * z0, (SUn σ (m + m)).mul_mem hc hz0, x', hx', z', hz', l', ?_, hl', ?_⟩
    · have hlev : levElt σ m l' ∈ SUn σ (m + m) := by
        have : levElt σ m l' = x'⁻¹ * (c * (x * levElt σ m l * z) * c⁻¹) * z'⁻¹ := by
          rw [e]; group
        rw [this, ← hgl]
        refine (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem ((SUn σ (m + m)).inv_mem
          (radU_le_SUn hσ hx')) ?_) ((SUn σ (m + m)).inv_mem (radV_le_SUn hσ hz'))
        exact (SUn σ (m + m)).mul_mem ((SUn σ (m + m)).mul_mem hc hg1) ((SUn σ (m + m)).inv_mem hc)
      exact (levElt_mem_SUn_iff hσ l').1 hlev
    · rw [← e, ← hgl, hg1def]; group
  · exact Or.inr hr

end CFSG.LeanEval.Ore.SUn.Cell
