module

public import LeanEval.Ore.Lie.GLNielsen.FamGe4c

/-!
# P3c: `exists_famPoly_ge4`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.GLNielsen

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {m : ℕ}

theorem aux_mul (a b c : K) (k : ℕ) :
    a * b * c ^ k * (a⁻¹ * b⁻¹ * (c⁻¹) ^ k) = (a * a⁻¹) * (b * b⁻¹) * (c * c⁻¹) ^ k := by
  rw [mul_pow]; ring

/-- **P3c.** Polynomial families for `m ≥ 4`, `q ≥ 4`. -/
theorem exists_famPoly_ge4 {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 4 ≤ q) (hm : 4 ≤ m) {δ : K} (hδ : σ δ = δ) (hδ0 : δ ≠ 0) :
    FamPoly σ m δ := by
  obtain ⟨α, β, hnf, hβ0, hβ, hβ1, hβm1, hN, hNδ⟩ := exists_alpha_beta hσq hK hq hδ hδ0
  obtain ⟨k, hk⟩ : ∃ k, k + 2 = m := ⟨m - 2, by omega⟩
  have hββ : β * β ≠ 1 := by
    intro h
    have h2 : (β - 1) * (β + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hβ1 (sub_eq_zero.1 h3)
    · exact hβm1 (eq_neg_of_add_eq_zero_left h3)
  have hα0 : α ≠ 0 := fun h => hnf (by rw [h, map_zero])
  have hσα0 : σ α ≠ 0 := fun h => hα0 (by rw [← hσ α, h, map_zero])
  have hnf' : σ (σ α) ≠ σ α := by rw [hσ]; exact fun h => hnf h.symm
  have hαβ : α ≠ β := fun h => hnf (by rw [h, hβ])
  have hσαβ : σ α ≠ β := fun h => hnf' (by rw [h, hβ])
  have hασ : α ≠ σ α := fun h => hnf h.symm
  have hβi : σ β⁻¹ = β⁻¹ := by rw [map_inv₀, hβ]
  have hβi0 : β⁻¹ ≠ 0 := inv_ne_zero hβ0
  have hαi0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have hσαi0 : (σ α)⁻¹ ≠ 0 := inv_ne_zero hσα0
  have hmon2 : ∀ a b : K, ((X - C a) * (X - C b)).Monic := fun a b =>
    (monic_X_sub_C a).mul (monic_X_sub_C b)
  have hf0 : ((X - C α) * (X - C (σ α)) * (X - C β) ^ k).coeff 0 = α * σ α * (-β) ^ k :=
    pat3Poly_coeff_zero α (σ α) β k
  have hfne : α * σ α * (-β) ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα0 hσα0) (pow_ne_zero _ (neg_ne_zero.2 hβ0))
  have hfσ : σ (α * σ α * (-β) ^ k) = α * σ α * (-β) ^ k := by
    rw [map_mul, map_mul, map_pow, map_neg, hβ, hσ, mul_comm α]
  have hcopf : IsCoprime ((X - C α) * (X - C (σ α))) ((X - C β) ^ k) := cop_pat3 k hαβ hσαβ
  have hUf : UReg σ ((X - C α) * (X - C (σ α)) * (X - C β) ^ k) :=
    ureg_pat3 k hα0 hσα0 hβ0 hβ (pairs_f hσ hnf hβ hβ0 hββ hN)
  by_cases hδ1 : δ = 1
  · -- direct form, `g = frev f`
    have hg0 : ((X - C α⁻¹) * (X - C (σ α)⁻¹) * (X - C β⁻¹) ^ k).coeff 0 =
        α⁻¹ * (σ α)⁻¹ * (-β⁻¹) ^ k := pat3Poly_coeff_zero α⁻¹ (σ α)⁻¹ β⁻¹ k
    refine ⟨(X - C α) * (X - C (σ α)), (X - C β) ^ k, (X - C α⁻¹) * (X - C (σ α)⁻¹),
      (X - C β⁻¹) ^ k, hmon2 _ _, (monic_X_sub_C β).pow k, hmon2 _ _, (monic_X_sub_C β⁻¹).pow k,
      (pat3Poly_natDegree α (σ α) β k).trans hk, (pat3Poly_natDegree α⁻¹ (σ α)⁻¹ β⁻¹ k).trans hk,
      natDegree_two' _ _, natDegree_two' _ _, hcopf,
      cop_pat3 k (fun h => hαβ (inv_injective h)) (fun h => hσαβ (inv_injective h)),
      ?_, ?_, ?_, Or.inl ⟨?_, hUf, ?_, ?_⟩⟩
    · rw [hf0]; exact hfne
    · rw [hg0]
      exact mul_ne_zero (mul_ne_zero hαi0 hσαi0) (pow_ne_zero _ (neg_ne_zero.2 hβi0))
    · rw [hf0, hg0, hδ1]
      have : (-β⁻¹ : K) = (-β)⁻¹ := (inv_neg).symm
      rw [this]
      have hnb : (-β : K) ≠ 0 := neg_ne_zero.2 hβ0
      calc α * σ α * (-β) ^ k * (α⁻¹ * (σ α)⁻¹ * ((-β)⁻¹) ^ k) =
          (α * α⁻¹) * (σ α * (σ α)⁻¹) * ((-β) * (-β)⁻¹) ^ k := aux_mul _ _ _ k
        _ = 1 := by rw [mul_inv_cancel₀ hα0, mul_inv_cancel₀ hσα0, mul_inv_cancel₀ hnb]; simp
    · exact (frev_pat3 hα0 hσα0 hβ0 k).symm
    · rw [hf0]; exact hfσ
    · refine ⟨X - C α, (X - C (σ α)) * (X - C β) ^ k, by ring, ?_, ?_, ?_⟩
      · exact IsCoprime.mul_right (cop_lin hασ) (IsCoprime.pow_right (cop_lin hαβ))
      · rw [natDegree_X_sub_C]
      · intro t
        refine ⟨t⁻¹, ?_⟩
        rw [natDegree_X_sub_C, pow_one, Units.mul_inv, map_one]
  · -- swap form
    have hNd : α * σ α = δ := hNδ hδ1
    have hσαβi : σ α ≠ β⁻¹ := fun h => hnf (by
      have := congrArg σ h
      rw [hσ, hβi] at this
      exact h.trans this.symm)
    have hg0 : ((X - C (σ α)) * (X - C (σ α)⁻¹) * (X - C β⁻¹) ^ k).coeff 0 =
        σ α * (σ α)⁻¹ * (-β⁻¹) ^ k := pat3Poly_coeff_zero (σ α) (σ α)⁻¹ β⁻¹ k
    refine ⟨(X - C α) * (X - C (σ α)), (X - C β) ^ k, (X - C (σ α)) * (X - C (σ α)⁻¹),
      (X - C β⁻¹) ^ k, hmon2 _ _, (monic_X_sub_C β).pow k, hmon2 _ _, (monic_X_sub_C β⁻¹).pow k,
      (pat3Poly_natDegree α (σ α) β k).trans hk,
      (pat3Poly_natDegree (σ α) (σ α)⁻¹ β⁻¹ k).trans hk,
      natDegree_two' _ _, natDegree_two' _ _, hcopf,
      cop_pat3 k hσαβi (fun h => hσαβ (inv_injective h)),
      ?_, ?_, ?_, Or.inr ⟨α, (X - C (σ α)) * (X - C β) ^ k, by ring, ?_, ?_, hUf, ?_, ?_⟩⟩
    · rw [hf0]; exact hfne
    · rw [hg0]
      exact mul_ne_zero (mul_ne_zero hσα0 hσαi0) (pow_ne_zero _ (neg_ne_zero.2 hβi0))
    · rw [hf0, hg0, ← hNd]
      have h1 : (-β⁻¹ : K) = (-β)⁻¹ := (inv_neg).symm
      have hnb : (-β : K) ≠ 0 := neg_ne_zero.2 hβ0
      rw [h1]
      calc α * σ α * (-β) ^ k * (σ α * (σ α)⁻¹ * ((-β)⁻¹) ^ k) =
          α * σ α * (σ α * (σ α)⁻¹) * ((-β) * (-β)⁻¹) ^ k := by rw [mul_pow]; ring
        _ = α * σ α := by rw [mul_inv_cancel₀ hσα0, mul_inv_cancel₀ hnb]; simp
    · simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact mul_ne_zero (sub_ne_zero.2 hασ) (pow_ne_zero _ (sub_ne_zero.2 hαβ))
    · rw [frev_mul', frev_pow', frev_X_sub_C_fg4 hσα0, frev_X_sub_C_fg4 hβ0]; ring
    · exact ureg_pat3 k hσα0 hσαi0 hβi0 hβi (pairs_g hσ hnf hβ hβ0 hββ hN)
    · rw [hf0]; exact hfσ

end CFSG.LeanEval.Ore.SUn.Cell
