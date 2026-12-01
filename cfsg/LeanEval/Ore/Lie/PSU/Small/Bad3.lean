module

public import LeanEval.Ore.Lie.PSU.Small.Bad2

/-!
# Bad Levi elements: the field element `λ ∈ F_q` with `λ² ≠ 1`, and `l = 1`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Matrix CFSG.LeanEval.Ore.SU3

variable {K : Type} [Field K] {σ : K →+* K} {m : ℕ}

theorem exists_Fq_good [Finite K] {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2)
    (hq : 4 ≤ q) : ∃ lam : K, lam ≠ 0 ∧ σ lam = lam ∧ lam * σ lam ≠ 1 ∧ lam ≠ 1 := by
  classical
  haveI := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard : Fintype.card Kˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  have hord : orderOf g = q ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hq2 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hfac : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have : (r + 1) ^ 2 = (r + 1 + 1) * r + 1 := by ring
    omega
  have hs : σ ((g ^ (q + 1) : Kˣ) : K) = ((g ^ (q + 1) : Kˣ) : K) := by
    rw [hσ, ← Units.val_pow_eq_pow_val, ← pow_mul]
    congr 1
    have h1 : g ^ (q ^ 2 - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
    have : (q + 1) * q = (q + 1) + (q ^ 2 - 1) := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hfac ⊢
      nlinarith [hfac]
    rw [this, pow_add, h1, mul_one]
  have hsq : ((g ^ (q + 1) : Kˣ) : K) * ((g ^ (q + 1) : Kˣ) : K) ≠ 1 := by
    intro h
    have h' : g ^ (q + 1) * g ^ (q + 1) = 1 := Units.ext (by simpa using h)
    rw [← pow_add, ← orderOf_dvd_iff_pow_eq_one, hord, hfac] at h'
    have : q - 1 ∣ 2 := by
      have h2 : (q + 1) * (q - 1) ∣ (q + 1) * 2 := by
        convert h' using 1; ring_nf
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) h2
    have := Nat.le_of_dvd (by omega) this
    omega
  refine ⟨((g ^ (q + 1) : Kˣ) : K), (g ^ (q + 1)).ne_zero, hs, by rw [hs]; exact hsq, ?_⟩
  intro h1
  apply hsq
  rw [h1]; simp

theorem leviFactor_one (hσ : ∀ x, σ (σ x) = x) (l : GL (Fin m) K)
    (hl : (l : Matrix (Fin m) (Fin m) K) = 1) (lam : K) (hlam0 : lam ≠ 0) (hlamσ : σ lam = lam)
    (hlam2 : lam * σ lam ≠ 1) :
    LeviFactor (SUn σ (m + m)) (radU σ m) (radV σ m) (levElt σ m l) := by
  have hl1 : l = 1 := Units.ext (by rw [hl]; rfl)
  have a1 : (lam • (1 : Matrix (Fin m) (Fin m) K)) * (lam⁻¹ • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam0]; simp
  have a2 : (lam⁻¹ • (1 : Matrix (Fin m) (Fin m) K)) * (lam • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hlam0]; simp
  let a : GL (Fin m) K := glOf _ _ a1 a2
  have ha_c : (a : Matrix (Fin m) (Fin m) K) = lam • 1 := rfl
  refine leviFactor_of_nilp hσ a l 1 lam lam ?_ ?_ hlam2 hlam2 ?_ (by simp) (by rw [hl1]; group)
  · rw [ha_c]; simp
  · have : ((a⁻¹ * l)⁻¹ : GL (Fin m) K) = a := by rw [hl1]; group
    rw [this, ha_c]; simp
  · rw [ha_c, Matrix.det_smul]; simp [hlamσ]

end CFSG.LeanEval.Ore.SUn.Cell
