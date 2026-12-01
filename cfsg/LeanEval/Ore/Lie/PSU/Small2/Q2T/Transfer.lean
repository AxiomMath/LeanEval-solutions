module

public import LeanEval.Ore.Lie.PSU.Small.Transfer
public import LeanEval.Ore.Lie.PSU.Small.SigmaNe
public import LeanEval.Ore.Lie.PSU.RankGauss.Orthonormal

/-!
# The `q = 2` transfer (piece T)

`q = 2` versions of `exists_orthonormal_aux`, `exists_orthonormal`, `exists_ne_of_frobenius`
and `stated_comm_of_SUn`, stated for `2 ≤ q`.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix CFSG.LeanEval.Ore.SU3 CFSG.Open

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} {n : ℕ}

/-- an element of the field of order 4 outside `{0, 1}` -/
theorem exists_not_zero_one (hK : Nat.card K = 4) : ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
  by_contra h
  push Not at h
  have hsub : (Set.univ : Set K) ⊆ {0, 1} := by
    intro x _
    by_cases h0 : x = 0
    · simp [h0]
    · simp [h x h0]
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_univ, hK] at this
  have h2 := Set.ncard_pair (show (0 : K) ≠ 1 from zero_ne_one)
  omega

theorem two_eq_zero_of_card (hK : Nat.card K = 4) : (2 : K) = 0 := by
  have h := card_nsmul_eq_zero' (G := K) (x := (1 : K))
  rw [hK, nsmul_one] at h
  have h2 : (2 : K) * 2 = 0 := by norm_num at h ⊢; exact h
  exact mul_self_eq_zero.1 (by simpa using h2)

theorem exists_beta_two (hK : Nat.card K = 4) (hσ : ∀ x, σ x = x ^ 2) :
    ∃ β : K, β + σ β = 1 := by
  obtain ⟨x, h0, h1⟩ := exists_not_zero_one hK
  haveI := Fintype.ofFinite K
  have h4 : x ^ 4 = x := by
    have := FiniteField.pow_card x
    rwa [Fintype.card_eq_nat_card, hK] at this
  have h2 := two_eq_zero_of_card hK
  have hm1 : x - 1 ≠ 0 := sub_ne_zero.2 h1
  have : x * (x - 1) * (x ^ 2 + x + 1) = 0 := by
    linear_combination h4
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero h0 hm1)
  · exact ⟨x, by rw [hσ]; linear_combination h - h2⟩

theorem exists_ne_of_frobenius_two (hσ : ∀ x, σ x = x ^ 2) (hK : Nat.card K = 4) :
    ∃ x, σ x ≠ x := by
  obtain ⟨x, h0, h1⟩ := exists_not_zero_one hK
  refine ⟨x, fun h => ?_⟩
  rw [hσ] at h
  have : x * (x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact h0 h
  · exact h1 (sub_eq_zero.1 h)

theorem exists_orthonormal_aux_two {q : ℕ} (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q)
    (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2) (hq : q = 2) (n : ℕ) :
    ∃ P : GL (Fin n) K,
      adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K) = 1 := by
  subst hq
  obtain ⟨β, hβ⟩ := exists_beta_two (by simpa using hK) hσ
  have h2 := two_eq_zero_of_card (K := K) (by simpa using hK)
  have hγ : (1 : K) * σ 1 = -1 := by
    simp only [map_one, mul_one]; linear_combination h2
  set P : Matrix (Fin n) (Fin n) K := Matrix.of (oe σ β 1) with hP
  have hprod : adjN σ P * Jn n * P = 1 := by
    ext j k; exact orthoMat_adj_mul σ hσσ β 1 hβ hγ j k
  have hdet : IsUnit P.det := by
    have h := congrArg Matrix.det hprod
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_one] at h
    exact IsUnit.of_mul_eq_one (b := (adjN σ P).det * (Jn n : Matrix (Fin n) (Fin n) K).det)
      (by rw [mul_comm]; exact h)
  exact ⟨Matrix.GeneralLinearGroup.mk'' P hdet, hprod⟩

theorem exists_orthonormal' {q : ℕ} (σ : K →+* K) (hσ : ∀ x, σ x = x ^ q)
    (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q) (n : ℕ) :
    ∃ P : GL (Fin n) K,
      adjN σ (P : Matrix (Fin n) (Fin n) K) * Jn n * (P : Matrix (Fin n) (Fin n) K) = 1 := by
  by_cases h : q = 2
  · exact exists_orthonormal_aux_two σ hσ hσσ hK h n
  · exact exists_orthonormal_aux σ hσ hσσ hK (by omega) n

theorem exists_ne_of_frobenius' {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hK : Nat.card K = q ^ 2)
    (hq : 2 ≤ q) : ∃ x, σ x ≠ x := by
  by_cases h : q = 2
  · subst h; exact exists_ne_of_frobenius_two hσ (by simpa using hK)
  · exact exists_ne_of_frobenius hσ hK (by omega)

theorem stated_comm_of_SUn' {q : ℕ} (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : 2 ≤ q)
    (H : ∀ g ∈ SUn σ n, IsCommIn (SUn σ n) g) (g : GL (Fin n) K) (hg : g ∈ StatedSU n q K) :
    ∃ a ∈ StatedSU n q K, ∃ b ∈ StatedSU n q K, a * b * a⁻¹ * b⁻¹ = g := by
  obtain ⟨P, hP⟩ := exists_orthonormal' σ hσ hσσ hK hq n
  have hgS := (mem_stated_iff hσ g).1 hg
  obtain ⟨a', ha', b', hb', hab⟩ := H _ (conj_to' P hP hgS)
  refine ⟨P⁻¹ * a' * P, (mem_stated_iff hσ _).2 (conj_from' P hP ha'), P⁻¹ * b' * P,
    (mem_stated_iff hσ _).2 (conj_from' P hP hb'), ?_⟩
  calc P⁻¹ * a' * P * (P⁻¹ * b' * P) * (P⁻¹ * a' * P)⁻¹ * (P⁻¹ * b' * P)⁻¹
      = P⁻¹ * (a' * b' * a'⁻¹ * b'⁻¹) * P := by group
    _ = g := by rw [hab]; group

end CFSG.LeanEval.Ore.SUn
