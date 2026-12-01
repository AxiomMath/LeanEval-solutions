module

public import LeanEval.Ore.Lie.PSU.RankGauss.Eigen
public import LeanEval.Ore.Lie.PSU.Three.Field

/-!
# SU_n rank induction: existence of vectors

Existence of non-fixed vectors, separating vectors and hyperbolic pairs (`exists_not_fixed`, `exists_sep`, `exists_hyp_pair`) for a non-scalar unitary matrix.
-/

public section

namespace CFSG.LeanEval.Ore.SUn

open Matrix

variable {K : Type} [Field K] [Finite K] {q : ℕ} (σ : K →+* K)
  (hσ : ∀ x, σ x = x ^ q) (hσσ : ∀ x, σ (σ x) = x) (hK : Nat.card K = q ^ 2) (hq : 3 ≤ q)

include hσ hK hq in
theorem exists_not_fixed : ∃ c, σ c ≠ c := by
  by_contra hcon
  push Not at hcon
  have h1 := CFSG.LeanEval.Ore.SU3.fix_ncard_le σ hσ hq
  have h2 : {x : K | σ x = x} = Set.univ := Set.eq_univ_of_forall hcon
  rw [h2, Set.ncard_univ, hK] at h1
  nlinarith

include hK hq in
theorem exists_ne_zero_one : ∃ a : K, a ≠ 0 ∧ a ≠ 1 := by
  by_contra hcon
  push Not at hcon
  classical
  haveI := Fintype.ofFinite K
  have h1 : Fintype.card K ≤ 2 := by
    have : (Finset.univ : Finset K) ⊆ {0, 1} := by
      intro a _
      by_cases h : a = 0
      · simp [h]
      · simp [hcon a h]
    calc Fintype.card K = (Finset.univ : Finset K).card := Finset.card_univ.symm
      _ ≤ ({0, 1} : Finset K).card := Finset.card_le_card this
      _ ≤ 2 := Finset.card_le_two
  rw [Nat.card_eq_fintype_card] at hK
  nlinarith

section partner
variable {n : ℕ}

include hσσ in
theorem exists_partner {t : Fin n → K} (ht : t ≠ 0) : ∃ s1 : Fin n → K, hf σ s1 t = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, t r ≠ 0 := by
    by_contra hcon; push Not at hcon; exact ht (funext hcon)
  refine ⟨σ ((t r)⁻¹) • (Pi.single (Fin.rev r) 1 : Fin n → K), ?_⟩
  rw [hf_smul_left, hf_single_left, Fin.rev_rev, hσσ, map_one]
  field_simp

include hσσ in
theorem exists_sep {t w : Fin n → K} (ht : t ≠ 0) (hw : ∀ l : K, w ≠ l • t) :
    ∃ s0 : Fin n → K, hf σ s0 t = 1 ∧ hf σ s0 w = 1 := by
  obtain ⟨s1, hs1⟩ := exists_partner σ hσσ ht
  have hd : ∃ d : Fin n → K, hf σ d t = 0 ∧ hf σ d w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hw (hf σ s1 w)
    have hz : ∀ z : Fin n → K, (∀ y, hf σ y z = 0) → z = 0 := by
      intro z hz
      apply hf_nondeg σ
      intro y
      rw [hf_comm σ hσσ y z, hz y, map_zero]
    have := hz (w - hf σ s1 w • t) (fun y => by
      have hy := hcon (y - σ (hf σ y t) • s1) (by
        rw [sub_eq_add_neg, ← neg_smul, hf_add_left, hf_smul_left, hs1, map_neg, hσσ]; ring)
      rw [sub_eq_add_neg, ← neg_smul, hf_add_left, hf_smul_left] at hy
      rw [map_neg, hσσ] at hy
      rw [sub_eq_add_neg, ← neg_smul, hf_add_right, hf_smul_right]
      linear_combination hy)
    exact sub_eq_zero.1 this
  obtain ⟨d, hd1, hd2⟩ := hd
  refine ⟨s1 + σ ((1 - hf σ s1 w) / hf σ d w) • d, ?_, ?_⟩
  · rw [hf_add_left, hf_smul_left, hd1, hs1]; simp
  · rw [hf_add_left, hf_smul_left, hσσ]
    field_simp
    ring

end partner

include hσ hσσ hK hq in
theorem exists_hyp_pair {n : ℕ} (hn : 3 ≤ n) {g : GL (Fin n) K} (hg : g ∈ Un σ n)
    (hns : ¬ IsScalar g) :
    ∃ s t : Fin n → K, hf σ s s = 0 ∧ hf σ t t = 0 ∧ hf σ s t = 1 ∧
      hf σ s ((g : Matrix (Fin n) (Fin n) K) *ᵥ t) = 1 := by
  classical
  have hne := exists_not_fixed σ hσ hK hq
  obtain ⟨k, hk0, hk⟩ := CFSG.LeanEval.Ore.SU3.exists_trace_zero_ne σ hσ hσσ hK hq
  have htr := CFSG.LeanEval.Ore.SU3.trace_surj σ hσ hσσ hK hq
  obtain ⟨a2, ha0, ha1⟩ := exists_ne_zero_one hK hq
  have hnorm := CFSG.LeanEval.Ore.SU3.norm_surj σ hσ hK hq
  set M : Matrix (Fin n) (Fin n) K := (g : Matrix (Fin n) (Fin n) K) with hM
  obtain ⟨t, htiso, htne⟩ : ∃ t : Fin n → K, hf σ t t = 0 ∧ ¬ ∃ l : K, M *ᵥ t = l • t := by
    by_contra hcon
    push Not at hcon
    exact hns (isScalar_of_isotropic_eigen σ hσσ hn hk0 hk htr ha0 ha1 hcon)
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact htne ⟨0, by simp⟩
  set w := M *ᵥ t with hw
  have hwne : ∀ l : K, w ≠ l • t := fun l h => htne ⟨l, h⟩
  have hwiso : hf σ w w = 0 := by rw [hw, hf_Un σ hg, htiso]
  by_cases hγ : hf σ t w = 0
  · -- orthogonal isotropic pair
    obtain ⟨s0, hs0t, hs0w⟩ := exists_sep σ hσσ ht0 hwne
    have hfix : σ (hf σ s0 s0) = hf σ s0 s0 := by rw [← hf_comm σ hσσ s0 s0]
    obtain ⟨α, hα⟩ := htr (-hf σ s0 s0) (by rw [map_neg, hfix])
    have hts0 : hf σ t s0 = 1 := by rw [hf_comm σ hσσ s0 t, hs0t, map_one]
    refine ⟨s0 + α • t, t, ?_, htiso, ?_, ?_⟩
    · rw [hf_add_left, hf_add_right, hf_add_right, hf_smul_left, hf_smul_right, hf_smul_right,
        hf_smul_left, hs0t, hts0, htiso]
      linear_combination hα
    · rw [hf_add_left, hf_smul_left, htiso, hs0t]; ring
    · rw [hf_add_left, hf_smul_left, ← hw, hγ, hs0w]; ring
  · -- hyperbolic plane
    set γ := hf σ t w with hγdef
    have hwp : w = γ • (γ⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hγ, one_smul]
    set p' : Fin n → K := γ⁻¹ • w with hp'
    have hp'p' : hf σ p' p' = 0 := by
      rw [hp', hf_smul_left, hf_smul_right, hwiso]; simp
    have htp' : hf σ t p' = 1 := by
      rw [hp', hf_smul_right]; exact inv_mul_cancel₀ hγ
    have hp't : hf σ p' t = 1 := hf_ts_eq σ hσσ htp'
    obtain ⟨u, hu1, hu2⟩ := exists_perp_orthonormal σ hσσ htiso hp'p' htp' hne
    have hn2 : 0 < n - 2 := by omega
    set u0 := u ⟨0, hn2⟩ with hu0def
    have hu0 : hf σ u0 u0 = 1 := by rw [hu0def, hu2]; simp
    have hu0t : hf σ u0 t = 0 := by rw [hf_comm σ hσσ t, (hu1 _).1, map_zero]
    have hu0p : hf σ u0 p' = 0 := by rw [hf_comm σ hσσ p', (hu1 _).2, map_zero]
    have htu0 : hf σ t u0 = 0 := (hu1 _).1
    have hp'u0 : hf σ p' u0 = 0 := (hu1 _).2
    set A := σ γ⁻¹ with hA
    have hAfix : σ (-(A + σ A)) = -(A + σ A) := by
      rw [map_neg, map_add, hσσ, add_comm]
    obtain ⟨μ, hμ⟩ := hnorm _ hAfix
    refine ⟨A • t + (1 : K) • p' + μ • u0, t, ?_, htiso, ?_, ?_⟩
    · simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, htiso, hp'p', htp', hp't,
        htu0, hp'u0, hu0t, hu0p, hu0, map_one]
      linear_combination hμ
    · simp only [hf_add_left, hf_smul_left, htiso, hp't, hu0t, map_one]; ring
    · show hf σ (A • t + (1 : K) • p' + μ • u0) w = 1
      rw [hwp]
      simp only [hf_add_left, hf_add_right, hf_smul_left, hf_smul_right, htiso, hp'p', htp', hp't,
        htu0, hp'u0, hu0t, hu0p, hu0, map_one, hA, hσσ]
      field_simp
      ring

end CFSG.LeanEval.Ore.SUn
