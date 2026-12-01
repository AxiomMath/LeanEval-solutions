module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.Frev

/-!
Basic facts on the basic polynomials of the `q = 2` families: monic, degree, constant term,
`σ`-image.
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Polynomial CFSG.LeanEval.Ore.SUn.Small2

variable {K : Type*} [Field K] (lam : K)

theorem monic_pA1 : (pA1 lam).Monic := by unfold pA1; monicity!
theorem monic_pA2 : (pA2 lam).Monic := by unfold pA2; monicity!
theorem monic_pB1 : (pB1 lam).Monic := by unfold pB1; monicity!
theorem monic_pB2 : (pB2 lam).Monic := by unfold pB2; monicity!
theorem monic_pE1 : (pE1 lam).Monic := by unfold pE1; monicity!
theorem monic_pE2 : (pE2 lam).Monic := by unfold pE2; monicity!
theorem monic_pc3 : (pc3 lam).Monic := by unfold pc3; monicity!
theorem monic_pc3r : (pc3r lam).Monic := by unfold pc3r; monicity!
theorem monic_pd4 : (pd4 lam).Monic := by unfold pd4; monicity!
theorem monic_pd4r : (pd4r lam).Monic := by unfold pd4r; monicity!

theorem natDegree_pA1 : (pA1 lam).natDegree = 2 := by unfold pA1; compute_degree!
theorem natDegree_pA2 : (pA2 lam).natDegree = 2 := by unfold pA2; compute_degree!
theorem natDegree_pB1 : (pB1 lam).natDegree = 2 := by unfold pB1; compute_degree!
theorem natDegree_pB2 : (pB2 lam).natDegree = 2 := by unfold pB2; compute_degree!
theorem natDegree_pE1 : (pE1 lam).natDegree = 2 := by unfold pE1; compute_degree!
theorem natDegree_pE2 : (pE2 lam).natDegree = 2 := by unfold pE2; compute_degree!
theorem natDegree_pc3 : (pc3 lam).natDegree = 3 := by unfold pc3; compute_degree!
theorem natDegree_pc3r : (pc3r lam).natDegree = 3 := by unfold pc3r; compute_degree!
theorem natDegree_pd4 : (pd4 lam).natDegree = 4 := by unfold pd4; compute_degree!
theorem natDegree_pd4r : (pd4r lam).natDegree = 4 := by unfold pd4r; compute_degree!

theorem coeff0_pA1 : (pA1 lam).coeff 0 = 1 := by simp [pA1, coeff_X, coeff_one, coeff_X_pow]
theorem coeff0_pA2 : (pA2 lam).coeff 0 = 1 := by simp [pA2, coeff_X, coeff_one, coeff_X_pow]
theorem coeff0_pB1 : (pB1 lam).coeff 0 = lam := by simp [pB1, coeff_X, coeff_C, coeff_X_pow]
theorem coeff0_pB2 : (pB2 lam).coeff 0 = lam + 1 := by
  simp [pB2, coeff_X, coeff_C, coeff_X_pow]
theorem coeff0_pE1 : (pE1 lam).coeff 0 = lam := by simp [pE1, coeff_X, coeff_C, coeff_X_pow]
theorem coeff0_pE2 : (pE2 lam).coeff 0 = lam + 1 := by
  simp [pE2, coeff_X, coeff_C, coeff_X_pow]
theorem coeff0_pc3 : (pc3 lam).coeff 0 = 1 := by simp [pc3, coeff_X, coeff_one, coeff_X_pow]
theorem coeff0_pc3r : (pc3r lam).coeff 0 = 1 := by simp [pc3r, coeff_X, coeff_one, coeff_X_pow]
theorem coeff0_pd4 : (pd4 lam).coeff 0 = 1 := by simp [pd4, coeff_X, coeff_one, coeff_X_pow]
theorem coeff0_pd4r : (pd4r lam).coeff 0 = 1 := by simp [pd4r, coeff_X, coeff_one, coeff_X_pow]

section sigma

variable (hl : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) = 0) (σ : K →+* K) (hσ : ∀ x, σ x = x ^ 2)

include hl h2 hσ in
theorem sigma_lam : σ lam = lam + 1 := by
  rw [hσ]; linear_combination hl - (lam + 1) * h2

include hl h2 hσ in
theorem sigma_lam1 : σ (lam + 1) = lam := by
  rw [map_add, map_one, sigma_lam lam hl h2 σ hσ]; linear_combination h2

include hl h2 hσ in
theorem map_pA1 : (pA1 lam).map σ = pA2 lam := by
  simp only [pA1, pA2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  rw [sigma_lam lam hl h2 σ hσ]

include hl h2 hσ in
theorem map_pA2 : (pA2 lam).map σ = pA1 lam := by
  simp only [pA1, pA2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  rw [sigma_lam1 lam hl h2 σ hσ]

include hl h2 hσ in
theorem map_pB1 : (pB1 lam).map σ = pB2 lam := by
  simp only [pB1, pB2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  rw [sigma_lam lam hl h2 σ hσ]

include hl h2 hσ in
theorem map_pB2 : (pB2 lam).map σ = pB1 lam := by
  simp only [pB1, pB2, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  rw [sigma_lam1 lam hl h2 σ hσ]

theorem map_pc3 : (pc3 lam).map σ = pc3 lam := by simp [pc3]
theorem map_pc3r : (pc3r lam).map σ = pc3r lam := by simp [pc3r]
theorem map_pd4 : (pd4 lam).map σ = pd4 lam := by simp [pd4]

end sigma

end CFSG.LeanEval.Ore.SUn.Small2.Q2
