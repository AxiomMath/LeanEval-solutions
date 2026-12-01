module

public import LeanEval.Ore.Lie.PSU.Small2.Q2.Fam1
public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.PSU.Small2.Q2.F4

/-!
# P3a: the `q = 2` polynomial families (`FamPoly`)
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Small2.Q2

open Polynomial CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SUn.Cell

theorem coeff0_pow' {K : Type*} [Field K] (p : K[X]) (n : ℕ) : (p ^ n).coeff 0 = (p.coeff 0) ^ n := by
  simp [coeff_zero_eq_eval_zero, eval_pow]

theorem coeff0_mul' {K : Type*} [Field K] (p q : K[X]) :
    (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := mul_coeff_zero p q

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- a `FamPoly` from explicit direct data (`q = 2`, `δ = 1`) -/
theorem famPoly_mk {m : ℕ} (f₁ f₂ g₁ g₂ : K[X]) (h1 : f₁.Monic) (h2 : f₂.Monic) (h3 : g₁.Monic)
    (h4 : g₂.Monic) (h5 : (f₁ * f₂).natDegree = m) (h6 : (g₁ * g₂).natDegree = m)
    (h7 : f₁.natDegree = 2) (h8 : g₁.natDegree = 2) (h9 : IsCoprime f₁ f₂) (h10 : IsCoprime g₁ g₂)
    (h11 : (f₁ * f₂).coeff 0 = 1) (h12 : (g₁ * g₂).coeff 0 = 1)
    (h13 : g₁ * g₂ = frev (f₁ * f₂)) (h14 : UReg σ (f₁ * f₂))
    (hfix : ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ 2) = t * c ^ 2) : FamPoly σ m 1 := by
  refine ⟨f₁, f₂, g₁, g₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, by rw [h11]; exact one_ne_zero,
    by rw [h12]; exact one_ne_zero, by rw [h11, h12, one_mul], Or.inl ⟨h13, h14, ?_, f₁, f₂, rfl, h9, ?_, ?_⟩⟩
  · rw [h11, map_one]
  · rw [h7]; omega
  · rw [h7]; exact hfix


section families

variable (lam : K) (hl : lam ^ 2 + lam + 1 = 0) (h2 : (2 : K) = 0) (hσ : ∀ x, σ x = x ^ 2)
  (hfix : ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ 2) = t * c ^ 2) (t : ℕ)

theorem ne0_of_eq_one {a : K} (h : a = 1) : a ≠ 0 := by rw [h]; exact one_ne_zero

include hl h2 hσ hfix in
theorem fam5 : FamPoly σ (3 * t + 2) 1 := by
  have hA1 : (pA1 lam).coeff 0 ≠ 0 := by rw [coeff0_pA1]; exact one_ne_zero
  have hc3 : ((pc3 lam) ^ t).coeff 0 ≠ 0 := by rw [coeff0_pow', coeff0_pc3]; simp
  have hc3r : ((pc3r lam) ^ t).coeff 0 ≠ 0 := by rw [coeff0_pow', coeff0_pc3r]; simp
  have hA2 : (pA2 lam).coeff 0 ≠ 0 := by rw [coeff0_pA2]; exact one_ne_zero
  have hc3' : (pc3 lam).coeff 0 ≠ 0 := by rw [coeff0_pc3]; exact one_ne_zero
  have hdeg : ((pA1 lam) * pc3 lam ^ t).natDegree = 3 * t + 2 := by
    rw [(monic_pA1 lam).natDegree_mul ((monic_pc3 lam).pow t), natDegree_pow, natDegree_pA1,
      natDegree_pc3]; ring
  have hdegr : ((pA1 lam) * pc3r lam ^ t).natDegree = 3 * t + 2 := by
    rw [(monic_pA1 lam).natDegree_mul ((monic_pc3r lam).pow t), natDegree_pow, natDegree_pA1,
      natDegree_pc3r]; ring
  refine famPoly_mk (pA1 lam) (pc3 lam ^ t) (pA1 lam) (pc3r lam ^ t) (monic_pA1 lam)
    ((monic_pc3 lam).pow t) (monic_pA1 lam) ((monic_pc3r lam).pow t) hdeg hdegr (natDegree_pA1 lam)
    (natDegree_pA1 lam) ((cop_A1_c3 lam hl h2).pow_right) ((cop_A1_c3r lam hl h2).pow_right)
    ?_ ?_ ?_ ?_ hfix
  · rw [coeff0_mul', coeff0_pow', coeff0_pA1, coeff0_pc3]; simp
  · rw [coeff0_mul', coeff0_pow', coeff0_pA1, coeff0_pc3r]; simp
  · rw [frev_mul hA1 hc3, frev_pow hc3', frev_pA1, frev_pc3]
  · unfold UReg
    rw [Polynomial.map_mul, Polynomial.map_pow, map_pA1 lam hl h2 σ hσ, map_pc3,
      frev_mul hA2 (by rw [coeff0_pow', coeff0_pc3]; simp), frev_pow hc3', frev_pA2, frev_pc3]
    exact IsCoprime.mul_left (IsCoprime.mul_right (cop_A1_A2 lam hl h2)
      (cop_A1_c3r lam hl h2).pow_right) (IsCoprime.mul_right (cop_c3_A2 lam hl h2).pow_left
      (cop_c3_c3r lam hl h2).pow)

include hl h2 hσ hfix in
theorem fam4 : FamPoly σ (3 * t + 4) 1 := by
  have hlam : lam ≠ 0 := by
    intro h; have := lam_mul lam hl h2; rw [h, zero_mul] at this; exact zero_ne_one this
  have hlam1 : lam + 1 ≠ 0 := by
    intro h; have := lam_mul lam hl h2; rw [h, mul_zero] at this; exact zero_ne_one this
  have hB1 : (pB1 lam).coeff 0 ≠ 0 := by rw [coeff0_pB1]; exact hlam
  have hB2 : (pB2 lam).coeff 0 ≠ 0 := by rw [coeff0_pB2]; exact hlam1
  have hE1 : (pE1 lam).coeff 0 ≠ 0 := by rw [coeff0_pE1]; exact hlam
  have hE2 : (pE2 lam).coeff 0 ≠ 0 := by rw [coeff0_pE2]; exact hlam1
  have hc3p : ((pc3 lam) ^ t).coeff 0 ≠ 0 := by rw [coeff0_pow', coeff0_pc3]; simp
  have hc3rp : ((pc3r lam) ^ t).coeff 0 ≠ 0 := by rw [coeff0_pow', coeff0_pc3r]; simp
  have hc3' : (pc3 lam).coeff 0 ≠ 0 := by rw [coeff0_pc3]; exact one_ne_zero
  have hm2 : (pc3 lam ^ t * pB2 lam).Monic := ((monic_pc3 lam).pow t).mul (monic_pB2 lam)
  have hm2r : (pc3r lam ^ t * pE1 lam).Monic := ((monic_pc3r lam).pow t).mul (monic_pE1 lam)
  have hdeg : (pB1 lam * (pc3 lam ^ t * pB2 lam)).natDegree = 3 * t + 4 := by
    rw [(monic_pB1 lam).natDegree_mul hm2, ((monic_pc3 lam).pow t).natDegree_mul (monic_pB2 lam),
      natDegree_pow, natDegree_pB1, natDegree_pc3, natDegree_pB2]; ring
  have hdegr : (pE2 lam * (pc3r lam ^ t * pE1 lam)).natDegree = 3 * t + 4 := by
    rw [(monic_pE2 lam).natDegree_mul hm2r, ((monic_pc3r lam).pow t).natDegree_mul (monic_pE1 lam),
      natDegree_pow, natDegree_pE2, natDegree_pc3r, natDegree_pE1]; ring
  refine famPoly_mk (pB1 lam) (pc3 lam ^ t * pB2 lam) (pE2 lam) (pc3r lam ^ t * pE1 lam)
    (monic_pB1 lam) hm2 (monic_pE2 lam) hm2r hdeg hdegr (natDegree_pB1 lam) (natDegree_pE2 lam)
    (IsCoprime.mul_right (cop_B1_c3 lam hl h2).pow_right (cop_B1_B2 lam hl h2))
    (IsCoprime.mul_right (cop_E2_c3r lam hl h2).pow_right (cop_E2_E1 lam hl h2)) ?_ ?_ ?_ ?_ hfix
  · rw [coeff0_mul', coeff0_mul', coeff0_pow', coeff0_pB1, coeff0_pB2, coeff0_pc3]
    simp only [one_pow, one_mul]; exact lam_mul lam hl h2
  · rw [coeff0_mul', coeff0_mul', coeff0_pow', coeff0_pE1, coeff0_pE2, coeff0_pc3r]
    simp only [one_pow, one_mul]; rw [mul_comm]; exact lam_mul lam hl h2
  · rw [frev_mul hB1 (by rw [coeff0_mul']; exact mul_ne_zero hc3p hB2),
      frev_mul hc3p hB2, frev_pow hc3', frev_pB1 lam hl h2, frev_pc3, frev_pB2 lam hl h2]
  · unfold UReg
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, map_pB1 lam hl h2 σ hσ,
      map_pB2 lam hl h2 σ hσ, map_pc3,
      frev_mul hB2 (by rw [coeff0_mul']; exact mul_ne_zero hc3p hB1),
      frev_mul hc3p hB1, frev_pow hc3', frev_pB2 lam hl h2, frev_pc3, frev_pB1 lam hl h2]
    exact IsCoprime.mul_left
      (IsCoprime.mul_right (cop_B1_E1 lam hl h2) (IsCoprime.mul_right (cop_B1_c3r lam hl h2).pow_right
        (cop_B1_E2 lam hl h2)))
      (IsCoprime.mul_left ((IsCoprime.mul_right (cop_c3_E1 lam hl h2).pow_left
        (IsCoprime.mul_right (cop_c3_c3r lam hl h2).pow (cop_c3_E2 lam hl h2).pow_left)))
        (IsCoprime.mul_right (cop_B2_E1 lam hl h2) (IsCoprime.mul_right
          (cop_B2_c3r lam hl h2).pow_right (cop_B2_E2 lam hl h2))))

include hl h2 hσ hfix in
theorem fam6 : FamPoly σ (3 * t + 6) 1 := by
  have hA1 : (pA1 lam).coeff 0 ≠ 0 := by rw [coeff0_pA1]; exact one_ne_zero
  have hA2 : (pA2 lam).coeff 0 ≠ 0 := by rw [coeff0_pA2]; exact one_ne_zero
  have hc3p : ((pc3 lam) ^ t).coeff 0 ≠ 0 := by rw [coeff0_pow', coeff0_pc3]; simp
  have hc3' : (pc3 lam).coeff 0 ≠ 0 := by rw [coeff0_pc3]; exact one_ne_zero
  have hd4 : (pd4 lam).coeff 0 ≠ 0 := by rw [coeff0_pd4]; exact one_ne_zero
  have hm2 : (pc3 lam ^ t * pd4 lam).Monic := ((monic_pc3 lam).pow t).mul (monic_pd4 lam)
  have hm2r : (pc3r lam ^ t * pd4r lam).Monic := ((monic_pc3r lam).pow t).mul (monic_pd4r lam)
  have hdeg : (pA1 lam * (pc3 lam ^ t * pd4 lam)).natDegree = 3 * t + 6 := by
    rw [(monic_pA1 lam).natDegree_mul hm2, ((monic_pc3 lam).pow t).natDegree_mul (monic_pd4 lam),
      natDegree_pow, natDegree_pA1, natDegree_pc3, natDegree_pd4]; ring
  have hdegr : (pA1 lam * (pc3r lam ^ t * pd4r lam)).natDegree = 3 * t + 6 := by
    rw [(monic_pA1 lam).natDegree_mul hm2r, ((monic_pc3r lam).pow t).natDegree_mul (monic_pd4r lam),
      natDegree_pow, natDegree_pA1, natDegree_pc3r, natDegree_pd4r]; ring
  refine famPoly_mk (pA1 lam) (pc3 lam ^ t * pd4 lam) (pA1 lam) (pc3r lam ^ t * pd4r lam)
    (monic_pA1 lam) hm2 (monic_pA1 lam) hm2r hdeg hdegr (natDegree_pA1 lam) (natDegree_pA1 lam)
    (IsCoprime.mul_right (cop_A1_c3 lam hl h2).pow_right (cop_A1_d4 lam hl h2))
    (IsCoprime.mul_right (cop_A1_c3r lam hl h2).pow_right (cop_A1_d4r lam hl h2)) ?_ ?_ ?_ ?_ hfix
  · rw [coeff0_mul', coeff0_mul', coeff0_pow', coeff0_pA1, coeff0_pd4, coeff0_pc3]; simp
  · rw [coeff0_mul', coeff0_mul', coeff0_pow', coeff0_pA1, coeff0_pd4r, coeff0_pc3r]; simp
  · rw [frev_mul hA1 (by rw [coeff0_mul']; exact mul_ne_zero hc3p hd4),
      frev_mul hc3p hd4, frev_pow hc3', frev_pA1, frev_pc3, frev_pd4]
  · unfold UReg
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, map_pA1 lam hl h2 σ hσ,
      map_pc3, map_pd4, frev_mul hA2 (by rw [coeff0_mul']; exact mul_ne_zero hc3p hd4),
      frev_mul hc3p hd4, frev_pow hc3', frev_pA2, frev_pc3, frev_pd4]
    exact IsCoprime.mul_left
      (IsCoprime.mul_right (cop_A1_A2 lam hl h2) (IsCoprime.mul_right
        (cop_A1_c3r lam hl h2).pow_right (cop_A1_d4r lam hl h2)))
      (IsCoprime.mul_left ((IsCoprime.mul_right (cop_c3_A2 lam hl h2).pow_left
        (IsCoprime.mul_right (cop_c3_c3r lam hl h2).pow (cop_c3_d4r lam hl h2).pow_left)))
        (IsCoprime.mul_right (cop_d4_A2 lam hl h2) (IsCoprime.mul_right
          (cop_d4_c3r lam hl h2).pow_right (cop_d4_d4r lam hl h2))))

end families

theorem exists_lam (hK : Nat.card K = 4) : ∃ lam : K, lam ^ 2 + lam + 1 = 0 ∧ (2 : K) = 0 := by
  haveI : Fintype K := Fintype.ofFinite K
  have hc : Fintype.card K = Fintype.card F4 := by
    rw [← Nat.card_eq_fintype_card, hK, F4.card_F4]
  let e : K ≃+* F4 := FiniteField.ringEquivOfCardEq hc
  refine ⟨e.symm F4.w, ?_, ?_⟩
  · have h : F4.w ^ 2 + F4.w + 1 = 0 := by decide
    have := congrArg e.symm h
    simpa [map_add, map_pow] using this
  · have h : (2 : F4) = 0 := by decide
    have := congrArg e.symm h
    rw [map_ofNat, map_zero] at this
    exact this

theorem detfix_two (hσ : ∀ x, σ x = x ^ 2) (hK : Nat.card K = 4) :
    ∀ t : Kˣ, ∃ c : Kˣ, σ (t * c ^ 2) = t * c ^ 2 := by
  haveI : Fintype K := Fintype.ofFinite K
  intro t
  refine ⟨t, ?_⟩
  have h3 : (t : K) ^ 3 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one (t : K) t.ne_zero
    rwa [← Nat.card_eq_fintype_card, hK] at this
  have : (t : K) * (t : K) ^ 2 = 1 := by rw [← pow_succ']; exact h3
  rw [this, map_one]

/-- **P3a (`q = 2`).** -/
theorem exists_famPoly_two {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 2) {m : ℕ} (hm : 4 ≤ m) {δ : K} (hδ : σ δ = δ)
    (hδ0 : δ ≠ 0) : FamPoly σ m δ := by
  subst hq
  have hK4 : Nat.card K = 4 := by rw [hK]; norm_num
  obtain ⟨lam, hl, h2⟩ := exists_lam hK4
  have hfix := detfix_two hσq hK4
  have hδ1 : δ = 1 := by
    haveI : Fintype K := Fintype.ofFinite K
    have h1 : δ ^ 2 = δ := by rw [← hσq]; exact hδ
    have : δ * (δ - 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hδ0
    · exact sub_eq_zero.1 h
  subst hδ1
  have : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases this with h | h | h
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 6 := ⟨(m - 6) / 3, by omega⟩
    exact fam6 lam hl h2 hσq hfix t
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 4 := ⟨(m - 4) / 3, by omega⟩
    exact fam4 lam hl h2 hσq hfix t
  · obtain ⟨t, rfl⟩ : ∃ t, m = 3 * t + 2 := ⟨(m - 2) / 3, by omega⟩
    exact fam5 lam hl h2 hσq hfix t

end CFSG.LeanEval.Ore.SUn.Small2.Q2
