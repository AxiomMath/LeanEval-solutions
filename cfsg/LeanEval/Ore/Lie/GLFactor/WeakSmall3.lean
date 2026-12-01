module

public import LeanEval.Ore.Lie.GLFactor.WeakSmall
public import LeanEval.Ore.Lie.GLFactor.WeakPlusOne
public import LeanEval.Ore.Lie.GLFactor.Q3Class
public import LeanEval.Ore.Lie.GLFactor.NegTransv
public import LeanEval.Ore.Lie.GLCore.Exceptions
public import LeanEval.Ore.Lie.GLCore.ExcConj

/-!
# `q = 3` exceptional classes and the wrapper `weak_factor_core_two_three`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Polynomial

variable {n : ℕ} {K : Type} [Field K] [Finite K]

theorem sq_zero_of_rank_one_det (A : Matrix (Fin n) (Fin n) K) (hr : (A - 1).rank = 1)
    (hd : A.det = 1) : (A - 1) * (A - 1) = 0 := by
  obtain ⟨a, c, -, -, hM⟩ := GLCore.exists_vecMulVec_of_rank_eq_one (A - 1) hr
  have hA : A = 1 + vecMulVec a c := by rw [← hM]; abel
  have hdet : (1 + vecMulVec a c : Matrix (Fin n) (Fin n) K).det = 1 + c ⬝ᵥ a := by
    rw [Matrix.vecMulVec_eq (Fin 1)]
    exact Matrix.det_one_add_replicateCol_mul_replicateRow a c
  have hca : c ⬝ᵥ a = 0 := by
    rw [hA, hdet] at hd
    linear_combination hd
  rw [hM, Matrix.vecMulVec_mul_vecMulVec, hca]
  simp

/-! ### Exceptional classes (open) -/

theorem not_irreducible_phi_pow_mul (b : ℕ) (hb : 1 ≤ b) (r : K[X]) (hr : 1 ≤ r.natDegree) (hr0 : r ≠ 0) :
    ¬ Irreducible ((X ^ 2 + X - 1 : K[X]) ^ b * r) := by
  intro hirr
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : (X ^ 2 + X - 1 : K[X]) ^ (b' + 1) * r = (X ^ 2 + X - 1) * ((X ^ 2 + X - 1) ^ b' * r) := by ring
  rw [e] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · have := natDegree_eq_zero_of_isUnit h
    have h2 : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
    omega
  · have := natDegree_eq_zero_of_isUnit h
    have hm : ((X ^ 2 + X - 1 : K[X]) ^ b').natDegree = 2 * b' := by
      rw [natDegree_pow]
      have h2 : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
      rw [h2]; ring
    have hne : ((X ^ 2 + X - 1 : K[X]) ^ b') ≠ 0 := pow_ne_zero _ (by
      intro h0; have h2 : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
      rw [h0] at h2; simp at h2)
    rw [natDegree_mul hne hr0, hm] at this
    omega

theorem nonsym_phi_pow_mul (hK : Nat.card K = 3) (b m : ℕ) (hb : 1 ≤ b) (r : K[X])
    (hcr : IsCoprime r ((1) + (1) * X + (-1) * X ^ 2 : K[X])) :
    ¬ (((X ^ 2 + X - 1 : K[X]) ^ b * r).comp (-X) = (-1) ^ m * ((X ^ 2 + X - 1 : K[X]) ^ b * r)) := by
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  intro heq
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  set R : K[X] := (1) + (1) * X + (-1) * X ^ 2 with hR
  have hphic : (X ^ 2 + X - 1 : K[X]).comp (-X) = -R := by
    simp [hR]; ring
  rw [mul_comp, pow_comp, hphic, neg_pow R] at heq
  have hcc : ((-1 : K[X]) ^ m) * ((-1) ^ m) = 1 := by rw [← mul_pow]; simp
  have hdvd : R ∣ (X ^ 2 + X - 1 : K[X]) ^ (b' + 1) * r := by
    refine ⟨(-1 : K[X]) ^ m * (-1) ^ (b' + 1) * R ^ b' * r.comp (-X), ?_⟩
    linear_combination (-((-1 : K[X]) ^ m)) * heq - ((X ^ 2 + X - 1 : K[X]) ^ (b' + 1) * r) * hcc
  have hcop : IsCoprime R ((X ^ 2 + X - 1 : K[X]) ^ (b' + 1) * r) :=
    ((WF.cop3_phi_rev_phi h3').symm.pow_right).mul_right hcr.symm
  have hu := hcop.isUnit_of_dvd hdvd
  have := natDegree_eq_zero_of_isUnit hu
  have h2 : R.natDegree = 2 := by simp only [hR]; compute_degree!
  omega

/-- Data for the `q = 3` towers of dimension `n ≥ 5`: a non-irreducible `f` with `WeakReg`, square-determinant
and adjustment data (same polynomials as `weak_factor_three_good`). -/
theorem fam3 (hK : Nat.card K = 3) (hn : 5 ≤ n) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = n ∧ f.coeff 0 ≠ 0 ∧ ¬ Irreducible f ∧
      (∀ s : GL (Fin n) K, (s : Matrix (Fin n) (Fin n) K).charpoly = f →
        WeakReg (s : Matrix (Fin n) (Fin n) K)) ∧
      IsSquare (((-1 : K)) ^ n * f.coeff 0) ∧
      (∃ c : K, f.eval c ≠ 0 ∧ ¬ IsSquare (f.eval c)) ∧ ¬ f.comp (-X) = (-1) ^ n * f := by
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  have hphi1 : (X ^ 2 + X - 1 : K[X]).eval 1 = 1 := by simp
  have hphi0 : (X ^ 2 + X - 1 : K[X]).eval 0 = -1 := by simp
  have hphidg : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
  have hphim : (X ^ 2 + X - 1 : K[X]).Monic := by monicity!
  have common : ∀ (b : ℕ) (r : K[X]), 1 ≤ b → r.Monic → 3 ≤ r.natDegree → 
      (X ^ 2 + X - 1 : K[X]) ^ b * r ≠ 0 ∧ ((X ^ 2 + X - 1 : K[X]) ^ b * r).Monic ∧
      ¬ Irreducible ((X ^ 2 + X - 1 : K[X]) ^ b * r) := by
    intro b r hb hr hr3
    exact ⟨(hphim.pow b).mul hr |>.ne_zero, (hphim.pow b).mul hr,
      not_irreducible_phi_pow_mul b hb r (by omega) hr.ne_zero⟩
  have degf : ∀ (b : ℕ) (r : K[X]), r.Monic → ((X ^ 2 + X - 1 : K[X]) ^ b * r).natDegree =
      2 * b + r.natDegree := by
    intro b r hr
    rw [natDegree_mul (hphim.pow b).ne_zero hr.ne_zero, natDegree_pow, hphidg]; ring
  have mk : ∀ (b : ℕ) (r : K[X]) (m c : ℕ), 1 ≤ b → r.Monic → r.natDegree = c → 3 ≤ c →
      r.coeff 0 ≠ 0 → m = 2 * b + c →
      (∀ s : GL (Fin m) K, (s : Matrix (Fin m) (Fin m) K).charpoly = (X ^ 2 + X - 1 : K[X]) ^ b * r →
        WeakReg (s : Matrix (Fin m) (Fin m) K)) →
      ((-1 : K)) ^ m * ((-1) ^ b * r.eval 0) = 1 →
      ((X ^ 2 + X - 1 : K[X]).eval 1) ^ b * r.eval 1 = -1 ∨ ((X ^ 2 + X - 1 : K[X]).eval 0) ^ b * r.eval 0 = -1 →
      IsCoprime r ((1) + (1) * X + (-1) * X ^ 2 : K[X]) →
      ∃ f : K[X], f.Monic ∧ f.natDegree = m ∧ f.coeff 0 ≠ 0 ∧ ¬ Irreducible f ∧
      (∀ s : GL (Fin m) K, (s : Matrix (Fin m) (Fin m) K).charpoly = f →
        WeakReg (s : Matrix (Fin m) (Fin m) K)) ∧
      IsSquare (((-1 : K)) ^ m * f.coeff 0) ∧
      (∃ c : K, f.eval c ≠ 0 ∧ ¬ IsSquare (f.eval c)) ∧ ¬ f.comp (-X) = (-1) ^ m * f := by
    intro b r m c hb hr hrc hc3 hr0 hm hW hsq hadj hcr
    obtain ⟨_, hmon, hirr⟩ := common b r hb hr (by omega)
    refine ⟨_, hmon, by rw [degf b r hr, hrc, hm], ?_, hirr, hW, sqdet_three m b r hsq, ?_, nonsym_phi_pow_mul hK b m hb r hcr⟩
    · rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, hphi0]
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      rwa [← coeff_zero_eq_eval_zero]
    · rcases hadj with h | h
      · exact adj_three hK r b 1 h
      · exact adj_three hK r b 0 h
  rcases Nat.even_or_odd n with hev | hodd
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 4 := ⟨(n - 4) / 2, by obtain ⟨k, hk⟩ := hev; omega⟩
    have hb1 : 1 ≤ b := by omega
    have hn4 : ((-1 : K)) ^ (2 * b + 4) = 1 := Even.neg_one_pow ⟨b + 2, by ring⟩
    rcases Nat.even_or_odd b with hb | hb
    · refine mk b (X ^ 4 + X ^ 3 - X + 1 : K[X]) _ 4 hb1 (by monicity!) (by compute_degree!) (by norm_num)
        (by rw [coeff_zero_eq_eval_zero]; simp) rfl ?_ ?_ (Or.inl ?_) (WF.cop3_q4p_rev_phi h3')
      · intro s hs
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_q4p h3' b
      · rw [hn4, hb.neg_one_pow]; simp
      · rw [hphi1, one_pow, one_mul]; simp; linear_combination h3
    · refine mk b (X ^ 4 - X - 1 : K[X]) _ 4 hb1 (by monicity!) (by compute_degree!) (by norm_num)
        (by rw [coeff_zero_eq_eval_zero]; simp) rfl ?_ ?_ (Or.inl ?_) (WF.cop3_psim_rev_phi h3')
      · intro s hs
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_psim h3' b
      · rw [hn4, hb.neg_one_pow]; simp
      · rw [hphi1, one_pow, one_mul]; simp
  · obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 3 := ⟨(n - 3) / 2, by obtain ⟨k, hk⟩ := hodd; omega⟩
    have hb1 : 1 ≤ b := by omega
    have hodd' : ((-1 : K)) ^ (2 * b + 3) = -1 := Odd.neg_one_pow ⟨b + 1, by ring⟩
    rcases Nat.even_or_odd b with hb | hb
    · refine mk b (X ^ 3 - X - 1 : K[X]) _ 3 hb1 (by monicity!) (by compute_degree!) le_rfl
        (by rw [coeff_zero_eq_eval_zero]; simp) rfl ?_ ?_ (Or.inr ?_) (WF.cop3_chi_rev_phi h3')
      · intro s hs
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_chi h3' b
      · rw [hodd', hb.neg_one_pow]; simp
      · rw [hphi0, hb.neg_one_pow, one_mul]; simp
    · refine mk b (X ^ 3 - X + 1 : K[X]) _ 3 hb1 (by monicity!) (by compute_degree!) le_rfl
        (by rw [coeff_zero_eq_eval_zero]; simp) rfl ?_ ?_ (Or.inr ?_) (WF.cop3_chim_rev_phi h3')
      · intro s hs
        refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
        rw [hs]; exact WF.cop_rev_3_phi_chim h3' b
      · rw [hodd', hb.neg_one_pow]; simp
      · rw [hphi0, hb.neg_one_pow]; simp

theorem two_ne_zero_three (hK : Nat.card K = 3) : (2 : K) ≠ 0 := by
  have h3 := GLCore.three_eq_zero_of_card_three hK
  intro h; apply one_ne_zero (α := K); linear_combination h3 - h

/-- transvections in `SL_n(𝔽₃)`, `n ≥ 5`. -/
theorem three_transv_ge5 (hK : Nat.card K = 3) (hn : 5 ≤ n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hr : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨f, hm, hdeg, h0, hirr, hW, hsq, hadj, -⟩ := fam3 hK hn
  have h2 := two_ne_zero_three hK
  have hc : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    refine ⟨-1, neg_ne_zero.2 one_ne_zero, fun h => h2 ?_⟩
    linear_combination -h
  have hcf := GLCore.cycFact_transvection_gen hm hdeg h0 hirr (Or.inl hc)
    (P : Matrix (Fin n) (Fin n) K) hr (sq_zero_of_rank_one_det _ hr hdet)
  exact weak_factor_of_cycfact_gen P f hcf (fun s hs => hW s hs.1) hsq (Or.inr ⟨h2, hadj⟩)

/-- the rank of a nonzero matrix is positive -/
theorem rank_pos_of_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (h : A ≠ 0) : 1 ≤ A.rank := by
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply h
  have h1 : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h0
  have h2 : A.mulVecLin = 0 := LinearMap.range_eq_bot.1 h1
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using this

/-- a finite field of order `≤ 6` other than `4`, `5` has `2` or `3` elements -/
theorem card_two_or_three (h6 : Nat.card K < 7) (h4 : Nat.card K ≠ 4) (h5 : Nat.card K ≠ 5) :
    Nat.card K = 2 ∨ Nat.card K = 3 := by
  haveI := Fintype.ofFinite K
  have h1 : 1 < Nat.card K := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hne6 : Nat.card K ≠ 6 := by
    intro h
    have := FiniteField.isPrimePow_card (K := K)
    rw [← Nat.card_eq_fintype_card, h] at this
    exact absurd this (by decide)
  omega


/-- `q = 3`, `n ∈ {3,4}`, transvections.  Needs `f = (X+1)·g` (eigenvalue `-1` once), which is `WeakReg`
but not coprime to its reverse (`n = 3`: `(X+1)(X²+X-1)`; `n = 4`: `(X+1)(X³-X+1)`). -/
theorem three_transv_small (hK : Nat.card K = 3) (hn3 : 3 ≤ n) (hn : n ≤ 4) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hr : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  have h2 := two_ne_zero_three hK
  have hsq0 := sq_zero_of_rank_one_det _ hr hdet
  have hX1 : (X + 1 : K[X]).Monic := by monicity!
  have hX1d : (X + 1 : K[X]).natDegree = 1 := by compute_degree!
  have hX10 : (X + 1 : K[X]).coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; simp
  have key : ∀ g : K[X], g.Monic → g.natDegree + 1 = n → g.coeff 0 ≠ 0 → 1 ≤ g.natDegree →
      IsCoprime (X + 1 : K[X]) g → IsCoprime g g.reverse →
      IsSquare (((-1 : K)) ^ n * ((X + 1) * g).coeff 0) →
      (∃ c : K, ((X + 1) * g).eval c ≠ 0 ∧ ¬ IsSquare (((X + 1) * g).eval c)) →
      ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
        WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
        IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧
        IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧ P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
    intro g hg hgd hg0 hg1 hcop hrev hsqd hadj
    have hcf := GLCore.cycFact_transvection hX1 hg (by omega) hg1 hcop (by omega) hX10 hg0
      (P : Matrix (Fin n) (Fin n) K) hr hsq0
    refine weak_factor_of_cycfact_gen P _ hcf ?_ hsqd (Or.inr ⟨h2, hadj⟩)
    intro s hs
    exact weak_of_cyc_plus_one h2 _ (Matrix.isUnits_det_units s) hs hrev
  have hphirev : IsCoprime (X ^ 2 + X - 1 : K[X]) (X ^ 2 + X - 1 : K[X]).reverse := by
    rw [WF.rev_3_phi]; exact WF.cop3_phi_rev_phi h3'
  have hchirev : IsCoprime (X ^ 3 - X + 1 : K[X]) (X ^ 3 - X + 1 : K[X]).reverse := by
    rw [WF.rev_3_chim]; exact WF.cop3_chim_rev_chim h3'
  have hd2 : (X ^ 2 + X - 1 : K[X]).natDegree = 2 := by compute_degree!
  have hd3 : (X ^ 3 - X + 1 : K[X]).natDegree = 3 := by compute_degree!
  interval_cases n
  · refine key (X ^ 2 + X - 1 : K[X]) (by monicity!) (by omega)
      (by rw [coeff_zero_eq_eval_zero]; simp) (by omega) ?_ hphirev ?_ ?_
    · exact ⟨X, -1, by ring⟩
    · rw [coeff_zero_eq_eval_zero]; simp; exact ⟨1, by norm_num⟩
    · refine ⟨0, ?_, ?_⟩ <;> simp
      exact neg_one_not_isSquare_three hK
  · refine key (X ^ 3 - X + 1 : K[X]) (by monicity!) (by omega)
      (by rw [coeff_zero_eq_eval_zero]; simp) (by omega) ?_ hchirev ?_ ?_
    · exact ⟨-(X ^ 2 - X), 1, by ring⟩
    · rw [coeff_zero_eq_eval_zero]; simp; exact ⟨1, by norm_num⟩
    · have e : ((X + 1) * (X ^ 3 - X + 1) : K[X]).eval 1 = -1 := by
        simp; linear_combination h3
      exact ⟨1, by rw [e]; exact neg_ne_zero.2 one_ne_zero,
        by rw [e]; exact neg_one_not_isSquare_three hK⟩

/-- `q = 3`, `n` even: `P + 1` of rank one (`-transvections`), via `cycFact_neg_transvection_nonsym`. -/
theorem three_negtransv (hK : Nat.card K = 3) (hn3 : 3 ≤ n) (hev : Even n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hr : ((P : Matrix (Fin n) (Fin n) K) + 1).rank = 1) :
    ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  haveI : NeZero n := ⟨by omega⟩
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have h3' : (3 : K[X]) = 0 := three_eq_zero_poly hK
  have h2 := two_ne_zero_three hK
  have hnr : (-(P : Matrix (Fin n) (Fin n) K) - 1).rank = 1 := by
    have : -(P : Matrix (Fin n) (Fin n) K) - 1 = -((P : Matrix (Fin n) (Fin n) K) + 1) := by abel
    rw [this, GLCore.rank_neg_aux]; exact hr
  have hdn : (-(P : Matrix (Fin n) (Fin n) K)).det = 1 := by
    rw [Matrix.det_neg, hdet, Fintype.card_fin, hev.neg_one_pow, one_mul]
  have hsqn := GLCore.sq_zero_of_rank_one_det' _ hnr hdn
  have hsq : ((P : Matrix (Fin n) (Fin n) K) + 1) * ((P : Matrix (Fin n) (Fin n) K) + 1) = 0 := by
    have : -(P : Matrix (Fin n) (Fin n) K) - 1 = -((P : Matrix (Fin n) (Fin n) K) + 1) := by abel
    rw [this, Matrix.neg_mul, Matrix.mul_neg, neg_neg] at hsqn; exact hsqn
  have fin : ∀ f : K[X], f.Monic → f.natDegree = n → f.coeff 0 ≠ 0 →
      ¬ f.comp (-X) = (-1) ^ n * f →
      (∀ s : GL (Fin n) K, GLCore.IsCyc (s : Matrix (Fin n) (Fin n) K) f →
        WeakReg (s : Matrix (Fin n) (Fin n) K)) →
      IsSquare (((-1 : K)) ^ n * f.coeff 0) →
      (∃ c : K, f.eval c ≠ 0 ∧ ¬ IsSquare (f.eval c)) → ∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
    intro f hm hd h0 hns hW hsqd hadj
    have hcf := GLCore.cycFact_neg_transvection_nonsym hev hm hd h0 h2 hns
      (P : Matrix (Fin n) (Fin n) K) hr hsq
    exact weak_factor_of_cycfact_gen P f hcf hW hsqd (Or.inr ⟨h2, hadj⟩)
  by_cases h5 : 5 ≤ n
  · obtain ⟨f, hm, hdeg, h0, hirr, hW, hsqd, hadj, hns⟩ := fam3 hK h5
    exact fin f hm hdeg h0 hns (fun s hs => hW s hs.1) hsqd hadj
  · have hn4 : n = 4 := by obtain ⟨k, hk⟩ := hev; omega
    subst hn4
    have hd4 : (X ^ 4 + X ^ 3 - X + 1 : K[X]).natDegree = 4 := by compute_degree!
    refine fin (X ^ 4 + X ^ 3 - X + 1 : K[X]) (by monicity!) hd4
      (by rw [coeff_zero_eq_eval_zero]; simp) ?_ ?_ ?_ ?_
    · intro hsym
      have := congrArg (fun p => p.coeff 3) hsym
      simp only [GLCore.coeff_comp_neg_X'] at this
      have hc3 : ((X ^ 4 + X ^ 3 - X + 1 : K[X])).coeff 3 = 1 := by
        simp [coeff_X_pow, coeff_X, coeff_one]
      have hpow : (-1 : K[X]) ^ 4 = C ((-1 : K) ^ 4) := by simp [map_pow]
      rw [hc3, hpow, coeff_C_mul, hc3] at this
      exact h2 (by linear_combination (-1) * this)
    · intro s hs
      refine weak_of_coprime_reverse _ (Matrix.isUnits_det_units s) ?_
      rw [hs.1, WF.rev_3_q4p]; exact WF.cop3_q4p_rev_q4p h3'
    · rw [coeff_zero_eq_eval_zero]; simp; exact ⟨1, by norm_num⟩
    · have e : (X ^ 4 + X ^ 3 - X + 1 : K[X]).eval 1 = -1 := by
        simp; linear_combination h3
      exact ⟨1, by rw [e]; exact neg_ne_zero.2 one_ne_zero,
        by rw [e]; exact neg_one_not_isSquare_three hK⟩

/-- `q = 3`, `n` odd: `P + 1` of rank one, i.e. `-I_{n-1} ⊕ 1`-type (`weak_factor_q3_neg`, Ω-odd owner). -/
theorem three_negone (hK : Nat.card K = 3) (hn3 : 3 ≤ n) (hodd : Odd n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hr : ((P : Matrix (Fin n) (Fin n) K) + 1).rank = 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by obtain ⟨k, hk⟩ := hodd; omega⟩
  exact weak_factor_q3_neg hK m P hdet hr

/-- `q = 3`: `P` not in `Good3`. -/
theorem weak_factor_three_exc (hK : Nat.card K = 3) (hn : 3 ≤ n) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1) (hbad : ¬ GLCore.Good3 (P : Matrix (Fin n) (Fin n) K))
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have lift : (∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹) → ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
    rintro ⟨s, g₀, h1, h2, h3, h4, h5⟩
    exact ⟨1, s, g₀, h1, h2, h3, h4, by simpa using h5⟩
  have h3 := GLCore.three_eq_zero_of_card_three hK
  have hnot : ¬ ((P : Matrix (Fin n) (Fin n) K) = 1 ∨ (2 ≤ ((P : Matrix (Fin n) (Fin n) K) - 1).rank ∧
      2 ≤ ((P : Matrix (Fin n) (Fin n) K) + 1).rank)) := hbad
  push_neg at hnot
  obtain ⟨hP1, hlt⟩ := hnot
  have hP1' : P ≠ 1 := fun h => hP1 (by rw [h]; simp)
  have hpos1 : 1 ≤ ((P : Matrix (Fin n) (Fin n) K) - 1).rank := by
    apply rank_pos_of_ne_zero
    intro h0; apply hP1; exact sub_eq_zero.1 h0
  have hpos2 : 1 ≤ ((P : Matrix (Fin n) (Fin n) K) + 1).rank := by
    apply rank_pos_of_ne_zero
    intro h0
    rcases hP with h | h
    · exact hP1' h
    · apply h (-1)
      have : (P : Matrix (Fin n) (Fin n) K) = -1 := eq_neg_of_add_eq_zero_left h0
      rw [this]; simp
  by_cases hA : 2 ≤ ((P : Matrix (Fin n) (Fin n) K) - 1).rank
  · have hB := hlt hA
    have hr : ((P : Matrix (Fin n) (Fin n) K) + 1).rank = 1 := by omega
    rcases Nat.even_or_odd n with hev | hod
    · exact lift (three_negtransv hK hn hev P hdet hr)
    · exact three_negone hK hn hod P hdet hr
  · have hr : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1 := by omega
    by_cases h5 : 5 ≤ n
    · exact lift (three_transv_ge5 hK h5 P hdet hr)
    · exact lift (three_transv_small hK hn (by omega) P hdet hr)

/-- **`GLF.weak_factor_core` for `q ∈ {2,3}`**.  For `q = 2` the hypothesis `rank (P - 1) ≠ 1` is necessary
(see the note at the top of this file). -/
theorem weak_factor_core_two_three (hn : 3 ≤ n) (h23 : Nat.card K = 2 ∨ Nat.card K = 3)
    (P : GL (Fin n) K) (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP : P = 1 ∨ ∀ c : K, (P : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (hr2 : Nat.card K = 2 → ((P : Matrix (Fin n) (Fin n) K) - 1).rank ≠ 1) :
    ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  have fin1 : (∃ s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      P = s * (g₀ * s * g₀⁻¹)⁻¹) → ∃ h s g₀ : GL (Fin n) K, WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
    rintro ⟨s, g₀, h1, h2, h3, h4, h5⟩
    exact ⟨1, s, g₀, h1, h2, h3, h4, by simpa using h5⟩
  rcases h23 with hK | hK
  · by_cases hG : GLCore.Good2 (P : Matrix (Fin n) (Fin n) K)
    · exact fin1 (weak_factor_two_good hK hn P hdet hG)
    · exfalso
      apply hG
      by_cases h1 : P = 1
      · left; rw [h1]; simp
      · right
        have hne : (P : Matrix (Fin n) (Fin n) K) - 1 ≠ 0 := by
          intro h0
          apply h1
          apply Units.ext
          simpa using sub_eq_zero.1 h0
        have := rank_pos_of_ne_zero _ hne
        have := hr2 hK
        omega
  · by_cases hG : GLCore.Good3 (P : Matrix (Fin n) (Fin n) K)
    · exact fin1 (weak_factor_three_good hK hn P hdet hG)
    · exact weak_factor_three_exc hK hn P hdet hG hP

end CFSG.LeanEval.Ore
