module

public import LeanEval.Ore.Lie.PSU.Small2.Q3.Fam3Tr
public import LeanEval.Ore.Lie.PSU.Small2.DataStubs
public import LeanEval.Ore.Lie.PSU.Small2.Q3.Setup3

/-!
# P3a for `q = 3`: `exists_famPoly_three`
-/

public section

namespace CFSG.LeanEval.Ore.SUn.Cell

open Polynomial CFSG.LeanEval.Ore.SUn.Small2 CFSG.LeanEval.Ore.SUn.Small2.Q3

variable {K : Type} [Field K] [Finite K] {σ : K →+* K} [CharP K 3] (θ : K) (hθ : θ ^ 2 = θ + 1)
  (hσq : ∀ x, σ x = x ^ 3)

theorem map_coeff0_ne {x : K[X]} (hx : x.coeff 0 ≠ 0) : (x.map σ).coeff 0 ≠ 0 := by
  rw [coeff_map]; exact (map_ne_zero σ).2 hx

theorem tp_L1 : toPoly θ hθ pL1 = X - C θ := by
  show toPoly θ hθ [fe 6, fe 1] = _
  rw [toPoly_lin, ev_fe6, C_neg, sub_eq_add_neg]

include hθ hσq in
theorem tp_L2 : toPoly θ hθ pL2 = X - C (σ θ) := by
  show toPoly θ hθ [fe 5, fe 1] = _
  rw [toPoly_lin, ev_fe5, sigma_theta θ hθ hσq]
  simp only [map_sub, map_one]
  ring

theorem c0_L1 : (toPoly θ hθ pL1).coeff 0 = -θ := by
  rw [coeff_toPoly]; exact ev_fe6 θ hθ

theorem c0_L2 : (toPoly θ hθ pL2).coeff 0 = θ - 1 := by
  rw [coeff_toPoly]; exact ev_fe5 θ hθ

theorem c0_Phi : (toPoly θ hθ pPhi).coeff 0 = 1 := by
  rw [coeff_toPoly]; exact ev_fe1 θ hθ

theorem c0_Psi : (toPoly θ hθ pPsi).coeff 0 = 1 := by
  rw [coeff_toPoly]; exact ev_fe1 θ hθ

theorem getD_head (l : PL) : l.getD 0 0 = l.headD 0 := by cases l <;> simp


section fam

variable (a b : ℕ)

include hσq in
theorem ureg_fam3 : UReg σ (toPoly θ hθ pL1 * toPoly θ hθ pL2 * (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b)) := by
  obtain ⟨-, -, c1⟩ := goodL_facts θ hθ good_pL1
  obtain ⟨-, -, c2⟩ := goodL_facts θ hθ good_pL2
  obtain ⟨-, -, c3⟩ := goodL_facts θ hθ good_pPhi
  obtain ⟨-, -, c4⟩ := goodL_facts θ hθ good_pPsi
  unfold UReg
  rw [map_four, frev_four a b (map_coeff0_ne c1) (map_coeff0_ne c2) (map_coeff0_ne c3)
    (map_coeff0_ne c4), im_T θ hθ hσq frevOK_L1_frob frev_L1_frob,
    im_T θ hθ hσq frevOK_L2_frob frev_L2_frob, im_T θ hθ hσq frevOK_Phi_frob frev_Phi_frob,
    im_T θ hθ hσq frevOK_Psi_frob frev_Psi_frob]
  refine cop_four (x := ![toPoly θ hθ pL1, toPoly θ hθ pL2, toPoly θ hθ pPhi, toPoly θ hθ pPsi])
    (y := ![toPoly θ hθ pL1i, toPoly θ hθ pL2i, toPoly θ hθ pPhii, toPoly θ hθ pPsii]) a b ?_
  intro i j
  fin_cases i <;> fin_cases j
  exacts [cp_L1_L1i θ hθ, cp_L1_L2i θ hθ, cp_L1_Phii θ hθ, cp_L1_Psii θ hθ, cp_L2_L1i θ hθ, cp_L2_L2i θ hθ, cp_L2_Phii θ hθ, cp_L2_Psii θ hθ, cp_Phi_L1i θ hθ, cp_Phi_L2i θ hθ, cp_Phi_Phii θ hθ, cp_Phi_Psii θ hθ, cp_Psi_L1i θ hθ, cp_Psi_L2i θ hθ, cp_Psi_Phii θ hθ, cp_Psi_Psii θ hθ]

include hσq in
theorem ureg_g_fam3 : UReg σ (toPoly θ hθ pL2 * toPoly θ hθ pL2r *
    (toPoly θ hθ pPhir ^ a * toPoly θ hθ pPsir ^ b)) := by
  obtain ⟨-, -, c1⟩ := goodL_facts θ hθ good_pL2
  obtain ⟨-, -, c2⟩ := goodL_facts θ hθ good_pL2r
  obtain ⟨-, -, c3⟩ := goodL_facts θ hθ good_pPhir
  obtain ⟨-, -, c4⟩ := goodL_facts θ hθ good_pPsir
  unfold UReg
  rw [map_four, frev_four a b (map_coeff0_ne c1) (map_coeff0_ne c2) (map_coeff0_ne c3)
    (map_coeff0_ne c4), im_T θ hθ hσq frevOK_L2_frob frev_L2_frob,
    im_T θ hθ hσq frevOK_L2r_frob frev_L2r_frob, im_T θ hθ hσq frevOK_Phir_frob frev_Phir_frob,
    im_T θ hθ hσq frevOK_Psir_frob frev_Psir_frob]
  refine cop_four (x := ![toPoly θ hθ pL2, toPoly θ hθ pL2r, toPoly θ hθ pPhir, toPoly θ hθ pPsir])
    (y := ![toPoly θ hθ pL2i, toPoly θ hθ pL2ri, toPoly θ hθ pPhiri, toPoly θ hθ pPsiri]) a b ?_
  intro i j
  fin_cases i <;> fin_cases j
  exacts [cp_L2_L2i θ hθ, cp_L2_L2ri θ hθ, cp_L2_Phiri θ hθ, cp_L2_Psiri θ hθ, cp_L2r_L2i θ hθ, cp_L2r_L2ri θ hθ, cp_L2r_Phiri θ hθ, cp_L2r_Psiri θ hθ, cp_Phir_L2i θ hθ, cp_Phir_L2ri θ hθ, cp_Phir_Phiri θ hθ, cp_Phir_Psiri θ hθ, cp_Psir_L2i θ hθ, cp_Psir_L2ri θ hθ, cp_Psir_Phiri θ hθ, cp_Psir_Psiri θ hθ]

theorem sigma_neg_one' (hσ1 : ∀ x : K, σ x = x ^ 3) : σ (-1 : K) = -1 := by
  rw [map_neg, map_one]

include hθ hσq in
theorem fam3_direct : FamPoly σ (2 + 2 * a + 3 * b) 1 := by
  obtain ⟨mL1, dL1, cL1⟩ := goodL_facts θ hθ good_pL1
  obtain ⟨mL2, dL2, cL2⟩ := goodL_facts θ hθ good_pL2
  obtain ⟨mPhi, dPhi, cPhi⟩ := goodL_facts θ hθ good_pPhi
  obtain ⟨mPsi, dPsi, cPsi⟩ := goodL_facts θ hθ good_pPsi
  obtain ⟨mL1r, dL1r, cL1r⟩ := goodL_facts θ hθ good_pL1r
  obtain ⟨mL2r, dL2r, cL2r⟩ := goodL_facts θ hθ good_pL2r
  obtain ⟨mPhir, dPhir, cPhir⟩ := goodL_facts θ hθ good_pPhir
  obtain ⟨mPsir, dPsir, cPsir⟩ := goodL_facts θ hθ good_pPsir
  have eL1 : (toPoly θ hθ pL1).natDegree = 1 := by rw [dL1]; rfl
  have eL2 : (toPoly θ hθ pL2).natDegree = 1 := by rw [dL2]; rfl
  have ePhi : (toPoly θ hθ pPhi).natDegree = 2 := by rw [dPhi]; rfl
  have ePsi : (toPoly θ hθ pPsi).natDegree = 3 := by rw [dPsi]; rfl
  have eL1r : (toPoly θ hθ pL1r).natDegree = 1 := by rw [dL1r]; rfl
  have eL2r : (toPoly θ hθ pL2r).natDegree = 1 := by rw [dL2r]; rfl
  have ePhir : (toPoly θ hθ pPhir).natDegree = 2 := by rw [dPhir]; rfl
  have ePsir : (toPoly θ hθ pPsir).natDegree = 3 := by rw [dPsir]; rfl
  obtain ⟨hh1, hh2, hh3⟩ := head_direct
  have g1 : (toPoly θ hθ pL1r).coeff 0 * (toPoly θ hθ pL2r).coeff 0 = -1 := by
    rw [coeff_toPoly, coeff_toPoly, getD_head, getD_head, ← map_mul, hh1, ev_fe2]
  have g2 : (toPoly θ hθ pPhir).coeff 0 = 1 := by
    rw [coeff_toPoly, getD_head, hh2, ev_fe1]
  have g3 : (toPoly θ hθ pPsir).coeff 0 = 1 := by
    rw [coeff_toPoly, getD_head, hh3, ev_fe1]
  have f0 : (toPoly θ hθ pL1).coeff 0 * (toPoly θ hθ pL2).coeff 0 = -1 := by
    rw [c0_L1, c0_L2]; linear_combination (-1 : K) * hθ
  have hf0 : (toPoly θ hθ pL1 * toPoly θ hθ pL2 *
      (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b)).coeff 0 = -1 := by
    rw [coeff0_four, f0, c0_Phi, c0_Psi]; simp
  have hg0 : (toPoly θ hθ pL1r * toPoly θ hθ pL2r *
      (toPoly θ hθ pPhir ^ a * toPoly θ hθ pPsir ^ b)).coeff 0 = -1 := by
    rw [coeff0_four, g1, g2, g3]; simp
  have hpL1 := tp_L1 θ hθ
  have hLcop : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pL2 *
      (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b)) :=
    (cp_L1_L2 θ hθ).mul_right (((cp_L1_Phi θ hθ).pow_right).mul_right ((cp_L1_Psi θ hθ).pow_right))
  refine ⟨toPoly θ hθ pL1 * toPoly θ hθ pL2, toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b,
    toPoly θ hθ pL1r * toPoly θ hθ pL2r, toPoly θ hθ pPhir ^ a * toPoly θ hθ pPsir ^ b,
    mL1.mul mL2, (mPhi.pow a).mul (mPsi.pow b), mL1r.mul mL2r, (mPhir.pow a).mul (mPsir.pow b),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [natDegree_four a b mL1 mL2 mPhi mPsi, eL1, eL2, ePhi, ePsi]; ring
  · rw [natDegree_four a b mL1r mL2r mPhir mPsir, eL1r, eL2r, ePhir, ePsir]; ring
  · rw [mL1.natDegree_mul mL2, eL1, eL2]
  · rw [mL1r.natDegree_mul mL2r, eL1r, eL2r]
  · exact cop_split a b (cp_L1_Phi θ hθ) (cp_L1_Psi θ hθ) (cp_L2_Phi θ hθ) (cp_L2_Psi θ hθ)
  · exact cop_split a b (cp_L1r_Phir θ hθ) (cp_L1r_Psir θ hθ) (cp_L2r_Phir θ hθ) (cp_L2r_Psir θ hθ)
  · rw [hf0]; exact neg_ne_zero.2 one_ne_zero
  · rw [hg0]; exact neg_ne_zero.2 one_ne_zero
  · rw [hf0, hg0]; simp
  · rw [frev_four a b cL1 cL2 cPhi cPsi, fr_T θ hθ frevOK_L1 frev_L1, fr_T θ hθ frevOK_L2 frev_L2,
      fr_T θ hθ frevOK_Phi frev_Phi, fr_T θ hθ frevOK_Psi frev_Psi]
  · exact ureg_fam3 θ hθ hσq a b
  · rw [hf0, map_neg, map_one]
  · refine ⟨toPoly θ hθ pL1, toPoly θ hθ pL2 * (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b),
      by rw [mul_assoc], hLcop, ?_, ?_⟩
    · rw [eL1]
    · intro t
      refine ⟨t⁻¹, ?_⟩
      rw [eL1, pow_one, Units.mul_inv, map_one]

include hθ hσq in
theorem fam3_swap : FamPoly σ (2 + 2 * a + 3 * b) (-1) := by
  obtain ⟨mL1, dL1, cL1⟩ := goodL_facts θ hθ good_pL1
  obtain ⟨mL2, dL2, cL2⟩ := goodL_facts θ hθ good_pL2
  obtain ⟨mPhi, dPhi, cPhi⟩ := goodL_facts θ hθ good_pPhi
  obtain ⟨mPsi, dPsi, cPsi⟩ := goodL_facts θ hθ good_pPsi
  obtain ⟨mL2r, dL2r, cL2r⟩ := goodL_facts θ hθ good_pL2r
  obtain ⟨mPhir, dPhir, cPhir⟩ := goodL_facts θ hθ good_pPhir
  obtain ⟨mPsir, dPsir, cPsir⟩ := goodL_facts θ hθ good_pPsir
  have eL1 : (toPoly θ hθ pL1).natDegree = 1 := by rw [dL1]; rfl
  have eL2 : (toPoly θ hθ pL2).natDegree = 1 := by rw [dL2]; rfl
  have ePhi : (toPoly θ hθ pPhi).natDegree = 2 := by rw [dPhi]; rfl
  have ePsi : (toPoly θ hθ pPsi).natDegree = 3 := by rw [dPsi]; rfl
  have eL2r : (toPoly θ hθ pL2r).natDegree = 1 := by rw [dL2r]; rfl
  have ePhir : (toPoly θ hθ pPhir).natDegree = 2 := by rw [dPhir]; rfl
  have ePsir : (toPoly θ hθ pPsir).natDegree = 3 := by rw [dPsir]; rfl
  obtain ⟨-, hh2, hh3⟩ := head_direct
  have hh1 := head_swap
  have g1 : (toPoly θ hθ pL2).coeff 0 * (toPoly θ hθ pL2r).coeff 0 = 1 := by
    rw [coeff_toPoly, coeff_toPoly, getD_head, getD_head, ← map_mul, hh1, ev_fe1]
  have g2 : (toPoly θ hθ pPhir).coeff 0 = 1 := by
    rw [coeff_toPoly, getD_head, hh2, ev_fe1]
  have g3 : (toPoly θ hθ pPsir).coeff 0 = 1 := by
    rw [coeff_toPoly, getD_head, hh3, ev_fe1]
  have f0 : (toPoly θ hθ pL1).coeff 0 * (toPoly θ hθ pL2).coeff 0 = -1 := by
    rw [c0_L1, c0_L2]; linear_combination (-1 : K) * hθ
  have hf0 : (toPoly θ hθ pL1 * toPoly θ hθ pL2 *
      (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b)).coeff 0 = -1 := by
    rw [coeff0_four, f0, c0_Phi, c0_Psi]; simp
  have hg0 : (toPoly θ hθ pL2 * toPoly θ hθ pL2r *
      (toPoly θ hθ pPhir ^ a * toPoly θ hθ pPsir ^ b)).coeff 0 = 1 := by
    rw [coeff0_four, g1, g2, g3]; simp
  have hpL1 := tp_L1 θ hθ
  have hpL2 := tp_L2 θ hθ hσq
  have hLcop : IsCoprime (toPoly θ hθ pL1) (toPoly θ hθ pL2 *
      (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b)) :=
    (cp_L1_L2 θ hθ).mul_right (((cp_L1_Phi θ hθ).pow_right).mul_right ((cp_L1_Psi θ hθ).pow_right))
  have hrest : (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b).coeff 0 ≠ 0 := by
    rw [coeff0_mulq, coeff0_powq, coeff0_powq]
    exact mul_ne_zero (pow_ne_zero _ cPhi) (pow_ne_zero _ cPsi)
  refine ⟨toPoly θ hθ pL1 * toPoly θ hθ pL2, toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b,
    toPoly θ hθ pL2 * toPoly θ hθ pL2r, toPoly θ hθ pPhir ^ a * toPoly θ hθ pPsir ^ b,
    mL1.mul mL2, (mPhi.pow a).mul (mPsi.pow b), mL2.mul mL2r, (mPhir.pow a).mul (mPsir.pow b),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨θ, ?_⟩⟩
  · rw [natDegree_four a b mL1 mL2 mPhi mPsi, eL1, eL2, ePhi, ePsi]; ring
  · rw [natDegree_four a b mL2 mL2r mPhir mPsir, eL2, eL2r, ePhir, ePsir]; ring
  · rw [mL1.natDegree_mul mL2, eL1, eL2]
  · rw [mL2.natDegree_mul mL2r, eL2, eL2r]
  · exact cop_split a b (cp_L1_Phi θ hθ) (cp_L1_Psi θ hθ) (cp_L2_Phi θ hθ) (cp_L2_Psi θ hθ)
  · exact cop_split a b (cp_L2_Phir θ hθ) (cp_L2_Psir θ hθ) (cp_L2r_Phir θ hθ) (cp_L2r_Psir θ hθ)
  · rw [hf0]; exact neg_ne_zero.2 one_ne_zero
  · rw [hg0]; exact one_ne_zero
  · rw [hf0, hg0]; simp
  · refine ⟨toPoly θ hθ pL2 * (toPoly θ hθ pPhi ^ a * toPoly θ hθ pPsi ^ b), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← hpL1, mul_assoc]
    · intro h0
      obtain ⟨u, v, huv⟩ := hLcop
      have := congrArg (Polynomial.eval θ) huv
      rw [hpL1] at this
      simp [h0] at this
    · rw [frev_mul _ _ cL2 (by rw [coeff0_mulq]; exact mul_ne_zero (by rw [coeff0_powq]; exact pow_ne_zero _ cPhi) (by rw [coeff0_powq]; exact pow_ne_zero _ cPsi)),
        frev_mul _ _ (by rw [coeff0_powq]; exact pow_ne_zero _ cPhi) (by rw [coeff0_powq]; exact pow_ne_zero _ cPsi),
        frev_pow cPhi, frev_pow cPsi, fr_T θ hθ frevOK_L2 frev_L2, fr_T θ hθ frevOK_Phi frev_Phi,
        fr_T θ hθ frevOK_Psi frev_Psi, ← hpL2, mul_assoc]
    · exact ureg_fam3 θ hθ hσq a b
    · exact ureg_g_fam3 θ hθ hσq a b
    · rw [hf0, map_neg, map_one]

end fam

variable {K : Type} [Field K] [Finite K] {σ : K →+* K}

/-- **P3a (`q = 3`).** -/
theorem exists_famPoly_three {q : ℕ} (hσq : ∀ x, σ x = x ^ q) (hσ : ∀ x, σ (σ x) = x)
    (hK : Nat.card K = q ^ 2) (hq : q = 3) {m : ℕ} (hm : 4 ≤ m) {δ : K} (hδ : σ δ = δ)
    (hδ0 : δ ≠ 0) : FamPoly σ m δ := by
  subst hq
  haveI : CharP K 3 := charP_three hK
  obtain ⟨θ, hθ⟩ := exists_theta hK
  have hδ1 : δ = 1 ∨ δ = -1 := by
    rw [hσq] at hδ
    have : (δ - 1) * (δ + 1) = 0 := by
      have : δ * ((δ - 1) * (δ + 1)) = 0 := by linear_combination hδ
      exact (mul_eq_zero.1 this).resolve_left hδ0
    rcases mul_eq_zero.1 this with h | h
    · left; exact sub_eq_zero.1 h
    · right; exact eq_neg_of_add_eq_zero_left h
  obtain ⟨a, b, hab⟩ : ∃ a b : ℕ, m = 2 + 2 * a + 3 * b := by
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k - 1, 0, by omega⟩
    · exact ⟨k - 2, 1, by omega⟩
  subst hab
  rcases hδ1 with rfl | rfl
  · exact fam3_direct θ hθ hσq a b
  · exact fam3_swap θ hθ hσq a b

end CFSG.LeanEval.Ore.SUn.Cell
