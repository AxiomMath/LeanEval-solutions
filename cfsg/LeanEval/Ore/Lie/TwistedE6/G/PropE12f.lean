module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12e

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (c4): `H2_A`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint CFSG.LeanEval.Ore.GaussAbstract Polynomial

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow eCol rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord ddeg)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem H2_A (q : ℕ) (hq : 5 ≤ q) (hFr : ∀ c, θ c = c ^ q) (hk3 : 3 ≤ Nat.card k)
    (U1 : fixedGroup k θ) (bk bj : k)
    (hCk : CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 2) (psiAd U1) bk)
    (hCj : CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 3) (psiAd U1) bj) (hΦ : PhiA U1 ≠ 0) :
    ∃ B : Finset k, B.card ≤ 2 * (1 + q) ∧ ∀ w ∉ B,
      Ecoord Tag.E6 k (nd 3) (psiAd (yy hθ ⟨1, by decide⟩ (-w) *
        (U1 * xx hθ ⟨1, by decide⟩ (-bk)) * yy hθ ⟨1, by decide⟩ w)) ≠ 0 := by
  classical
  have hU := hUE6 (k := k)
  have hne : (nd 3 : Fin Tag.E6.rank) ≠ nd 2 := by decide
  have hq1 : psiAd (U1 * xx hθ ⟨1, by decide⟩ (-bk)) =
      psiAd U1 * xUnit Tag.E6 k (nd 2) (-bk) * xUnit Tag.E6 k (nd 4) (-θ bk) := by
    rw [map_mul, psiAd_xx_1 hθ (h0 := by decide), map_neg, mul_assoc]
  obtain ⟨Nc, hNc, hcol⟩ := (CFSG.LeanEval.Ore.Chev.Fmat_col_neg hU hne).1 adjRoot_32
  obtain ⟨N2, hN2, hent⟩ := CFSG.LeanEval.Ore.Chev.entry_mul_xk_neg hU hne adjRoot_32
  have hentry := hent _ _ _ hCk hCj
  obtain ⟨R, hRd, hReval, hR0, hR1⟩ := CFSG.LeanEval.Ore.Chev.y_conj_coord_poly (τ := Tag.E6) (K := k)
    (k := nd 2) (i := nd 3) hne
    (natMat Tag.E6 k ((psiAd (U1 * xx hθ ⟨1, by decide⟩ (-bk)) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)))
  set Q := natMat Tag.E6 k ((psiAd (U1 * xx hθ ⟨1, by decide⟩ (-bk)) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)) with hQdef
  have hQ0 : Q (idxH (nd 3)) (idxNeg (nd 3)) = bj := by
    have h := ((hCj.mul_x (j := nd 2) (by decide) (-bk)).mul_x (j := nd 4) (by decide) (-θ bk)).E
    rw [← hq1] at h
    unfold Ecoord eRow eCol at h
    exact h
  have hQγ : Q (idxH (nd 3)) (idxNegPair (nd 3) (nd 2) adjRoot_32) =
      PhiA U1 - bk * N2 * bj := by
    rw [hQdef, hq1, natMat_xfix_right_A]; exact hentry
  have hlin : (Q * Fmat Tag.E6 k (nd 2) - Fmat Tag.E6 k (nd 2) * Q) (idxH (nd 3)) (idxNeg (nd 3)) =
      Nc * (PhiA U1 - bk * N2 * bj) := by
    rw [← hQγ, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, CFSG.LeanEval.Ore.Chev.Fmat_row_h hne, zero_mul, Finset.sum_const_zero, sub_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hRne : R ≠ 0 := by
    intro h0
    by_cases hb : bj = 0
    · have : R.coeff 1 = Nc * PhiA U1 := by rw [hR1, hlin, hb]; ring
      rw [h0, coeff_zero] at this
      exact mul_ne_zero hNc hΦ this.symm
    · have h5 : R.coeff 0 = bj := by rw [hR0, hQ0]
      rw [h0, coeff_zero] at h5
      exact hb h5.symm
  -- a point where the one-variable polynomial is nonzero
  obtain ⟨w0, hw0⟩ := exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans
      (hRd.trans ddeg_E6_23_le_one))) ?_
    omega)
  have hRw : R.eval w0 ≠ 0 := fun e => hw0 (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  have hP : Rp Q (idxH (nd 3)) (idxNeg (nd 3)) ≠ 0 := by
    intro h0
    have h1 := eval_Rp Q (idxH (nd 3)) (idxNeg (nd 3)) ![w0, 0]
    rw [h0, map_zero] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Ymat_zero6, Matrix.mul_one] at h1
    have h2 := hReval w0
    rw [Matrix.mul_assoc, row_mul_unit6 (fun a => Ymat_row_h6 hne (-w0) a)] at h2
    exact hRw (h2.symm.trans h1.symm)
  have hdeg : ∀ i, MvPolynomial.degreeOf i (Rp Q (idxH (nd 3)) (idxNeg (nd 3))) < q := fun i =>
    lt_of_le_of_lt (degreeOf_Rp Q _ _ i) (by omega)
  have hPf := frobSubst_ne_zero q 2 (by omega) _ hP hdeg
  refine ⟨(frobSubst q 2 (Rp Q (idxH (nd 3)) (idxNeg (nd 3)))).roots.toFinset, ?_, fun w hw => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    refine (natDegree_frobSubst_le q 2 _).trans ?_
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    have h0 := degreeOf_Rp Q (idxH (nd 3)) (idxNeg (nd 3)) 0
    have h1 := degreeOf_Rp Q (idxH (nd 3)) (idxNeg (nd 3)) 1
    calc _ ≤ 2 * 1 + 2 * q := add_le_add (Nat.mul_le_mul_right 1 h0) (Nat.mul_le_mul_right q h1)
      _ = 2 * (1 + q) := by ring
  · have hne' : (frobSubst q 2 (Rp Q (idxH (nd 3)) (idxNeg (nd 3)))).eval w ≠ 0 := fun e =>
      hw (Multiset.mem_toFinset.2 ((mem_roots hPf).2 e))
    rw [eval_frobSubst] at hne'
    have e : (![w, θ w] : Fin 2 → k) = fun i : Fin 2 => w ^ q ^ (i : ℕ) := by
      funext i
      fin_cases i
      · simp
      · simp [hFr]
    rw [← e, eval_Rp] at hne'
    have h2 := natMat_conj_yy1 hθ (U1 * xx hθ ⟨1, by decide⟩ (-bk)) w
    unfold Ecoord
    change (natMat Tag.E6 k _) (idxH (nd 3)) (idxNeg (nd 3)) ≠ 0
    rw [h2, Matrix.mul_assoc, row_mul_unit6 (fun a => pair_row (-w) (-θ w) a)]
    exact hne'

end CFSG.LeanEval.Ore.TwistedE6Core
