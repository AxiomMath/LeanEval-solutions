module

public import LeanEval.Ore.Lie.TwistedE6.G.PropE12b
public import CFSG.LieType.Chevalley.EvenOddCentralizerRadicalRoots

/-!
# ²E₆ I3(C), double edge `1 – 2`, layer (c1): H2 for direction B (existing `j=2`, new `j=1`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.TauCetiBridge.BigCell CFSG.ClassicalInvolution.ModelFacts
  CFSG.LieType.Steinberg.Adjoint

open CFSG.LeanEval.Ore.Chev (Fjk AdjRoot idxH idxNeg idxNegPair eRow eCol rootVec_inl_apply Ay Fmat Emat Ymat
  Xmat Ecoord ddeg)

variable {k : Type} [Field k] [Finite k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

theorem ddeg_E6_32_le_one : ddeg Tag.E6 (nd 3) (nd 2) ≤ 1 := by
  have hne : (nd 2 : Fin Tag.E6.rank) ≠ nd 3 := by decide
  have h1 : (-(Pi.single (nd 2) 1 : Fin Tag.E6.rank → ℤ)) ≠ Pi.single (nd 3) 1 := fun h => by
    have := congrFun h (nd 2)
    simp [Pi.single_apply, hne] at this
  have h2 : (-(Pi.single (nd 2) 1 : Fin Tag.E6.rank → ℤ)) ≠ -Pi.single (nd 3) 1 := fun h => by
    have := congrFun (neg_injective h) (nd 2)
    simp [Pi.single_apply, hne] at this
  have := CFSG.LieType.Chevalley.EvenOddRadical.string_le_one (τ := Tag.E6) (Or.inr (Or.inl rfl))
    (isRoot_neg_single Tag.E6 (nd 2)) h1 h2
  unfold ddeg
  omega

theorem natMat_conj_yy2 (U : fixedGroup k θ) (w : fixedFieldE6 θ) :
    natMat Tag.E6 k ((psiAd (yy hθ ⟨2, by decide⟩ (-w) * U * yy hθ ⟨2, by decide⟩ w) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)) =
      Ymat (nd 3) (-(w : k)) * natMat Tag.E6 k ((psiAd U : ModGL Tag.E6 k) : Module.End k (RootModule Tag.E6 k)) *
        Ymat (nd 3) (w : k) := by
  rw [map_mul, map_mul, psiAd_yy_2 hθ (h0 := by decide), psiAd_yy_2 hθ (h0 := by decide)]
  simp only [Units.val_mul, map_mul, Ymat, NegMemClass.coe_neg]

open Polynomial in
theorem bad_of_poly_fix (R : k[X]) (hR : R ≠ 0) (hd : R.natDegree ≤ 1) :
    ∃ B : Finset (fixedFieldE6 θ), B.card ≤ 1 ∧ ∀ w ∉ B, R.eval (w : k) ≠ 0 := by
  classical
  haveI : Fintype (fixedFieldE6 θ) := Fintype.ofFinite _
  refine ⟨Finset.univ.filter fun w : fixedFieldE6 θ => R.eval (w : k) = 0, ?_, fun w hw => ?_⟩
  · calc _ ≤ R.roots.toFinset.card := by
          refine Finset.card_le_card_of_injOn (fun w : fixedFieldE6 θ => (w : k)) (fun w hw => ?_) ?_
          · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hw
            simp [Multiset.mem_toFinset, mem_roots hR, hw]
          · intro a _ b _ h; exact Subtype.ext h
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := card_roots' R
      _ ≤ 1 := hd
  · simpa using hw

open Polynomial in
theorem H2_B (U1 : fixedGroup k θ) (bk : fixedFieldE6 θ) (bj : k)
    (hCk : CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 3) (psiAd U1) (bk : k))
    (hCj : CFSG.LeanEval.Ore.Chev.Coord Tag.E6 k (nd 2) (psiAd U1) bj) (hΦ : PhiB U1 ≠ 0) :
    ∃ B : Finset (fixedFieldE6 θ), B.card ≤ 1 ∧ ∀ w ∉ B,
      Ecoord Tag.E6 k (nd 2) (psiAd (yy hθ ⟨2, by decide⟩ (-w) *
        (U1 * xx hθ ⟨2, by decide⟩ (-bk)) * yy hθ ⟨2, by decide⟩ w)) ≠ 0 := by
  classical
  have hU := hUE6 (k := k)
  have hne : (nd 2 : Fin Tag.E6.rank) ≠ nd 3 := by decide
  have hq1 : psiAd (U1 * xx hθ ⟨2, by decide⟩ (-bk)) = psiAd U1 * xUnit Tag.E6 k (nd 3) (-(bk : k)) := by
    rw [map_mul, psiAd_xx_2 hθ (h0 := by decide)]; simp
  obtain ⟨Nc, hNc, hcol⟩ := (CFSG.LeanEval.Ore.Chev.Fmat_col_neg hU hne).1 adjRoot_23
  obtain ⟨N2, hN2, hent⟩ := CFSG.LeanEval.Ore.Chev.entry_mul_xk_neg hU hne adjRoot_23
  have hentry := hent _ _ _ hCk hCj
  obtain ⟨R, hRd, hReval, hR0, hR1⟩ := CFSG.LeanEval.Ore.Chev.y_conj_coord_poly (τ := Tag.E6) (K := k)
    (k := nd 3) (i := nd 2) hne.symm.symm
    (natMat Tag.E6 k ((psiAd (U1 * xx hθ ⟨2, by decide⟩ (-bk)) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)))
  set Q := natMat Tag.E6 k ((psiAd (U1 * xx hθ ⟨2, by decide⟩ (-bk)) : ModGL Tag.E6 k) :
      Module.End k (RootModule Tag.E6 k)) with hQdef
  have hQ0 : Q (idxH (nd 2)) (idxNeg (nd 2)) = bj := by
    have h := (hCj.mul_x (j := nd 3) (by decide) (-(bk : k))).E
    rw [← hq1] at h
    unfold Ecoord eRow eCol at h
    exact h
  have hQγ : Q (idxH (nd 2)) (idxNegPair (nd 2) (nd 3) adjRoot_23) =
      PhiB U1 - (bk : k) * N2 * bj := by
    rw [hQdef, hq1]; exact hentry
  have hlin : (Q * Fmat Tag.E6 k (nd 3) - Fmat Tag.E6 k (nd 3) * Q) (idxH (nd 2)) (idxNeg (nd 2)) =
      Nc * (PhiB U1 - (bk : k) * N2 * bj) := by
    rw [← hQγ, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, CFSG.LeanEval.Ore.Chev.Fmat_row_h hne, zero_mul, Finset.sum_const_zero, sub_zero]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hRne : R ≠ 0 := by
    intro h0
    by_cases hb : bj = 0
    · have : R.coeff 1 = Nc * PhiB U1 := by rw [hR1, hlin, hb]; ring
      rw [h0, coeff_zero] at this
      exact mul_ne_zero hNc hΦ this.symm
    · have h5 : R.coeff 0 = bj := by rw [hR0, hQ0]
      rw [h0, coeff_zero] at h5
      exact hb h5.symm
  obtain ⟨B, hBc, hB⟩ := bad_of_poly_fix (θ := θ) R hRne (hRd.trans ddeg_E6_32_le_one)
  refine ⟨B, hBc, fun w hw => ?_⟩
  have h2 := natMat_conj_yy2 hθ (U1 * xx hθ ⟨2, by decide⟩ (-bk)) w
  have h3 := hReval (w : k)
  have h4 : Ecoord Tag.E6 k (nd 2) (psiAd (yy hθ ⟨2, by decide⟩ (-w) *
      (U1 * xx hθ ⟨2, by decide⟩ (-bk)) * yy hθ ⟨2, by decide⟩ w)) = R.eval (w : k) := by
    unfold Ecoord eRow eCol
    rw [h2]
    exact h3
  rw [h4]
  exact hB w hw

end CFSG.LeanEval.Ore.TwistedE6Core
