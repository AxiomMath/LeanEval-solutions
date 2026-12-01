module

public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaisePoly

/-!
# ²E₆ base case, lower step: conjugation entries of a pair-node `y`-element are polynomials in `(w, θ w)`

Mirror of `BaseRaisePoly` for `Y_a(-u₀) Y_b(-u₁) Q Y_a(u₀) Y_b(u₁)` (³D₄ `GaussTwY1Poly`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.GaussAbstract
  CFSG.TauCetiBridge.BigCell Polynomial

variable {K : Type} [Field K]

/-- the `K[X]`-matrix of `y_j(X)` -/
def PAm2 (j : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K[X] :=
  (Ay E6t j).map (Polynomial.map (Int.castRingHom K))

theorem eval_PAm2 (j : Fin E6t.rank) (w : K) (a b : Fin (nLab E6t)) :
    (PAm2 j a b).eval w = Ymat (τ := E6t) (K := K) j w a b := by
  simp only [PAm2, Matrix.map_apply, Polynomial.eval_map, Ymat]
  rw [natMat_yUnit]

theorem natDegree_PAm2 (j : Fin E6t.rank) (a b : Fin (nLab E6t)) :
    (PAm2 (K := K) j a b).natDegree ≤ 2 :=
  (Polynomial.natDegree_map_le).trans (natDegree_Ay_le_two (by decide) j a b)

/-- the two-variable matrix of `y_a(X₀) y_b(X₁)` -/
def YP2pos (a b : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) (R2 K) :=
  ((PAm2 a).map (emb2 0)) * ((PAm2 b).map (emb2 1))

/-- the same with `Xᵢ ↦ -Xᵢ` -/
def YP2neg (a b : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) (R2 K) :=
  ((PAm2 a).map fun q => emb2 0 (q.comp (-X))) * ((PAm2 b).map fun q => emb2 1 (q.comp (-X)))

/-- the conjugation polynomial -/
def P2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) : R2 K :=
  ∑ x, ∑ y, YP2neg a b r x * MvPolynomial.C (Q x y) * YP2pos a b y c

theorem eval_emby_mat2 (u : Fin 2 → K) (i : Fin 2) (j : Fin E6t.rank) :
    (MvPolynomial.eval u).mapMatrix ((PAm2 (K := K) j).map (emb2 i)) = Ymat (τ := E6t) j (u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb2, eval_PAm2]

theorem eval_emby_mat2_neg (u : Fin 2 → K) (i : Fin 2) (j : Fin E6t.rank) :
    (MvPolynomial.eval u).mapMatrix ((PAm2 (K := K) j).map fun q => emb2 i (q.comp (-X))) =
      Ymat (τ := E6t) j (-u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb2, eval_PAm2]

theorem eval_YP2pos (a b : Fin E6t.rank) (u : Fin 2 → K) :
    (MvPolynomial.eval u).mapMatrix (YP2pos (K := K) a b) =
      Ymat (τ := E6t) a (u 0) * Ymat b (u 1) := by
  unfold YP2pos
  rw [map_mul, eval_emby_mat2, eval_emby_mat2]

theorem eval_YP2neg (a b : Fin E6t.rank) (u : Fin 2 → K) :
    (MvPolynomial.eval u).mapMatrix (YP2neg (K := K) a b) =
      Ymat (τ := E6t) a (-u 0) * Ymat b (-u 1) := by
  unfold YP2neg
  rw [map_mul, eval_emby_mat2_neg, eval_emby_mat2_neg]

theorem eval_P2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) (u : Fin 2 → K) :
    MvPolynomial.eval u (P2poly a b Q r c) =
      ((Ymat (τ := E6t) a (-u 0) * Ymat b (-u 1)) * Q * (Ymat a (u 0) * Ymat b (u 1))) r c := by
  rw [← eval_YP2pos, ← eval_YP2neg]
  simp only [P2poly, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply, Finset.sum_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]

theorem degM_YP2pos (a b : Fin E6t.rank) (l : Fin 2) : DegM2 l 2 (YP2pos (K := K) a b) := by
  have h0 := degM2_emb l 0 (PAm2 (K := K) a) (natDegree_PAm2 _)
  have h1 := degM2_emb l 1 (PAm2 (K := K) b) (natDegree_PAm2 _)
  have := h0.mul h1
  unfold YP2pos
  fin_cases l <;> exact fun x y => (this x y).trans (by simp)

theorem degM_YP2neg (a b : Fin E6t.rank) (l : Fin 2) : DegM2 l 2 (YP2neg (K := K) a b) := by
  have h0 := degM2_emb_neg l 0 (PAm2 (K := K) a) (natDegree_PAm2 _)
  have h1 := degM2_emb_neg l 1 (PAm2 (K := K) b) (natDegree_PAm2 _)
  have := h0.mul h1
  unfold YP2neg
  fin_cases l <;> exact fun x y => (this x y).trans (by simp)

theorem degreeOf_P2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) (l : Fin 2) : (P2poly a b Q r c).degreeOf l ≤ 4 := by
  unfold P2poly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun y _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (YP2neg a b r x) (MvPolynomial.C (Q x y)))
  rw [MvPolynomial.degreeOf_C] at h1
  have h2 := degM_YP2neg (K := K) a b l r x
  have h3 := degM_YP2pos (K := K) a b l y c
  omega

theorem Ymat_zero2 (j : Fin E6t.rank) : Ymat (τ := E6t) (K := K) j 0 = 1 := by
  have : (yUnit E6t K j 0 : Module.End K (RootModule E6t K)) = 1 := yOp_zero j
  unfold Ymat
  rw [this, map_one]

/-- `P2poly` is nonzero when the `F_j`-commutator entry is, for `j ∈ {a, b}`. -/
theorem P2poly_ne_zero [Finite K] (hK : 5 ≤ Nat.card K) (a b j0 : Fin E6t.rank)
    (hj0 : j0 = a ∨ j0 = b) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K) (r c : Fin (nLab E6t))
    (h : (Q * Fmat E6t K j0 - Fmat E6t K j0 * Q) r c ≠ 0) :
    P2poly a b Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := y_conj_matrix_poly j0 Q r c
  have hRne : R ≠ 0 := by
    intro h0
    apply h; rw [← hR1, h0]; simp
  have hpoly : polySup E6t ≤ 2 := polySup_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  rcases hj0 with rfl | rfl
  · have := eval_P2poly j0 b Q r c ![w, 0]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_zero,
      Ymat_zero2, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)
  · have := eval_P2poly a j0 Q r c ![0, w]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_zero,
      Ymat_zero2, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)

end CFSG.LeanEval.Ore.TwistedE6Core
