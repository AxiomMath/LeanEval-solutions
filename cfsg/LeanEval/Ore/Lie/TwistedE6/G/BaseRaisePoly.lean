module

public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.F4.GaussH2Bounds
public import LeanEval.Ore.Lie.F4.GaussH2Poly
public import LeanEval.Ore.Lie.TwistedE6.G.BaseRaiseAvoid
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# ²E₆ base case, raise step: conjugation entries of a pair-node root element are polynomials
in `(w, θ w)` (E₆ adjoint module; two-variable analogue of ³D₄ `GaussTwX1Poly`)

For a pair `(a, b)` of commuting simple roots, the entry `(r, c)` of
`(X_a(u₀) X_b(u₁)) Q (X_a(-u₀) X_b(-u₁))` is `Q2poly a b Q r c` evaluated at `(u₀, u₁)`, of degree
`≤ 4` in each variable, nonzero as soon as the `E_a`- or `E_b`-commutator entry is.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.GaussAbstract
  CFSG.TauCetiBridge.BigCell Polynomial

/-- the adjoint `E₆` tag -/
abbrev E6t : Tag := TwistTag.E6.tag

variable {K : Type} [Field K]

/-- embed a one-variable polynomial in the `i`-th variable -/
def emb2 (i : Fin 2) (q : K[X]) : R2 K := q.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem eval_emb2 (u : Fin 2 → K) (i : Fin 2) (q : K[X]) :
    MvPolynomial.eval u (emb2 i q) = q.eval (u i) := by
  unfold emb2
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have h : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K :=
    RingHom.ext fun a => by simp
  rw [h]
  rfl

theorem degreeOf_emb2 (l i : Fin 2) (q : K[X]) :
    (emb2 i q).degreeOf l ≤ if l = i then q.natDegree else 0 := by
  classical
  unfold emb2
  rw [Polynomial.eval₂_eq_sum_range]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k hk => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
  by_cases h : l = i
  · subst h
    simp only [MvPolynomial.degreeOf_X, if_true, mul_one]
    have := Finset.mem_range.1 hk
    omega
  · simp [MvPolynomial.degreeOf_X, h]

/-- all entries of `M` have degree `≤ d` in the variable `l` -/
@[expose] def DegM2 (l : Fin 2) (d : ℕ) {n : Type*} (M : Matrix n n (R2 K)) : Prop :=
  ∀ a b, (M a b).degreeOf l ≤ d

theorem DegM2.mul {l : Fin 2} {d e : ℕ} {n : Type*} [Fintype n] {M N : Matrix n n (R2 K)}
    (hM : DegM2 l d M) (hN : DegM2 l e N) : DegM2 l (d + e) (M * N) := by
  intro a b
  rw [Matrix.mul_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hM a t) (hN t b))

/-- the `K[X]`-matrix of `x_j(X)` -/
def PXm2 (j : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K[X] :=
  (AxP E6t j).map (Polynomial.map (Int.castRingHom K))

theorem eval_PXm2 (j : Fin E6t.rank) (w : K) (a b : Fin (nLab E6t)) :
    (PXm2 j a b).eval w = Xmat (τ := E6t) (K := K) j w a b := by
  simp only [PXm2, Matrix.map_apply, Polynomial.eval_map, Xmat]
  rw [natMat_xUnit]

theorem natDegree_PXm2 (j : Fin E6t.rank) (a b : Fin (nLab E6t)) :
    (PXm2 (K := K) j a b).natDegree ≤ 2 :=
  (Polynomial.natDegree_map_le).trans (natDegree_AxP_le_two (by decide) j a b)

/-- the two-variable matrix of `x_a(X₀) x_b(X₁)` -/
def XP2pos (a b : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) (R2 K) :=
  ((PXm2 a).map (emb2 0)) * ((PXm2 b).map (emb2 1))

/-- the same with `Xᵢ ↦ -Xᵢ` -/
def XP2neg (a b : Fin E6t.rank) : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) (R2 K) :=
  ((PXm2 a).map fun q => emb2 0 (q.comp (-X))) * ((PXm2 b).map fun q => emb2 1 (q.comp (-X)))

/-- the conjugation polynomial -/
def Q2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) : R2 K :=
  ∑ x, ∑ y, XP2pos a b r x * MvPolynomial.C (Q x y) * XP2neg a b y c

theorem eval_embx_mat2 (u : Fin 2 → K) (i : Fin 2) (j : Fin E6t.rank) :
    (MvPolynomial.eval u).mapMatrix ((PXm2 (K := K) j).map (emb2 i)) = Xmat (τ := E6t) j (u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb2, eval_PXm2]

theorem eval_embx_mat2_neg (u : Fin 2 → K) (i : Fin 2) (j : Fin E6t.rank) :
    (MvPolynomial.eval u).mapMatrix ((PXm2 (K := K) j).map fun q => emb2 i (q.comp (-X))) =
      Xmat (τ := E6t) j (-u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb2, eval_PXm2]

theorem eval_XP2pos (a b : Fin E6t.rank) (u : Fin 2 → K) :
    (MvPolynomial.eval u).mapMatrix (XP2pos (K := K) a b) =
      Xmat (τ := E6t) a (u 0) * Xmat b (u 1) := by
  unfold XP2pos
  rw [map_mul, eval_embx_mat2, eval_embx_mat2]

theorem eval_XP2neg (a b : Fin E6t.rank) (u : Fin 2 → K) :
    (MvPolynomial.eval u).mapMatrix (XP2neg (K := K) a b) =
      Xmat (τ := E6t) a (-u 0) * Xmat b (-u 1) := by
  unfold XP2neg
  rw [map_mul, eval_embx_mat2_neg, eval_embx_mat2_neg]

theorem eval_Q2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) (u : Fin 2 → K) :
    MvPolynomial.eval u (Q2poly a b Q r c) =
      ((Xmat (τ := E6t) a (u 0) * Xmat b (u 1)) * Q * (Xmat a (-u 0) * Xmat b (-u 1))) r c := by
  rw [← eval_XP2pos, ← eval_XP2neg]
  simp only [Q2poly, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply, Finset.sum_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]

theorem degM2_emb (l i : Fin 2) (M : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K[X]) {d : ℕ}
    (h : ∀ a b, (M a b).natDegree ≤ d) : DegM2 l (if l = i then d else 0) (M.map (emb2 i)) := by
  intro a b
  refine (degreeOf_emb2 l i _).trans ?_
  by_cases hl : l = i
  · simp only [hl, if_true]; exact h a b
  · simp [hl]

theorem degM2_emb_neg (l i : Fin 2) (M : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K[X]) {d : ℕ}
    (h : ∀ a b, (M a b).natDegree ≤ d) :
    DegM2 l (if l = i then d else 0) (M.map fun q => emb2 i (q.comp (-X))) := by
  intro a b
  refine (degreeOf_emb2 l i _).trans ?_
  by_cases hl : l = i
  · simp only [hl, if_true]
    refine (Polynomial.natDegree_comp_le).trans ?_
    simpa using h a b
  · simp [hl]

theorem degM_XP2pos (a b : Fin E6t.rank) (l : Fin 2) : DegM2 l 2 (XP2pos (K := K) a b) := by
  have h0 := degM2_emb l 0 (PXm2 (K := K) a) (natDegree_PXm2 _)
  have h1 := degM2_emb l 1 (PXm2 (K := K) b) (natDegree_PXm2 _)
  have := h0.mul h1
  unfold XP2pos
  fin_cases l <;> exact fun x y => (this x y).trans (by simp)

theorem degM_XP2neg (a b : Fin E6t.rank) (l : Fin 2) : DegM2 l 2 (XP2neg (K := K) a b) := by
  have h0 := degM2_emb_neg l 0 (PXm2 (K := K) a) (natDegree_PXm2 _)
  have h1 := degM2_emb_neg l 1 (PXm2 (K := K) b) (natDegree_PXm2 _)
  have := h0.mul h1
  unfold XP2neg
  fin_cases l <;> exact fun x y => (this x y).trans (by simp)

theorem degreeOf_Q2poly (a b : Fin E6t.rank) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K)
    (r c : Fin (nLab E6t)) (l : Fin 2) : (Q2poly a b Q r c).degreeOf l ≤ 4 := by
  unfold Q2poly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun y _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (XP2pos a b r x) (MvPolynomial.C (Q x y)))
  rw [MvPolynomial.degreeOf_C] at h1
  have h2 := degM_XP2pos (K := K) a b l r x
  have h3 := degM_XP2neg (K := K) a b l y c
  omega

theorem Xmat_zero2 (j : Fin E6t.rank) : Xmat (τ := E6t) (K := K) j 0 = 1 := by
  have : (xUnit E6t K j 0 : Module.End K (RootModule E6t K)) = 1 := xOp_zero j
  unfold Xmat
  rw [this, map_one]

/-- `Q2poly` is nonzero when the `E_j`-commutator entry is, for `j ∈ {a, b}`. -/
theorem Q2poly_ne_zero [Finite K] (hK : 5 ≤ Nat.card K) (a b j0 : Fin E6t.rank)
    (hj0 : j0 = a ∨ j0 = b) (Q : Matrix (Fin (nLab E6t)) (Fin (nLab E6t)) K) (r c : Fin (nLab E6t))
    (h : (Emat E6t K j0 * Q - Q * Emat E6t K j0) r c ≠ 0) :
    Q2poly a b Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := x_conj_matrix_poly j0 Q r c
  have hRne : R ≠ 0 := by
    intro h0
    apply h; rw [← hR1, h0]; simp
  have hpoly : polySupX E6t ≤ 2 := polySupX_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  rcases hj0 with rfl | rfl
  · have := eval_Q2poly j0 b Q r c ![w, 0]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_zero,
      Xmat_zero2, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)
  · have := eval_Q2poly a j0 Q r c ![0, w]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, neg_zero,
      Xmat_zero2, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)

end CFSG.LeanEval.Ore.TwistedE6Core
