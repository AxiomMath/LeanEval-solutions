module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwBridge
public import LeanEval.Ore.Lie.GaussAbstract.Avoid2
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# ³D₄: the conjugation entries of the short-orbit root element `y_1(w)` are polynomials in
`(w, σw, σ²w)` (shared lemma for items I3(B) and I3(C)).

`yy 1 w = y_{α₁}(w) y_{α₃}(σ w) y_{α₄}(σ² w)` in the `D₄` root module.  For a matrix `Q`
the entry `(r, c)` of `Y(-w) Q Y(w)` is `P(w, σw, σ²w)` for a fixed `P ∈ K[X₀,X₁,X₂]` with
`deg_{X_i} P ≤ 4`; `P ≠ 0` as soon as `Q r c ≠ 0` or `(Q F_{α₁} - F_{α₁} Q) r c ≠ 0`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4 CFSG.LeanEval.Ore.Chev
  CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell Polynomial

variable {K : Type} [Field K]

/-- Polynomial ring over `K` in three variables. -/
abbrev R3 (K : Type) [Field K] := MvPolynomial (Fin 3) K

/-- embed a one-variable polynomial in the `i`-th variable -/
@[expose] def emb (i : Fin 3) (q : K[X]) : R3 K := q.eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem eval_emb (u : Fin 3 → K) (i : Fin 3) (q : K[X]) :
    MvPolynomial.eval u (emb i q) = q.eval (u i) := by
  unfold emb
  rw [Polynomial.hom_eval₂, MvPolynomial.eval_X]
  have h : (MvPolynomial.eval u).comp MvPolynomial.C = RingHom.id K :=
    RingHom.ext fun a => by simp
  rw [h]
  rfl

theorem degreeOf_emb (l i : Fin 3) (q : K[X]) :
    (emb i q).degreeOf l ≤ if l = i then q.natDegree else 0 := by
  classical
  unfold emb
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
@[expose] def DegM (l : Fin 3) (d : ℕ) {n : Type*} (M : Matrix n n (R3 K)) : Prop :=
  ∀ a b, (M a b).degreeOf l ≤ d

theorem DegM.mul {l : Fin 3} {d e : ℕ} {n : Type*} [Fintype n] {M N : Matrix n n (R3 K)}
    (hM : DegM l d M) (hN : DegM l e N) : DegM l (d + e) (M * N) := by
  intro a b
  rw [Matrix.mul_apply]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun t _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (Nat.add_le_add (hM a t) (hN t b))

/-- the `K[X]`-matrix of `y_j(X)` -/
@[expose] def PAm (j : Fin d4.rank) : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X] :=
  (Ay d4 j).map (Polynomial.map (Int.castRingHom K))

theorem eval_PAm (j : Fin d4.rank) (w : K) (a b : Fin (nLab d4)) :
    (PAm j a b).eval w = Ymat (K := K) j w a b := by
  simp only [PAm, Matrix.map_apply, Polynomial.eval_map, Ymat]
  rw [natMat_yUnit]

theorem natDegree_PAm (j : Fin d4.rank) (a b : Fin (nLab d4)) : (PAm (K := K) j a b).natDegree ≤ 2 :=
  (Polynomial.natDegree_map_le).trans (natDegree_Ay_le_two (by decide) j a b)

/-- the three-variable matrix of `y_{α₁}(X₀) y_{α₃}(X₁) y_{α₄}(X₂)` -/
@[expose] def YPpos : Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K) :=
  ((PAm (nd 0)).map (emb 0)) * ((PAm (nd 1)).map (emb 1)) * ((PAm (nd 3)).map (emb 2))

/-- the same with `Xᵢ ↦ -Xᵢ` -/
@[expose] def YPneg : Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K) :=
  ((PAm (nd 0)).map fun q => emb 0 (q.comp (-X))) * ((PAm (nd 1)).map fun q => emb 1 (q.comp (-X))) *
    ((PAm (nd 3)).map fun q => emb 2 (q.comp (-X)))

/-- the conjugation polynomial -/
@[expose] def Ppoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4)) : R3 K :=
  ∑ a, ∑ b, YPneg r a * MvPolynomial.C (Q a b) * YPpos b c

theorem eval_emb_mat (u : Fin 3 → K) (i : Fin 3) (j : Fin d4.rank) :
    (MvPolynomial.eval u).mapMatrix ((PAm (K := K) j).map (emb i)) = Ymat j (u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb, eval_PAm]

theorem eval_emb_mat_neg (u : Fin 3 → K) (i : Fin 3) (j : Fin d4.rank) :
    (MvPolynomial.eval u).mapMatrix ((PAm (K := K) j).map fun q => emb i (q.comp (-X))) =
      Ymat j (-u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb, eval_PAm]

theorem eval_YPpos (u : Fin 3 → K) :
    (MvPolynomial.eval u).mapMatrix (YPpos (K := K)) =
      Ymat (nd 0) (u 0) * Ymat (nd 1) (u 1) * Ymat (nd 3) (u 2) := by
  unfold YPpos
  rw [map_mul, map_mul, eval_emb_mat, eval_emb_mat, eval_emb_mat]

theorem eval_YPneg (u : Fin 3 → K) :
    (MvPolynomial.eval u).mapMatrix (YPneg (K := K)) =
      Ymat (nd 0) (-u 0) * Ymat (nd 1) (-u 1) * Ymat (nd 3) (-u 2) := by
  unfold YPneg
  rw [map_mul, map_mul, eval_emb_mat_neg, eval_emb_mat_neg, eval_emb_mat_neg]

theorem eval_Ppoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (u : Fin 3 → K) :
    MvPolynomial.eval u (Ppoly Q r c) =
      ((Ymat (nd 0) (-u 0) * Ymat (nd 1) (-u 1) * Ymat (nd 3) (-u 2)) * Q *
        (Ymat (nd 0) (u 0) * Ymat (nd 1) (u 1) * Ymat (nd 3) (u 2))) r c := by
  rw [← eval_YPpos, ← eval_YPneg]
  simp only [Ppoly, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply, Finset.sum_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]

theorem degM_emb (l i : Fin 3) (M : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]) {d : ℕ}
    (h : ∀ a b, (M a b).natDegree ≤ d) : DegM l (if l = i then d else 0) (M.map (emb i)) := by
  intro a b
  refine (degreeOf_emb l i _).trans ?_
  by_cases hl : l = i
  · simp only [hl, if_true]; exact h a b
  · simp [hl]

theorem degM_emb_neg (l i : Fin 3) (M : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X]) {d : ℕ}
    (h : ∀ a b, (M a b).natDegree ≤ d) :
    DegM l (if l = i then d else 0) (M.map fun q => emb i (q.comp (-X))) := by
  intro a b
  refine (degreeOf_emb l i _).trans ?_
  by_cases hl : l = i
  · simp only [hl, if_true]
    refine (Polynomial.natDegree_comp_le).trans ?_
    simpa using h a b
  · simp [hl]

theorem degM_YPpos (l : Fin 3) : DegM l 2 (YPpos (K := K)) := by
  have h0 := degM_emb l 0 (PAm (K := K) (nd 0)) (natDegree_PAm _)
  have h1 := degM_emb l 1 (PAm (K := K) (nd 1)) (natDegree_PAm _)
  have h2 := degM_emb l 2 (PAm (K := K) (nd 3)) (natDegree_PAm _)
  have := (h0.mul h1).mul h2
  unfold YPpos
  fin_cases l <;> exact fun a b => (this a b).trans (by simp)

theorem degM_YPneg (l : Fin 3) : DegM l 2 (YPneg (K := K)) := by
  have h0 := degM_emb_neg l 0 (PAm (K := K) (nd 0)) (natDegree_PAm _)
  have h1 := degM_emb_neg l 1 (PAm (K := K) (nd 1)) (natDegree_PAm _)
  have h2 := degM_emb_neg l 2 (PAm (K := K) (nd 3)) (natDegree_PAm _)
  have := (h0.mul h1).mul h2
  unfold YPneg
  fin_cases l <;> exact fun a b => (this a b).trans (by simp)

theorem degreeOf_Ppoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (l : Fin 3) : (Ppoly Q r c).degreeOf l ≤ 4 := by
  unfold Ppoly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (YPneg r a) (MvPolynomial.C (Q a b)))
  rw [MvPolynomial.degreeOf_C] at h1
  have h2 := degM_YPneg (K := K) l r a
  have h3 := degM_YPpos (K := K) l b c
  omega

theorem Ymat_zero (j : Fin d4.rank) : Ymat (K := K) j 0 = 1 := by
  have : (yUnit d4 K j 0 : Module.End K (RootModule d4 K)) = 1 := yOp_zero j
  unfold Ymat
  rw [this, map_one]

theorem Ppoly_ne_zero [Finite K] (hK : 5 ≤ Nat.card K)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Q * Fmat d4 K (nd 0) - Fmat d4 K (nd 0) * Q) r c ≠ 0) :
    Ppoly Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := y_conj_matrix_poly (nd 0) Q r c
  have hRne : R ≠ 0 := by
    intro h0
    rcases h with h | h
    · apply h; rw [← hR0, h0]; simp
    · apply h; rw [← hR1, h0]; simp
  have hpoly : polySup d4 ≤ 2 := polySup_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  have := eval_Ppoly Q r c ![w, 0, 0]
  rw [h0, map_zero] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_zero, Ymat_zero,
    Matrix.mul_one, Matrix.one_mul] at this
  exact hRw ((hReval w).symm.trans this.symm)

open CFSG.LieType.Steinberg.Adjoint in
theorem yy_one_end {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c) (b : K) :
    (((yy hσ ⟨1, by decide⟩ (b : Apar σ ⟨1, by decide⟩) : twistedGroup σ) : adjointGroup d4 K) :
      ModGL d4 K) = yUnit d4 K (nd 0) b * yUnit d4 K (nd 1) (σ b) * yUnit d4 K (nd 3) (σ (σ b)) := by
  change ((slShort σ hσ (vSL b) : twistedGroup σ) : adjointGroup d4 K).1 = _
  have h := congrArg (fun g : adjointGroup d4 K => (g : ModGL d4 K)) (slShort_lower hσ b)
  refine h.trans ?_
  simp only [xOuter, neg_smul, one_smul, Subgroup.coe_mul, xPar_neg_simple,
    RootOperatorFamily.coe_eltElement, RootOperatorFamily.eltUnit_neg_simple]

theorem Ppoly_point_of_spec [Finite K] (hK : 5 ≤ Nat.card K) (j : Fin d4.rank)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Q * Fmat d4 K j - Fmat d4 K j * Q) r c ≠ 0)
    (u : K → Fin 3 → K)
    (hspec : ∀ w : K, ((Ymat (nd 0) (-u w 0) * Ymat (nd 1) (-u w 1) * Ymat (nd 3) (-u w 2)) * Q *
        (Ymat (nd 0) (u w 0) * Ymat (nd 1) (u w 1) * Ymat (nd 3) (u w 2))) r c =
      (Ymat j (-w) * Q * Ymat j w) r c) :
    ∃ v : Fin 3 → K, MvPolynomial.eval v (Ppoly Q r c) ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := y_conj_matrix_poly j Q r c
  have hRne : R ≠ 0 := by
    intro h0
    rcases h with h | h
    · apply h; rw [← hR0, h0]; simp
    · apply h; rw [← hR1, h0]; simp
  have hpoly : polySup d4 ≤ 2 := polySup_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  refine ⟨u w, fun h0 => hRw ?_⟩
  have := eval_Ppoly Q r c (u w)
  rw [h0, hspec w, hReval w] at this
  exact this.symm

theorem Ppoly_ne_zero_of_spec [Finite K] (hK : 5 ≤ Nat.card K) (j : Fin d4.rank)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Q * Fmat d4 K j - Fmat d4 K j * Q) r c ≠ 0)
    (u : K → Fin 3 → K)
    (hspec : ∀ w : K, ((Ymat (nd 0) (-u w 0) * Ymat (nd 1) (-u w 1) * Ymat (nd 3) (-u w 2)) * Q *
        (Ymat (nd 0) (u w 0) * Ymat (nd 1) (u w 1) * Ymat (nd 3) (u w 2))) r c =
      (Ymat j (-w) * Q * Ymat j w) r c) :
    Ppoly Q r c ≠ 0 := by
  obtain ⟨v, hv⟩ := Ppoly_point_of_spec hK j Q r c h u hspec
  intro h0
  rw [h0, map_zero] at hv
  exact hv rfl

/-- `Ppoly_ne_zero` for the `i`-th factor (`i = 0,1,2` ↔ `α₁, α₃, α₄`). -/
theorem Ppoly_ne_zero_gen [Finite K] (hK : 5 ≤ Nat.card K) (i : Fin 3)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Q * Fmat d4 K (![nd 0, nd 1, nd 3] i) -
      Fmat d4 K (![nd 0, nd 1, nd 3] i) * Q) r c ≠ 0) :
    Ppoly Q r c ≠ 0 := by
  fin_cases i
  · refine Ppoly_ne_zero_of_spec hK (nd 0) Q r c h (fun w => ![w, 0, 0]) fun w => ?_
    simp [Ymat_zero]
  · refine Ppoly_ne_zero_of_spec hK (nd 1) Q r c h (fun w => ![0, w, 0]) fun w => ?_
    simp [Ymat_zero]
  · refine Ppoly_ne_zero_of_spec hK (nd 3) Q r c h (fun w => ![0, 0, w]) fun w => ?_
    simp [Ymat_zero]

theorem Ppoly_point_gen [Finite K] (hK : 5 ≤ Nat.card K) (i : Fin 3)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Q * Fmat d4 K (![nd 0, nd 1, nd 3] i) -
      Fmat d4 K (![nd 0, nd 1, nd 3] i) * Q) r c ≠ 0) :
    ∃ v : Fin 3 → K, MvPolynomial.eval v (Ppoly Q r c) ≠ 0 := by
  fin_cases i
  · exact Ppoly_point_of_spec hK (nd 0) Q r c h (fun w => ![w, 0, 0]) fun w => by
      simp [Ymat_zero]
  · exact Ppoly_point_of_spec hK (nd 1) Q r c h (fun w => ![0, w, 0]) fun w => by
      simp [Ymat_zero]
  · exact Ppoly_point_of_spec hK (nd 3) Q r c h (fun w => ![0, 0, w]) fun w => by
      simp [Ymat_zero]

/-- The sharper polynomial for the row `r`, using that row `h_{α₂}` of `Y(-w)` is a unit row. -/
def Rpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4)) : R3 K :=
  ∑ b, MvPolynomial.C (Q r b) * YPpos b c

theorem eval_Rpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (u : Fin 3 → K) :
    MvPolynomial.eval u (Rpoly Q r c) =
      (Q * (Ymat (nd 0) (u 0) * Ymat (nd 1) (u 1) * Ymat (nd 3) (u 2))) r c := by
  have h := eval_YPpos (K := K) u
  generalize (Ymat (nd 0) (u 0) * Ymat (nd 1) (u 1) * Ymat (nd 3) (u 2)) = Y at h ⊢
  simp only [Rpoly, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrFun (congrFun h b) c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at this
  rw [this]

theorem Ymat_row_h {i j : Fin d4.rank} (hij : i ≠ j) (w : K) (a : Fin (nLab d4)) :
    Ymat (K := K) j w (idxH i) a = if a = idxH i then 1 else 0 := by
  rw [← eval_PAm]
  have := Ay_row_h hij a
  simp only [PAm, Matrix.map_apply, this]
  split_ifs <;> simp

theorem row_mul_unit {M N : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K} {r : Fin (nLab d4)}
    (hM : ∀ a, M r a = if a = r then 1 else 0) (a : Fin (nLab d4)) : (M * N) r a = N r a := by
  simp [Matrix.mul_apply, hM]

theorem triple_row (x y z : K) (a : Fin (nLab d4)) :
    (Ymat (nd 0) x * Ymat (nd 1) y * Ymat (nd 3) z) (idxH (nd 2)) a =
      if a = idxH (nd 2) then 1 else 0 := by
  have h0 : ∀ a, Ymat (K := K) (nd 0) x (idxH (nd 2)) a = if a = idxH (nd 2) then 1 else 0 :=
    fun a => Ymat_row_h (by decide) x a
  have h1 : ∀ a, Ymat (K := K) (nd 1) y (idxH (nd 2)) a = if a = idxH (nd 2) then 1 else 0 :=
    fun a => Ymat_row_h (by decide) y a
  have h3 : ∀ a, Ymat (K := K) (nd 3) z (idxH (nd 2)) a = if a = idxH (nd 2) then 1 else 0 :=
    fun a => Ymat_row_h (by decide) z a
  have h01 : ∀ a, (Ymat (K := K) (nd 0) x * Ymat (nd 1) y) (idxH (nd 2)) a =
      if a = idxH (nd 2) then 1 else 0 := fun a => by rw [row_mul_unit h0, h1]
  rw [row_mul_unit h01, h3]

theorem eval_Rpoly_eq (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (c : Fin (nLab d4))
    (u : Fin 3 → K) :
    MvPolynomial.eval u (Rpoly Q (idxH (nd 2)) c) = MvPolynomial.eval u (Ppoly Q (idxH (nd 2)) c) := by
  rw [eval_Rpoly, eval_Ppoly]
  have h : ∀ b, ((Ymat (nd 0) (-u 0) * Ymat (nd 1) (-u 1) * Ymat (nd 3) (-u 2)) * Q) (idxH (nd 2)) b =
      Q (idxH (nd 2)) b := fun b => row_mul_unit (fun a => triple_row _ _ _ a) b
  simp only [Matrix.mul_apply] at h ⊢
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [h]

theorem degreeOf_Rpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (l : Fin 3) : (Rpoly Q r c).degreeOf l ≤ 2 := by
  unfold Rpoly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C]
  have := degM_YPpos (K := K) l b c
  omega

theorem Rpoly_ne_zero_gen [Finite K] (hK : 5 ≤ Nat.card K) (i : Fin 3)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (c : Fin (nLab d4))
    (h : Q (idxH (nd 2)) c ≠ 0 ∨ (Q * Fmat d4 K (![nd 0, nd 1, nd 3] i) -
      Fmat d4 K (![nd 0, nd 1, nd 3] i) * Q) (idxH (nd 2)) c ≠ 0) :
    Rpoly Q (idxH (nd 2)) c ≠ 0 := by
  obtain ⟨v, hv⟩ := Ppoly_point_gen hK i Q (idxH (nd 2)) c h
  intro h0
  rw [← eval_Rpoly_eq, h0, map_zero] at hv
  exact hv rfl

/-- A nonzero polynomial of small degree has only few bad Frobenius-twisted points. -/
theorem bad_set_Ppoly_d [Finite K] {σ : K →+* K} (q d : ℕ) (hq : 1 < q) (hdq : d < q)
    (hFr : ∀ c, σ c = c ^ q)
    (P : R3 K) (hP : P ≠ 0) (hdeg : ∀ l, P.degreeOf l ≤ d) :
    ∃ B : Finset K, B.card ≤ d * (1 + q + q ^ 2) ∧
      ∀ w ∉ B, MvPolynomial.eval ![w, σ w, σ (σ w)] P ≠ 0 := by
  classical
  have hPf : frobSubst q 3 P ≠ 0 :=
    frobSubst_ne_zero q 3 hq P hP (fun i => lt_of_le_of_lt (hdeg i) hdq)
  refine ⟨(frobSubst q 3 P).roots.toFinset, ?_, fun w hw => ?_⟩
  · refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    refine (natDegree_frobSubst_le q 3 P).trans ?_
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    have h0 := hdeg 0; have h1 := hdeg 1; have h2 := hdeg 2
    nlinarith [Nat.mul_le_mul_right 1 h0, Nat.mul_le_mul_right q h1, Nat.mul_le_mul_right (q ^ 2) h2]
  · have hne : (frobSubst q 3 P).eval w ≠ 0 := fun e =>
      hw (Multiset.mem_toFinset.2 ((mem_roots hPf).2 e))
    rw [eval_frobSubst] at hne
    have e : (![w, σ w, σ (σ w)] : Fin 3 → K) = fun i : Fin 3 => w ^ q ^ (i : ℕ) := by
      funext i
      fin_cases i
      · simp
      · simp [hFr]
      · simp [hFr, ← pow_mul, sq]
    rw [e]
    exact hne

theorem bad_set_Ppoly [Finite K] {σ : K →+* K} (q : ℕ) (hq : 5 ≤ q) (hFr : ∀ c, σ c = c ^ q)
    (P : R3 K) (hP : P ≠ 0) (hdeg : ∀ l, P.degreeOf l ≤ 4) :
    ∃ B : Finset K, B.card ≤ 4 * (1 + q + q ^ 2) ∧
      ∀ w ∉ B, MvPolynomial.eval ![w, σ w, σ (σ w)] P ≠ 0 :=
  bad_set_Ppoly_d q 4 (by omega) (by omega) hFr P hP hdeg

/-- The module matrix of `y_1(-w) U y_1(w)` in terms of the three-variable polynomial. -/
theorem natMat_conj_y1 {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c) (U : twistedGroup σ) (w : K) :
    natMat d4 K ((((yy hσ ⟨1, by decide⟩ (-w : K) * U * yy hσ ⟨1, by decide⟩ (w : K) :
        twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) =
      Ymat (nd 0) (-w) * Ymat (nd 1) (-σ w) * Ymat (nd 3) (-σ (σ w)) *
        natMat d4 K (((U : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) *
        (Ymat (nd 0) w * Ymat (nd 1) (σ w) * Ymat (nd 3) (σ (σ w))) := by
  have e1 := yy_one_end hσ (-w)
  have e2 := yy_one_end hσ w
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  have h1 : ((((yy hσ ⟨1, by decide⟩ (-w : K) : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) =
      (yUnit d4 K (nd 0) (-w) : Module.End K (RootModule d4 K)) *
      (yUnit d4 K (nd 1) (-σ w) : Module.End K (RootModule d4 K)) *
      (yUnit d4 K (nd 3) (-σ (σ w)) : Module.End K (RootModule d4 K)) := by
    rw [e1, map_neg, map_neg]; rfl
  have h2 : ((((yy hσ ⟨1, by decide⟩ (w : K) : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) =
      (yUnit d4 K (nd 0) w : Module.End K (RootModule d4 K)) *
      (yUnit d4 K (nd 1) (σ w) : Module.End K (RootModule d4 K)) *
      (yUnit d4 K (nd 3) (σ (σ w)) : Module.End K (RootModule d4 K)) := by
    rw [e2]; rfl
  rw [h1, h2]
  simp only [map_mul]
  rfl

end CFSG.LeanEval.Ore.TrialityD4Core
