module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwY1Poly

/-!
# ³D₄: the conjugation entries of the short-orbit root element `x_1(w)` are polynomials in
`(w, σw, σ²w)` (x-analogue of `GaussTwY1Poly`, for items I3(B) and I3(C)).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell Polynomial

variable {K : Type} [Field K]

/-- the `K[X]`-matrix of `x_j(X)` -/
@[expose] def PXm (j : Fin d4.rank) : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K[X] :=
  (AxP d4 j).map (Polynomial.map (Int.castRingHom K))

theorem eval_PXm (j : Fin d4.rank) (w : K) (a b : Fin (nLab d4)) :
    (PXm j a b).eval w = Xmat (K := K) j w a b := by
  simp only [PXm, Matrix.map_apply, Polynomial.eval_map, Xmat]
  rw [natMat_xUnit]

theorem natDegree_PXm (j : Fin d4.rank) (a b : Fin (nLab d4)) : (PXm (K := K) j a b).natDegree ≤ 2 :=
  (Polynomial.natDegree_map_le).trans (natDegree_AxP_le_two (by decide) j a b)

/-- the three-variable matrix of `x_{α₁}(X₀) x_{α₃}(X₁) x_{α₄}(X₂)` -/
@[expose] def XPpos : Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K) :=
  ((PXm (nd 0)).map (emb 0)) * ((PXm (nd 1)).map (emb 1)) * ((PXm (nd 3)).map (emb 2))

/-- the same with `Xᵢ ↦ -Xᵢ` -/
@[expose] def XPneg : Matrix (Fin (nLab d4)) (Fin (nLab d4)) (R3 K) :=
  ((PXm (nd 0)).map fun q => emb 0 (q.comp (-X))) * ((PXm (nd 1)).map fun q => emb 1 (q.comp (-X))) *
    ((PXm (nd 3)).map fun q => emb 2 (q.comp (-X)))

/-- the conjugation polynomial -/
@[expose] def Qpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4)) : R3 K :=
  ∑ a, ∑ b, XPpos r a * MvPolynomial.C (Q a b) * XPneg b c

theorem eval_embx_mat (u : Fin 3 → K) (i : Fin 3) (j : Fin d4.rank) :
    (MvPolynomial.eval u).mapMatrix ((PXm (K := K) j).map (emb i)) = Xmat j (u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb, eval_PXm]

theorem eval_embx_mat_neg (u : Fin 3 → K) (i : Fin 3) (j : Fin d4.rank) :
    (MvPolynomial.eval u).mapMatrix ((PXm (K := K) j).map fun q => emb i (q.comp (-X))) =
      Xmat j (-u i) := by
  ext a b
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, eval_emb, eval_PXm]

theorem eval_XPpos (u : Fin 3 → K) :
    (MvPolynomial.eval u).mapMatrix (XPpos (K := K)) =
      Xmat (nd 0) (u 0) * Xmat (nd 1) (u 1) * Xmat (nd 3) (u 2) := by
  unfold XPpos
  rw [map_mul, map_mul, eval_embx_mat, eval_embx_mat, eval_embx_mat]

theorem eval_XPneg (u : Fin 3 → K) :
    (MvPolynomial.eval u).mapMatrix (XPneg (K := K)) =
      Xmat (nd 0) (-u 0) * Xmat (nd 1) (-u 1) * Xmat (nd 3) (-u 2) := by
  unfold XPneg
  rw [map_mul, map_mul, eval_embx_mat_neg, eval_embx_mat_neg, eval_embx_mat_neg]

theorem eval_Qpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (u : Fin 3 → K) :
    MvPolynomial.eval u (Qpoly Q r c) =
      ((Xmat (nd 0) (u 0) * Xmat (nd 1) (u 1) * Xmat (nd 3) (u 2)) * Q *
        (Xmat (nd 0) (-u 0) * Xmat (nd 1) (-u 1) * Xmat (nd 3) (-u 2))) r c := by
  rw [← eval_XPpos, ← eval_XPneg]
  simp only [Qpoly, map_sum, map_mul, MvPolynomial.eval_C, Matrix.mul_apply, Finset.sum_mul,
    RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [Finset.sum_comm]

theorem degM_XPpos (l : Fin 3) : DegM l 2 (XPpos (K := K)) := by
  have h0 := degM_emb l 0 (PXm (K := K) (nd 0)) (natDegree_PXm _)
  have h1 := degM_emb l 1 (PXm (K := K) (nd 1)) (natDegree_PXm _)
  have h2 := degM_emb l 2 (PXm (K := K) (nd 3)) (natDegree_PXm _)
  have := (h0.mul h1).mul h2
  unfold XPpos
  fin_cases l <;> exact fun a b => (this a b).trans (by simp)

theorem degM_XPneg (l : Fin 3) : DegM l 2 (XPneg (K := K)) := by
  have h0 := degM_emb_neg l 0 (PXm (K := K) (nd 0)) (natDegree_PXm _)
  have h1 := degM_emb_neg l 1 (PXm (K := K) (nd 1)) (natDegree_PXm _)
  have h2 := degM_emb_neg l 2 (PXm (K := K) (nd 3)) (natDegree_PXm _)
  have := (h0.mul h1).mul h2
  unfold XPneg
  fin_cases l <;> exact fun a b => (this a b).trans (by simp)

theorem degreeOf_Qpoly (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (l : Fin 3) : (Qpoly Q r c).degreeOf l ≤ 4 := by
  unfold Qpoly
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun a _ => ?_)
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun b _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have h1 := (MvPolynomial.degreeOf_mul_le l (XPpos r a) (MvPolynomial.C (Q a b)))
  rw [MvPolynomial.degreeOf_C] at h1
  have h2 := degM_XPpos (K := K) l r a
  have h3 := degM_XPneg (K := K) l b c
  omega

theorem Xmat_zero (j : Fin d4.rank) : Xmat (K := K) j 0 = 1 := by
  have : (xUnit d4 K j 0 : Module.End K (RootModule d4 K)) = 1 := xOp_zero j
  unfold Xmat
  rw [this, map_one]

theorem Qpoly_ne_zero [Finite K] (hK : 5 ≤ Nat.card K)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Emat d4 K (nd 0) * Q - Q * Emat d4 K (nd 0)) r c ≠ 0) :
    Qpoly Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := x_conj_matrix_poly (nd 0) Q r c
  have hRne : R ≠ 0 := by
    intro h0
    rcases h with h | h
    · apply h; rw [← hR0, h0]; simp
    · apply h; rw [← hR1, h0]; simp
  have hpoly : polySupX d4 ≤ 2 := polySupX_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  have := eval_Qpoly Q r c ![w, 0, 0]
  rw [h0, map_zero] at this
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, neg_zero, Xmat_zero, Matrix.mul_one, Matrix.one_mul] at this
  exact hRw ((hReval w).symm.trans this.symm)

theorem Qpoly_ne_zero_of_spec [Finite K] (hK : 5 ≤ Nat.card K) (j : Fin d4.rank)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Emat d4 K j * Q - Q * Emat d4 K j) r c ≠ 0)
    (u : K → Fin 3 → K)
    (hspec : ∀ w : K, ((Xmat (nd 0) (u w 0) * Xmat (nd 1) (u w 1) * Xmat (nd 3) (u w 2)) * Q *
        (Xmat (nd 0) (-u w 0) * Xmat (nd 1) (-u w 1) * Xmat (nd 3) (-u w 2))) r c =
      (Xmat j w * Q * Xmat j (-w)) r c) :
    Qpoly Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := x_conj_matrix_poly j Q r c
  have hRne : R ≠ 0 := by
    intro h0
    rcases h with h | h
    · apply h; rw [← hR0, h0]; simp
    · apply h; rw [← hR1, h0]; simp
  have hpoly : polySupX d4 ≤ 2 := polySupX_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  have := eval_Qpoly Q r c (u w)
  rw [h0, map_zero, hspec w, hReval w] at this
  exact hRw this.symm

/-- `Qpoly_ne_zero` for the `i`-th factor (`i = 0,1,2` ↔ `α₁, α₃, α₄`). -/
theorem Qpoly_ne_zero_gen [Finite K] (hK : 5 ≤ Nat.card K) (i : Fin 3)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : Q r c ≠ 0 ∨ (Emat d4 K (![nd 0, nd 1, nd 3] i) * Q -
      Q * Emat d4 K (![nd 0, nd 1, nd 3] i)) r c ≠ 0) :
    Qpoly Q r c ≠ 0 := by
  fin_cases i
  · refine Qpoly_ne_zero_of_spec hK (nd 0) Q r c h (fun w => ![w, 0, 0]) fun w => ?_
    simp [Xmat_zero]
  · refine Qpoly_ne_zero_of_spec hK (nd 1) Q r c h (fun w => ![0, w, 0]) fun w => ?_
    simp [Xmat_zero]
  · refine Qpoly_ne_zero_of_spec hK (nd 3) Q r c h (fun w => ![0, 0, w]) fun w => ?_
    simp [Xmat_zero]

/-- The module matrix of `x_1(w) U x_1(-w)` in terms of the three-variable polynomial. -/
theorem natMat_conj_x1 {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c) (U : twistedGroup σ) (w : K) :
    natMat d4 K ((((xx hσ ⟨1, by decide⟩ (w : K) * U * xx hσ ⟨1, by decide⟩ (-w : K) :
        twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) =
      (Xmat (nd 0) w * Xmat (nd 1) (σ w) * Xmat (nd 3) (σ (σ w))) *
        natMat d4 K (((U : adjointGroup d4 K) : ModGL d4 K) : Module.End K (RootModule d4 K)) *
        (Xmat (nd 0) (-w) * Xmat (nd 1) (-σ w) * Xmat (nd 3) (-σ (σ w))) := by
  have e1 := xx_one_end hσ w
  have e2 := xx_one_end hσ (-w)
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  have h1 : ((((xx hσ ⟨1, by decide⟩ (w : K) : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) =
      (xUnit d4 K (nd 0) w : Module.End K (RootModule d4 K)) *
      (xUnit d4 K (nd 1) (σ w) : Module.End K (RootModule d4 K)) *
      (xUnit d4 K (nd 3) (σ (σ w)) : Module.End K (RootModule d4 K)) := by
    rw [e1]; rfl
  have h2 : ((((xx hσ ⟨1, by decide⟩ (-w : K) : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
      Module.End K (RootModule d4 K)) =
      (xUnit d4 K (nd 0) (-w) : Module.End K (RootModule d4 K)) *
      (xUnit d4 K (nd 1) (-σ w) : Module.End K (RootModule d4 K)) *
      (xUnit d4 K (nd 3) (-σ (σ w)) : Module.End K (RootModule d4 K)) := by
    rw [e2, map_neg, map_neg]; rfl
  rw [h1, h2]
  simp only [map_mul]
  rfl

end CFSG.LeanEval.Ore.TrialityD4Core
