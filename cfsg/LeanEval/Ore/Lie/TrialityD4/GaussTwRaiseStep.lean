module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwTM
public import LeanEval.Ore.Lie.TrialityD4.GaussTwDeg3
public import LeanEval.Ore.Lie.TrialityD4.GaussTwX1Poly
public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.F4.GaussH2Poly

/-!
# ³D₄ item I3(B): one `x_j(w)`-conjugation destroys the leading level of `V ∈ U⁻`

Mirror of `lowerU_step` / `raiseV_step` of the untwisted H2′ (`GaussH2Base`), for the twisted
group: for the long root `j = 0` the element `xx 0 w` is a single `D₄` root element
(`w ∈ F_q`); for `j = 1` it is `x_{α₁}(w) x_{α₃}(σw) x_{α₄}(σ²w)`, and the conjugation entry is a
three-variable polynomial (`GaussTwX1Poly`) which is avoided by a Frobenius-twisted bad set.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.LeanEval.Ore.Chev CFSG.LeanEval.Ore.GaussAbstract CFSG.TauCetiBridge.BigCell Polynomial

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

/-- `Qpoly Q r c` is a nonzero polynomial when the linear-in-`w` data for any of the three
orbit elements `α₁, α₃, α₄` is nonzero. -/
theorem Qpoly_ne_zero_orbit [Finite K] (hK : 5 ≤ Nat.card K) (j0 : Fin d4.rank)
    (hj0 : j0 = nd 0 ∨ j0 = nd 1 ∨ j0 = nd 3)
    (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K) (r c : Fin (nLab d4))
    (h : (Emat d4 K j0 * Q - Q * Emat d4 K j0) r c ≠ 0) :
    Qpoly Q r c ≠ 0 := by
  classical
  obtain ⟨R, hRdeg, hReval, hR0, hR1⟩ := x_conj_matrix_poly j0 Q r c
  have hRne : R ≠ 0 := by
    intro h0
    apply h; rw [← hR1, h0]; simp
  have hpoly : polySupX d4 ≤ 2 := polySupX_le_two (by decide)
  obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset R.roots.toFinset (by
    refine lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans ((card_roots' R).trans hRdeg)) ?_
    omega)
  have hRw : R.eval w ≠ 0 := fun e => hw (Multiset.mem_toFinset.2 ((mem_roots hRne).2 e))
  intro h0
  rcases hj0 with rfl | rfl | rfl
  · have := eval_Qpoly Q r c ![w, 0, 0]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, Xmat_zero, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)
  · have := eval_Qpoly Q r c ![0, w, 0]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, Xmat_zero, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)
  · have := eval_Qpoly Q r c ![0, 0, w]
    rw [h0, map_zero] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, neg_zero, Xmat_zero, Matrix.mul_one, Matrix.one_mul] at this
    exact hRw ((hReval w).symm.trans this.symm)

theorem Xmat_mul_neg (j : Fin d4.rank) (w : K) : Xmat (K := K) j w * Xmat j (-w) = 1 := by
  simp only [Xmat]
  rw [← map_mul, ← Units.val_mul, ← xUnit_add, add_neg_cancel, xUnit_zero]
  simp

theorem tM_xx_zero (b : Apar σ ⟨0, by decide⟩) :
    tM (xx hσ ⟨0, by decide⟩ b) = Xmat (nd 2) (Apar.toK σ ⟨0, by decide⟩ b) := by
  have h := xx_zero_end hσ b
  unfold tM
  rw [h]; rfl

theorem tM_conj_xx_zero (V : twistedGroup σ) (b : Apar σ ⟨0, by decide⟩) :
    tM (xx hσ ⟨0, by decide⟩ b * V * xx hσ ⟨0, by decide⟩ (-b)) - 1 =
      Xmat (nd 2) (Apar.toK σ ⟨0, by decide⟩ b) * (tM V - 1) *
        Xmat (nd 2) (-(Apar.toK σ ⟨0, by decide⟩ b)) := by
  have e1 := tM_xx_zero hσ b
  have e2 := tM_xx_zero hσ (-b)
  have hneg : Apar.toK σ ⟨0, by decide⟩ (-b) = -(Apar.toK σ ⟨0, by decide⟩ b) := rfl
  rw [hneg] at e2
  rw [tM_mul, tM_mul, e1, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Xmat_mul_neg]

theorem tM_conj_xx_one (V : twistedGroup σ) (w : K) :
    tM (xx hσ ⟨1, by decide⟩ w * V * xx hσ ⟨1, by decide⟩ (-w)) - 1 =
      (Xmat (nd 0) w * Xmat (nd 1) (σ w) * Xmat (nd 3) (σ (σ w))) * (tM V - 1) *
        (Xmat (nd 0) (-w) * Xmat (nd 1) (-σ w) * Xmat (nd 3) (-σ (σ w))) := by
  have h := natMat_conj_x1 hσ V w
  have h1 := natMat_conj_x1 hσ 1 w
  have hone : xx hσ ⟨1, by decide⟩ w * (1 : twistedGroup σ) * xx hσ ⟨1, by decide⟩ (-w) = 1 := by
    have h0 : (w + -w : Apar σ ⟨1, by decide⟩) = 0 := add_neg_cancel w
    calc xx hσ ⟨1, by decide⟩ w * (1 : twistedGroup σ) * xx hσ ⟨1, by decide⟩ (-w)
        = xx hσ ⟨1, by decide⟩ w * xx hσ ⟨1, by decide⟩ (-w) := by rw [mul_one]
      _ = xx hσ ⟨1, by decide⟩ (w + -w) := (xx_add hσ ⟨1, by decide⟩ w (-w)).symm
      _ = xx hσ ⟨1, by decide⟩ 0 := congrArg _ h0
      _ = 1 := xx_zero hσ _
  rw [hone] at h1
  have h1' : (Xmat (nd 0) w * Xmat (nd 1) (σ w) * Xmat (nd 3) (σ (σ w))) *
      (Xmat (nd 0) (-w) * Xmat (nd 1) (-σ w) * Xmat (nd 3) (-σ (σ w))) = 1 := by
    have : natMat d4 K ((((1 : twistedGroup σ) : adjointGroup d4 K) : ModGL d4 K) :
        Module.End K (RootModule d4 K)) = 1 := by simp
    rw [this, Matrix.mul_one] at h1
    exact (h1.symm.trans (by simp))
  change tM _ - 1 = _
  unfold tM at h ⊢
  rw [h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1']

/-- **Degree `≤ 3` for an `x`-conjugated entry strictly below the diagonal** (sorried).  Mirror of
`y_conj_matrix_poly_le3`: `X_j(w) = exp(w e_j)` has a degree-2 entry only at `(e_{α_j}, e_{-α_j})`,
so the `w⁴`-coefficient of `(X_j(w) A X_j(-w)) r c` appears only for `(r, c) = (α_j, -α_j)`, which has
`wtF c < wtF r`. -/
theorem x_conj_matrix_poly_le3 (j : Fin d4.rank) (A : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 r < wtF d4 c) :
    ∃ R : K[X], R.natDegree ≤ 3 ∧
      (∀ w : K, (Xmat j w * A * Xmat j (-w)) r c = R.eval w) ∧
      R.coeff 0 = A r c ∧ R.coeff 1 = (Emat d4 K j * A - A * Emat d4 K j) r c :=
  x_conj_matrix_poly_le3' j A r c hrc

/-- **Three-variable version** (sorried), as `degreeOf_Ppoly_le_three`. -/
theorem degreeOf_Qpoly_le_three (A : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 r < wtF d4 c) (l : Fin 3) :
    (Qpoly A r c).degreeOf l ≤ 3 :=
  degreeOf_Qpoly_le_three' A r c hrc l

/-- **`tw_raise_step`.**  One `x_j(w)`-conjugation destroys the leading lowering level of `V`. -/
theorem tw_raise_step_main [Finite K] (hq : 4 ≤ Nat.card (fixedField σ))
    (hFr : ∀ c, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {m : ℕ} (hm : 2 ≤ m)
    {V : twistedGroup σ} (hA : LowersHt m (tM V - 1)) (hne : ¬ LowersHt (m + 1) (tM V - 1)) :
    ∃ (j : Fin (Tag.rank .G2)) (w : Apar σ j),
      ¬ LowersHt m (tM (xx hσ j w * V * xx hσ j (-w)) - 1) := by
  classical
  set A := tM V - 1 with hAdef
  have hU : UnitStr d4 K := unitStr_simplyLaced (Or.inl rfl) K
  have hent : ∃ r c, wtF d4 c = wtF d4 r + m ∧ A r c ≠ 0 := by
    unfold LowersHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r, c, hsh, hcomm⟩ := raise_exists_j hU (by omega) A hA hent
  have hrc : wtF d4 r < wtF d4 c := by
    have : (2 : ℤ) ≤ m := by exact_mod_cast hm
    omega
  have hall : ∀ j : Fin d4.rank, j = nd 2 ∨ j = nd 0 ∨ j = nd 1 ∨ j = nd 3 := by decide
  rcases hall j0 with rfl | hj0
  · -- long root: a single `D₄` root element, parameter in `F_q`
    obtain ⟨R, hRd, hRev, hR0, hR1⟩ := x_conj_matrix_poly_le3 (nd 2) A r c hrc
    have hRne : R ≠ 0 := by
      intro h0
      rw [h0, coeff_zero] at hR1
      exact hcomm hR1.symm
    have hdeg4 : R.natDegree ≤ 3 := hRd
    have hex : ∃ w : fixedField σ, R.eval (w : K) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hinj : Function.Injective (fun w : fixedField σ =>
          (⟨(w : K), Multiset.mem_toFinset.2 ((mem_roots hRne).2 (hcon w))⟩ : R.roots.toFinset)) :=
        fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h)
      have h1 := Nat.card_le_card_of_injective _ hinj
      rw [Nat.card_eq_fintype_card (α := R.roots.toFinset), Fintype.card_coe] at h1
      have h4 : R.roots.toFinset.card ≤ 3 :=
        (Multiset.toFinset_card_le _).trans ((card_roots' R).trans hdeg4)
      omega
    obtain ⟨w, hw⟩ := hex
    refine ⟨⟨0, by decide⟩, w, fun hLow => ?_⟩
    have e := tM_conj_xx_zero hσ V w
    have hentry : (tM (xx hσ ⟨0, by decide⟩ w * V * xx hσ ⟨0, by decide⟩ (-w)) - 1) r c =
        R.eval (w : K) := by
      exact (congrFun (congrFun e r) c).trans (hRev (w : K))
    have hne0 : (tM (xx hσ ⟨0, by decide⟩ w * V * xx hσ ⟨0, by decide⟩ (-w)) - 1) r c ≠ 0 :=
      fun h0 => hw (hentry.symm.trans h0)
    have := hLow r c hne0
    omega
  · -- short orbit
    have hK5 : 5 ≤ Nat.card K := by
      rw [hcard]
      nlinarith [Nat.mul_le_mul hq hq]
    have hQ := Qpoly_ne_zero_orbit hK5 j0 hj0 A r c hcomm
    obtain ⟨B, hBc, hB⟩ := bad_set_Ppoly_d (σ := σ) (Nat.card (fixedField σ)) 3 (by omega) (by omega)
      hFr (Qpoly A r c) hQ (degreeOf_Qpoly_le_three A r c hrc)
    obtain ⟨w, hw⟩ := CFSG.LeanEval.Ore.GaussAbstract.exists_notMem_finset B (by
      refine lt_of_le_of_lt hBc ?_
      rw [hcard]
      obtain ⟨t, ht⟩ : ∃ t, Nat.card (fixedField σ) = 4 + t := ⟨_, (Nat.add_sub_cancel' hq).symm⟩
      rw [ht]; nlinarith [Nat.zero_le t, Nat.zero_le (t * t), Nat.zero_le (t * t * t)])
    refine ⟨⟨1, by decide⟩, w, fun hLow => ?_⟩
    have e := tM_conj_xx_one hσ V w
    have hev := eval_Qpoly A r c ![w, σ w, σ (σ w)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at hev
    have hentry : (tM (xx hσ ⟨1, by decide⟩ w * V * xx hσ ⟨1, by decide⟩ (-w)) - 1) r c =
        MvPolynomial.eval ![w, σ w, σ (σ w)] (Qpoly A r c) := by
      exact (congrFun (congrFun e r) c).trans hev.symm
    have hne0 : (tM (xx hσ ⟨1, by decide⟩ w * V * xx hσ ⟨1, by decide⟩ (-w)) - 1) r c ≠ 0 :=
      fun h0 => hB w hw (hentry.symm.trans h0)
    have := hLow r c hne0
    omega

end CFSG.LeanEval.Ore.TrialityD4Core
