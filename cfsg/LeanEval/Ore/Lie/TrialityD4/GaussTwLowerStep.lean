module

public import LeanEval.Ore.Lie.TrialityD4.GaussTwTM
public import LeanEval.Ore.Lie.TrialityD4.GaussTwY1Poly
public import LeanEval.Ore.Lie.TrialityD4.GaussTwDirt
public import LeanEval.Ore.Lie.TrialityD4.GaussTwDeg3
public import LeanEval.Ore.Lie.F4.GaussH2Base
public import LeanEval.Ore.Lie.F4.GaussH2Str
public import LeanEval.Ore.Lie.F4.GaussH2Bounds

/-!
# ³D₄ item I3(B): one conjugation step destroys the leading level

`tw_lower_step`: for `U ∈ U⁺` with exact level `m ≥ 2` some `y_j(w)`-conjugation does not raise by `m`.
For the long orbit `j = 0` the conjugator is a
plain `D₄` root element (`y_conj_matrix_poly`); for `j = 1` it is the three-factor product, handled by
`Ppoly`/`Qpoly` and Frobenius-twisted avoidance.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TrialityD4Core

open CFSG.LeanEval.Ore.Chev CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg.TwistedD4
  CFSG.TauCetiBridge.BigCell CFSG.LeanEval.Ore.GaussAbstract Polynomial

variable {K : Type} [Field K] {σ : K →+* K} (hσ : ∀ c, σ (σ (σ c)) = c)

theorem not_raises_of_entry {m : ℕ} (hm : 2 ≤ m) {M : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K}
    {r c : Fin (nLab d4)} (hsh : wtF d4 r + 1 = wtF d4 c + m) (h : M r c ≠ 0) :
    ¬ RaisesHt m (M - 1) := by
  intro hR
  have hrc : r ≠ c := by rintro rfl; omega
  have h1 : (M - 1) r c ≠ 0 := by
    simpa [Matrix.sub_apply, Matrix.one_apply_ne hrc] using h
  have := hR r c h1
  omega

theorem d4_root_cases (j0 : Fin d4.rank) : j0 = nd 2 ∨ ∃ i : Fin 3, j0 = ![nd 0, nd 1, nd 3] i := by
  fin_cases j0
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, rfl⟩

theorem tM_conj_y0 (U : twistedGroup σ) (w : fixedField σ) :
    tM (yy hσ ⟨0, by decide⟩ (-w) * U * yy hσ ⟨0, by decide⟩ w) =
      Ymat (nd 2) (-(w : K)) * tM U * Ymat (nd 2) (w : K) := by
  have e1 := yy_zero_end hσ (-w)
  have e2 := yy_zero_end hσ w
  unfold tM Ymat
  simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
  rw [e1, e2]
  simp [Apar.toK]

theorem card_K_ge_lower [Finite K] (hq : 4 ≤ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) : 5 ≤ Nat.card K := by
  rw [hcard]
  nlinarith [Nat.mul_le_mul hq hq]

/-- **Degree `≤ 3` for a `y`-conjugated entry strictly above the diagonal** (sorried).  In the
simply-laced adjoint representation `Y_j(w) = exp(w f_j)` has a degree-2 entry only at
`(e_{α_j}, e_{-α_j})` (the string `α_j, h, -α_j`), so the `w⁴`-coefficient of
`(Y_j(-w) Q Y_j(w)) r c` is a multiple of `Q (α_j) (-α_j)` and appears only for
`(r, c) = (-α_j, α_j)`, which has `wtF r < wtF c`. -/
theorem y_conj_matrix_poly_le3 (j : Fin d4.rank) (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 c < wtF d4 r) :
    ∃ R : K[X], R.natDegree ≤ 3 ∧
      (∀ w : K, (Ymat j (-w) * Q * Ymat j w) r c = R.eval w) ∧
      R.coeff 1 = (Q * Fmat d4 K j - Fmat d4 K j * Q) r c :=
  y_conj_matrix_poly_le3' j Q r c hrc

/-- **Three-variable version** (sorried): the three short `Y`'s commute, and the same argument
applies to each variable of `Ppoly`. -/
theorem degreeOf_Ppoly_le_three (Q : Matrix (Fin (nLab d4)) (Fin (nLab d4)) K)
    (r c : Fin (nLab d4)) (hrc : wtF d4 c < wtF d4 r) (l : Fin 3) :
    (Ppoly Q r c).degreeOf l ≤ 3 :=
  degreeOf_Ppoly_le_three' Q r c hrc l

/-- a good parameter in `fixedField σ` for a nonzero univariate polynomial of degree `< q` -/
theorem exists_good_fixed [Finite K] (R : K[X]) (hR : R ≠ 0)
    (hd : R.natDegree < Nat.card (fixedField σ)) : ∃ w : fixedField σ, R.eval (w : K) ≠ 0 := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  let S : Finset (fixedField σ) := R.roots.toFinset.subtype (· ∈ fixedField σ)
  have hS : S.card < Nat.card (fixedField σ) := by
    refine lt_of_le_of_lt ((Finset.card_subtype _ _).le.trans (Finset.card_filter_le _ _)) ?_
    exact lt_of_le_of_lt ((Multiset.toFinset_card_le _).trans (card_roots' R)) hd
  obtain ⟨w, hw⟩ := GaussAbstract.exists_notMem_finset S hS
  refine ⟨w, fun e => hw ?_⟩
  simp only [S, Finset.mem_subtype, Multiset.mem_toFinset]
  exact (mem_roots hR).2 e

theorem tw_lower_step_core [Finite K] (hq : 4 ≤ Nat.card (fixedField σ))
    (hFr : ∀ c : K, σ c = c ^ Nat.card (fixedField σ))
    (hcard : Nat.card K = Nat.card (fixedField σ) ^ 3) {m : ℕ} (hm : 2 ≤ m)
    {U : twistedGroup σ} (hU : U ∈ Pos (σ := σ)) (hA : RaisesHt m (tM U - 1)) (hne : ¬ RaisesHt (m + 1) (tM U - 1)) :
    ∃ (j : Fin (Tag.rank .G2)) (w : Apar σ j),
      ¬ RaisesHt m (tM (yy hσ j (-w) * U * yy hσ j w) - 1) := by
  classical
  set Q := tM U with hQ
  have hent : ∃ r c, wtF d4 r = wtF d4 c + m ∧ (Q - 1) r c ≠ 0 := by
    unfold RaisesHt at hne
    push Not at hne
    obtain ⟨a, c, hac, hlt⟩ := hne
    refine ⟨a, c, ?_, hac⟩
    have := hA a c hac
    push_cast at hlt this
    omega
  obtain ⟨j0, r, c, hsh, hcomm⟩ :=
    lower_exists_j (τ := d4) (unitStr_simplyLaced (τ := d4) (Or.inl rfl) K) (by omega) (Q - 1) hA hent
  have hcomm' : (Q * Fmat d4 K j0 - Fmat d4 K j0 * Q) r c ≠ 0 := by
    have e : (Q - 1) * Fmat d4 K j0 - Fmat d4 K j0 * (Q - 1) =
        Q * Fmat d4 K j0 - Fmat d4 K j0 * Q := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]; abel
    rwa [e] at hcomm
  have hrc : wtF d4 c < wtF d4 r := by
    have : (2 : ℤ) ≤ m := by exact_mod_cast hm
    omega
  rcases d4_root_cases j0 with rfl | ⟨i, rfl⟩
  · -- long orbit
    obtain ⟨R, hRd, hRev, hR1⟩ := y_conj_matrix_poly_le3 (nd 2) Q r c hrc
    have hRne : R ≠ 0 := by
      intro h0
      apply hcomm'
      rw [← hR1, h0]; simp
    obtain ⟨w, hw⟩ := exists_good_fixed (σ := σ) R hRne (by omega)
    refine ⟨⟨0, by decide⟩, w, ?_⟩
    refine not_raises_of_entry hm hsh ?_
    have h3 : tM (yy hσ ⟨0, by decide⟩ (-w) * U * yy hσ ⟨0, by decide⟩ w) r c =
        R.eval (w : K) :=
      (congrFun (congrFun (tM_conj_y0 hσ U w) r) c).trans (hRev _)
    exact fun h0 => hw (h3.symm.trans h0)
  · -- short orbit
    have hK5 := card_K_ge_lower hq hcard
    have hP := Ppoly_ne_zero_gen hK5 i Q r c (Or.inr hcomm')
    obtain ⟨B, hBc, hB⟩ := bad_set_Ppoly_d (σ := σ) (Nat.card (fixedField σ)) 3 (by omega)
      (by omega) hFr (Ppoly Q r c) hP (degreeOf_Ppoly_le_three Q r c hrc)
    have hlt : B.card < Nat.card K := by
      rw [hcard]
      have h5 := hq
      nlinarith [hBc, Nat.mul_le_mul h5 h5]
    obtain ⟨w, hw⟩ := GaussAbstract.exists_notMem_finset B hlt
    have hev := hB w hw
    refine ⟨⟨1, by decide⟩, (w : K), ?_⟩
    refine not_raises_of_entry hm hsh ?_
    have h3 : tM (yy hσ ⟨1, by decide⟩ (-w) * U * yy hσ ⟨1, by decide⟩ w) r c =
        MvPolynomial.eval ![w, σ w, σ (σ w)] (Ppoly Q r c) := by
      have e := congrFun (congrFun (natMat_conj_y1 hσ U w) r) c
      refine e.trans ?_
      rw [eval_Ppoly Q r c ![w, σ w, σ (σ w)]]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      rw [hQ]; rfl
    exact fun h0 => hev (h3.symm.trans h0)

end CFSG.LeanEval.Ore.TrialityD4Core
