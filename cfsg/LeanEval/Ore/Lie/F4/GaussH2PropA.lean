module

public import LeanEval.Ore.Lie.F4.GaussH2EntryAuxB
public import CFSG.Adapters.TauCetiExceptional.MinusculeAdjointY

/-!
# H2′ (all characteristics): top-order coefficients for the propagation step

For `j ≠ k` and `M = stringDown_k(-α_j)`, the roots `γ_n = -(α_j + nα_k)` (`n ≤ M`) form the
`k`-string through `-α_j`, with `-α_j` on top.  `y_k(w) e_{-α_j} = Σ_{n≤M} w^n e_{γ_n}` with all
coefficients `1`, and `x_k(c) e_{γ_M} = Σ_t c^t e_{γ_{M-t}}`, so no structure constant enters.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LieType.Chevalley CFSG.LieType.Chevalley.EvenOddRadical CFSG.TauCetiBridge.Minuscule

variable {τ : Tag} {K : Type} [Field K]

/-- The weight `-(α_j + n α_k)`. -/
@[expose] def gvec (τ : Tag) (j k : Fin τ.rank) (n : ℕ) : Fin τ.rank → ℤ :=
  -(Pi.single j 1 + (n : ℤ) • Pi.single k 1)

/-- Length of the `k`-string below `-α_j`. -/
@[expose] def Mjk (τ : Tag) (j k : Fin τ.rank) : ℕ := stringDown τ k (-Pi.single j 1)

theorem gvec_zero (j k : Fin τ.rank) : gvec τ j k 0 = -Pi.single j 1 := by simp [gvec]

theorem neg_single_ne_pm {j k : Fin τ.rank} (hjk : j ≠ k) :
    (-Pi.single j 1 : Fin τ.rank → ℤ) ≠ Pi.single k 1 ∧
      (-Pi.single j 1 : Fin τ.rank → ℤ) ≠ -Pi.single k 1 := by
  constructor
  · intro e; have := congrFun e j; simp [Pi.single_apply, hjk] at this
  · intro e; have := congrFun e j; simp [Pi.single_apply, hjk] at this

theorem stringUp_neg_single_k {j k : Fin τ.rank} (hjk : j ≠ k) :
    stringUp τ k (-Pi.single j 1) = 0 := by
  obtain ⟨h1, h2⟩ := neg_single_ne_pm hjk
  obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff (isRoot_neg_single τ j) k h1 h2
  by_contra hne
  have hroot := (hint 1).2 ⟨by omega, by omega⟩
  rcases hroot.nonneg_or_nonpos with hn | hn
  · have := hn j; simp [Pi.single_apply, hjk] at this
  · have := hn k; simp [Pi.single_apply, hjk.symm] at this

theorem gvec_isRoot_iff {j k : Fin τ.rank} (hjk : j ≠ k) (n : ℕ) :
    IsRoot τ (gvec τ j k n) ↔ n ≤ Mjk τ j k := by
  obtain ⟨h1, h2⟩ := neg_single_ne_pm hjk
  obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff (isRoot_neg_single τ j) k h1 h2
  have e : gvec τ j k n = -Pi.single j 1 + (-(n : ℤ)) • Pi.single k 1 := by
    simp [gvec, neg_smul]; abel
  rw [e, hint, stringUp_neg_single_k hjk, Mjk]
  constructor
  · rintro ⟨h, -⟩; omega
  · intro h; constructor <;> omega

theorem Mjk_pos {j k : Fin τ.rank} (hjk : j ≠ k)
    (hadj : IsRoot τ (Pi.single j 1 + Pi.single k 1)) : 1 ≤ Mjk τ j k := by
  have : IsRoot τ (gvec τ j k 1) := by
    simpa [gvec] using IsRoot.neg hadj
  exact (gvec_isRoot_iff hjk 1).1 this

theorem Mjk_le_three {j k : Fin τ.rank} (hjk : j ≠ k) : Mjk τ j k ≤ 3 := by
  obtain ⟨h1, h2⟩ := neg_single_ne_pm hjk
  obtain ⟨h, -⟩ := isRoot_add_smul_single_iff (isRoot_neg_single τ j) k h1 h2
  have := stringUp_neg_single_k (τ := τ) hjk
  unfold Mjk; omega

theorem rootVec_gvec_of_not {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (h : Mjk τ j k < n) :
    rootVec τ K (gvec τ j k n) = 0 := by
  unfold rootVec
  rw [dif_neg]
  rw [gvec_isRoot_iff hjk]; omega

theorem gvec_ne_pm {j k : Fin τ.rank} (hjk : j ≠ k) (n : ℕ) :
    gvec τ j k n ≠ Pi.single k 1 ∧ gvec τ j k n ≠ -Pi.single k 1 := by
  constructor
  · intro e; have := congrFun e j; simp [gvec, Pi.single_apply, hjk] at this
  · intro e; have := congrFun e j; simp [gvec, Pi.single_apply, hjk] at this

/-- `y_k(w) e_{-α_j} = Σ_{n ≤ M} w^n e_{γ_n}`. -/
theorem yOp_neg_alpha {j k : Fin τ.rank} (hjk : j ≠ k) (w : K) :
    yOp τ K k w (rootVec τ K (-Pi.single j 1)) =
      ∑ n ∈ Finset.range (Mjk τ j k + 1), w ^ n • rootVec τ K (gvec τ j k n) := by
  obtain ⟨h1, h2⟩ := neg_single_ne_pm hjk
  rw [yOp_rootVec_of_ne' K k w (isRoot_neg_single τ j) h1 h2, stringUp_neg_single_k hjk]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have e : gvec τ j k n = -Pi.single j 1 - (n : ℤ) • Pi.single k 1 := by
    simp only [gvec]; module
  rw [e]

theorem yOp_apply_h {j k : Fin τ.rank} (hjk : j ≠ k) (w : K) (v : RootModule τ K) :
    yOp τ K k w v (Sum.inl j) = v (Sum.inl j) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, Finsupp.add_apply, hf, hg]
  | single c r =>
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, Finsupp.smul_apply]
    congr 1
    rcases c with i | α
    · rw [yOp, Finsupp.linearCombination_single, one_smul]
      simp [hVec, rootVec_apply_inl, Finsupp.single_apply]
    · rw [yOp, Finsupp.linearCombination_single, one_smul]
      dsimp only
      by_cases h1 : α.1 = -Pi.single k 1
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : α.1 = Pi.single k 1
        · rw [if_pos h2]
          simp [hVec, rootVec_apply_inl, Finsupp.single_apply, hjk.symm]
        · rw [if_neg h2]
          simp [Finsupp.finset_sum_apply, rootVec_apply_inl]

/-- The `j`-th `h`-coordinate of `U e_{γ_n}`. -/
@[expose] def FG (τ : Tag) (K : Type) [Field K] (j k : Fin τ.rank) (n : ℕ) (U : ModGL τ K) : K :=
  (U : Module.End K (RootModule τ K)) (rootVec τ K (gvec τ j k n)) (Sum.inl j)

theorem Ecoord_eq_FG_zero (j k : Fin τ.rank) (U : ModGL τ K) :
    Ecoord τ K j U = FG τ K j k 0 U := by
  unfold Ecoord eRow eCol FG
  rw [natMat_apply_posEquiv, gvec_zero, CFSG.TauCetiBridge.BigCell.rootVec_eq_single (isRoot_neg_single τ j)]

/-- `Ecoord` of the `y_k(-w)`-conjugate is a polynomial in `w` with coefficients `FG n`. -/
theorem Ecoord_yconj {j k : Fin τ.rank} (hjk : j ≠ k) (Q : ModGL τ K) (w : K) :
    Ecoord τ K j (yUnit τ K k (-w) * Q * yUnit τ K k w) =
      ∑ n ∈ Finset.range (Mjk τ j k + 1), w ^ n * FG τ K j k n Q := by
  unfold Ecoord eRow eCol
  rw [natMat_apply_posEquiv, ← CFSG.TauCetiBridge.BigCell.rootVec_eq_single (L := K) (isRoot_neg_single τ j),
    Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, coe_yUnit, coe_yUnit,
    yOp_apply_h hjk, yOp_neg_alpha hjk, map_sum]
  simp only [map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem grade_gvec {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (h : IsRoot τ (gvec τ j k n)) :
    gradeBy (degreeHom τ {k}) (Sum.inr ⟨gvec τ j k n, h⟩ : Label τ) = -1 := by
  simp only [gradeBy, degreeHom_apply, Label.latticeWeight, gvec, parabolicDegree_neg,
    parabolicDegree_add, parabolicDegree_smul_single, pdeg_single]
  simp [hjk]

theorem stringUp_gvec {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (hn : n ≤ Mjk τ j k) :
    stringUp τ k (gvec τ j k n) = n := by
  have hγ := (gvec_isRoot_iff hjk n).2 hn
  obtain ⟨h1, h2⟩ := gvec_ne_pm hjk n
  obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff hγ k h1 h2
  have a1 : IsRoot τ (gvec τ j k n + (n : ℤ) • Pi.single k 1) := by
    have : gvec τ j k n + (n : ℤ) • Pi.single k 1 = gvec τ j k 0 := by
      simp only [gvec]; module
    rw [this, gvec_zero]; exact isRoot_neg_single τ j
  have b1 := ((hint n).1 a1).2
  by_contra hne
  have a2 : IsRoot τ (gvec τ j k n + ((n + 1 : ℕ) : ℤ) • Pi.single k 1) :=
    (hint _).2 ⟨by omega, by omega⟩
  have e : gvec τ j k n + ((n + 1 : ℕ) : ℤ) • Pi.single k 1 =
      Pi.single k 1 - Pi.single j 1 := by simp only [gvec]; push_cast; module
  rw [e] at a2
  rcases a2.nonneg_or_nonpos with hn' | hn'
  · have := hn' j; simp [Pi.single_apply, hjk] at this
  · have := hn' k; simp [Pi.single_apply, hjk.symm] at this
  
theorem stringDown_gvec_top {j k : Fin τ.rank} (hjk : j ≠ k) :
    stringDown τ k (gvec τ j k (Mjk τ j k)) = 0 := by
  have hγ := (gvec_isRoot_iff hjk (Mjk τ j k)).2 le_rfl
  obtain ⟨h1, h2⟩ := gvec_ne_pm hjk (Mjk τ j k)
  obtain ⟨-, hint⟩ := isRoot_add_smul_single_iff hγ k h1 h2
  by_contra hne
  have a2 : IsRoot τ (gvec τ j k (Mjk τ j k) + (-1 : ℤ) • Pi.single k 1) :=
    (hint _).2 ⟨by omega, by omega⟩
  have e : gvec τ j k (Mjk τ j k) + (-1 : ℤ) • Pi.single k 1 = gvec τ j k (Mjk τ j k + 1) := by
    simp only [gvec]; push_cast; module
  rw [e, gvec_isRoot_iff hjk] at a2
  omega

/-- `x_k(c) e_{γ_n}`. -/
theorem xOp_k_gvec {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (hn : n ≤ Mjk τ j k) (c : K) :
    xOp τ K k c (rootVec τ K (gvec τ j k n)) =
      ∑ t ∈ Finset.range (n + 1),
        (((stringDown τ k (gvec τ j k n) + t).choose t : K) * c ^ t) •
          rootVec τ K (gvec τ j k (n - t)) := by
  have hγ := (gvec_isRoot_iff hjk n).2 hn
  obtain ⟨h1, h2⟩ := gvec_ne_pm hjk n
  rw [xOp_rootVec_of_ne' K k c hγ h1 h2, stringUp_gvec hjk hn]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htn : t ≤ n := by simpa [Nat.lt_succ_iff] using ht
  have e : gvec τ j k n + (t : ℤ) • Pi.single k 1 = gvec τ j k (n - t) := by
    simp only [gvec]; push_cast [Nat.cast_sub htn]; module
  rw [e]

theorem gvec_eq_neg_iff {j k : Fin τ.rank} (hjk : j ≠ k) (n : ℕ) :
    gvec τ j k n = -Pi.single j 1 ↔ n = 0 := by
  constructor
  · intro e
    have := congrFun e k
    simp [gvec, Pi.single_apply, hjk.symm] at this
    exact this
  · rintro rfl; exact gvec_zero j k

/-- `(q x_k(b)) e_{γ_M}` has `e_{-α_j}`-coordinate `b^M`. -/
theorem U_top_Lj {j k : Fin τ.rank} (hjk : j ≠ k) {q : ModGL τ K} (hq : q ∈ Rad τ K k) (b : K) :
    ((q * xUnit τ K k b : ModGL τ K) : Module.End K (RootModule τ K))
      (rootVec τ K (gvec τ j k (Mjk τ j k))) (Sum.inr ⟨-Pi.single j 1, isRoot_neg_single τ j⟩) =
    b ^ Mjk τ j k := by
  have hR := Rad_raises k hq
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, xOp_k_gvec hjk le_rfl,
    stringDown_gvec_top hjk, map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single (Mjk τ j k)]
  · have hr : IsRoot τ (gvec τ j k (Mjk τ j k - Mjk τ j k)) := (gvec_isRoot_iff hjk _).2 (by omega)
    rw [Nat.sub_self] at hr ⊢
    rw [map_smul, Finsupp.smul_apply, gvec_zero,
      CFSG.TauCetiBridge.BigCell.rootVec_eq_single (isRoot_neg_single τ j),
      hR _ _ le_rfl]
    simp
  · intro t ht htne
    have htle : t ≤ Mjk τ j k := by simpa [Nat.lt_succ_iff] using ht
    have hr : IsRoot τ (gvec τ j k (Mjk τ j k - t)) := (gvec_isRoot_iff hjk _).2 (by omega)
    rw [map_smul, Finsupp.smul_apply,
      CFSG.TauCetiBridge.BigCell.rootVec_eq_single hr,
      hR _ _ (by rw [grade_negj hjk, grade_gvec hjk])]
    have : (⟨gvec τ j k (Mjk τ j k - t), hr⟩ : {v // IsRoot τ v}) ≠
        ⟨-Pi.single j 1, isRoot_neg_single τ j⟩ := fun e => by
      have := (gvec_eq_neg_iff hjk _).1 (congrArg Subtype.val e)
      omega
    simp [Finsupp.single_apply, this.symm]
  · intro h; exact absurd (Finset.self_mem_range_succ _) h

/-- `x_j(c) e_{γ_M}` for `M ≥ 2` is trivial; for `M = 1` it is `e_{γ_1} + c N e_{-α_k}`. -/
theorem xOp_j_gvec_top {j k : Fin τ.rank} (hjk : j ≠ k) (hM : 2 ≤ Mjk τ j k) (c : K) :
    xOp τ K j c (rootVec τ K (gvec τ j k (Mjk τ j k))) = rootVec τ K (gvec τ j k (Mjk τ j k)) := by
  have hγ := (gvec_isRoot_iff hjk (Mjk τ j k)).2 le_rfl
  have h1 : gvec τ j k (Mjk τ j k) ≠ Pi.single j 1 := by
    intro e; have := congrFun e j; simp [gvec, Pi.single_apply, hjk] at this
  have h2 : gvec τ j k (Mjk τ j k) ≠ -Pi.single j 1 := by
    intro e; have := congrFun e k; simp [gvec, Pi.single_apply, hjk.symm] at this; omega
  refine xOp_rootVec_of_not_add K j c hγ h1 h2 ?_
  intro hr
  have e : gvec τ j k (Mjk τ j k) + Pi.single j 1 = ((-(Mjk τ j k : ℤ)) • Pi.single k 1) := by
    simp only [gvec]; module
  rw [e, isRoot_smul_single_iff] at hr
  omega

theorem FG_top_xconj {j k : Fin τ.rank} (hjk : j ≠ k)
    (hadj : IsRoot τ (Pi.single j 1 + Pi.single k 1)) {q : ModGL τ K} (hq : q ∈ Rad τ K k)
    (a s b : K) :
    FG τ K j k (Mjk τ j k)
        (xUnit τ K j a * (q * xUnit τ K k b) * xUnit τ K j (-s)) =
      FG τ K j k (Mjk τ j k) (q * xUnit τ K k b) + a * b ^ Mjk τ j k := by
  have hMpos := Mjk_pos hjk hadj
  have hTop := U_top_Lj hjk hq b
  unfold FG
  rw [Units.val_mul, Units.val_mul, Module.End.mul_apply, Module.End.mul_apply, coe_xUnit,
    coe_xUnit, xOp_apply_h]
  rcases Nat.lt_or_ge 1 (Mjk τ j k) with hM | hM
  · rw [xOp_j_gvec_top hjk hM (-s), hTop]
  · have hM1 : Mjk τ j k = 1 := le_antisymm hM hMpos
    have e1 := U_Lk_h hjk hq b
    have e2 := U_Lk_Lj hjk hq b
    have hγ : IsRoot τ (gvec τ j k 1) := (gvec_isRoot_iff hjk 1).2 hMpos
    have h : gvec τ j k 1 + Pi.single j 1 = -Pi.single k 1 := by
      simp only [gvec]; push_cast; module
    have hx := xOp_gamma hjk hγ h (-s)
    rw [hM1] at hTop ⊢
    rw [CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ, hx, map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, e1, e2]
    have hTop' := hTop
    rw [CFSG.TauCetiBridge.BigCell.rootVec_eq_single hγ] at hTop'
    rw [hTop']
    simp

theorem FG_eq_zero_of_gt {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (hn : Mjk τ j k < n)
    (U : ModGL τ K) : FG τ K j k n U = 0 := by
  unfold FG; rw [rootVec_gvec_of_not hjk hn]; simp

theorem FG_mul_xk {j k : Fin τ.rank} (hjk : j ≠ k) {n : ℕ} (hn : n ≤ Mjk τ j k)
    (U : ModGL τ K) (c : K) :
    FG τ K j k n (U * xUnit τ K k c) =
      ∑ t ∈ Finset.range (n + 1),
        (((stringDown τ k (gvec τ j k n) + t).choose t : K) * c ^ t) * FG τ K j k (n - t) U := by
  unfold FG
  rw [Units.val_mul, Module.End.mul_apply, coe_xUnit, xOp_k_gvec hjk hn, map_sum,
    Finsupp.coe_finset_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

open Polynomial in
/-- The polynomial `R(w) = Σ_n w^n FG_n(Q)`: nonzero as soon as some `FG_m(U1) ≠ 0`
(for `Q = U1 x_k(-b)`). -/
theorem exists_R_poly {j k : Fin τ.rank} (hjk : j ≠ k) (U1 : ModGL τ K) (b : K)
    (hne : ∃ m, FG τ K j k m U1 ≠ 0) :
    ∃ R : K[X], R ≠ 0 ∧ R.natDegree ≤ Mjk τ j k ∧ ∀ w : K,
      Ecoord τ K j (yUnit τ K k (-w) * (U1 * xUnit τ K k (-b)) * yUnit τ K k w) = R.eval w := by
  classical
  set Q : ModGL τ K := U1 * xUnit τ K k (-b) with hQ
  refine ⟨∑ n ∈ Finset.range (Mjk τ j k + 1), C (FG τ K j k n Q) * X ^ n, ?_, ?_, ?_⟩
  · obtain ⟨m0, hm0, hmin⟩ : ∃ m0, FG τ K j k m0 U1 ≠ 0 ∧ ∀ m < m0, FG τ K j k m U1 = 0 := by
      refine ⟨Nat.find hne, Nat.find_spec hne, fun m hm => ?_⟩
      by_contra h
      exact Nat.find_min hne hm h
    have hm0M : m0 ≤ Mjk τ j k := by
      by_contra h
      exact hm0 (FG_eq_zero_of_gt hjk (by omega) U1)
    intro h0
    have hc := congrArg (fun R => R.coeff m0) h0
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_eq_single m0] at hc
    · rw [if_pos rfl, hQ, FG_mul_xk hjk hm0M, Finset.sum_eq_single 0] at hc
      · simp at hc; exact hm0 hc
      · intro t ht ht0
        have := Finset.mem_range.1 ht
        rw [hmin (m0 - t) (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro n _ hn
      rw [if_neg (Ne.symm hn)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · refine natDegree_sum_le_of_forall_le _ _ (n := Mjk τ j k) fun n hn => ?_
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := Finset.mem_range.1 hn
    omega
  · intro w
    rw [Ecoord_yconj hjk, eval_finset_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, mul_comm]

end CFSG.LeanEval.Ore.Chev
