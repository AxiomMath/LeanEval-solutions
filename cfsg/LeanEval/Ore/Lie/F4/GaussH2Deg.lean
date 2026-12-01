module

public import LeanEval.Ore.Lie.F4.GaussH2Poly
public import LeanEval.Ore.Lie.F4.GaussH2BoundsStr
public import LeanEval.Ore.Lie.F4.GaussH2Bounds

/-!
# Sharper degree bounds (threshold lowering)

Target coordinate `i ≠ k` of a `y_k(-w)`-conjugate has a polynomial of degree
`≤ ddeg τ k i = stringDown τ k (-α_i)`, which is `0` unless `α_i, α_k` are adjacent and `≤ 1`
(ADE), `≤ 2` (F4), `≤ 3` (G2); moreover `Dsum τ := max_k ∑_{i≠k} ddeg τ k i ≤ 3` for all six tags.
Row `h_i` of `y_k(w)` is the unit vector (`i ≠ k`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

/-- Degree in `w` of the column `e_{-α_i}` of `y_k(w)`. -/
@[expose] def ddeg (τ : Tag) (k i : Fin τ.rank) : ℕ := stringDown τ k (-Pi.single i 1)

/-- `max_k ∑_{i ≠ k} ddeg τ k i`. -/
@[expose] def Dsum (τ : Tag) : ℕ :=
  Finset.univ.sup fun k : Fin τ.rank => ∑ i ∈ Finset.univ.erase k, ddeg τ k i

theorem stringDown_neg_single_eq_card {k i : Fin τ.rank} (hik : i ≠ k) :
    stringDown τ k (-Pi.single i 1) =
      ((Finset.range 3).filter fun j : ℕ =>
        (-(Pi.single i 1 : Fin τ.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈ rootFinset τ).card := by
  have h1 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ -Pi.single k 1 := fun h => hik (by
    have := congrFun (neg_injective h) i
    simpa [Pi.single_apply, hik] using this)
  have h2 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ Pi.single k 1 := fun h => by
    have := congrFun h i
    by_cases hik' : i = k
    · exact hik hik'
    · simp [Pi.single_apply, hik'] at this
  obtain ⟨h3, hs⟩ := isRoot_add_smul_single_iff (isRoot_neg_single τ i) k h2 h1
  have h4 : ∀ j : ℕ, (-(Pi.single i 1 : Fin τ.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈ rootFinset τ
      ↔ j + 1 ≤ stringDown τ k (-Pi.single i 1) := by
    intro j
    rw [mem_rootFinset]
    have := (hs (-((j : ℤ) + 1))).trans (show _ ↔ _ from Iff.rfl)
    rw [neg_smul, ← sub_eq_add_neg] at this
    rw [this]
    omega
  have h5 : (Finset.range 3).filter (fun j : ℕ =>
        (-(Pi.single i 1 : Fin τ.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈ rootFinset τ) =
      Finset.range (stringDown τ k (-Pi.single i 1)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, h4]
    omega
  rw [h5, Finset.card_range]

theorem Dsum_check : ∀ τ : Tag, ∀ k : Fin τ.rank,
    ∑ i ∈ Finset.univ.erase k, ((Finset.range 3).filter fun j : ℕ =>
        (-(Pi.single i 1 : Fin τ.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈ rootFinset τ).card ≤ 3 := by
  intro τ
  cases τ
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

/-- Sum over the *later* neighbours only (index order of the Gauss iteration). -/
@[expose] def Dlat (τ : Tag) : ℕ :=
  Finset.univ.sup fun k : Fin τ.rank =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin τ.rank => k.val < i.val), ddeg τ k i

theorem Dlat_check : ∀ τ : Tag, ∀ k : Fin τ.rank,
    ∑ i ∈ Finset.univ.filter (fun i : Fin τ.rank => k.val < i.val),
      ((Finset.range 3).filter fun j : ℕ =>
        (-(Pi.single i 1 : Fin τ.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈ rootFinset τ).card ≤ 1 := by
  intro τ
  cases τ
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem Dsum_le_three (τ : Tag) : Dsum τ ≤ 3 := by
  refine Finset.sup_le fun k _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (Dsum_check τ k)
  exact stringDown_neg_single_eq_card (Finset.ne_of_mem_erase hi)

theorem Dlat_le_one (τ : Tag) : Dlat τ ≤ 1 := by
  refine Finset.sup_le fun k _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (Dlat_check τ k)
  have hik : i ≠ k := by
    intro e; rw [e] at hi
    simp at hi
  exact stringDown_neg_single_eq_card hik

theorem sum_ddeg_later_le_Dlat (k : Fin τ.rank) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin τ.rank => k.val < i.val), ddeg τ k i ≤ Dlat τ :=
  Finset.le_sup (f := fun k : Fin τ.rank =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin τ.rank => k.val < i.val), ddeg τ k i) (Finset.mem_univ k)

/-- Field-size threshold used by the H2′ pieces (polynomial avoidance). -/
@[expose] def H2q (τ : Tag) : ℕ :=
  max 3 (max (1 + Dsum τ) (max (2 * polySup τ) (2 * polySupX τ)))

theorem three_le_H2q (τ : Tag) : 3 ≤ H2q τ := by unfold H2q; omega
theorem one_add_Dsum_le_H2q (τ : Tag) : 1 + Dsum τ ≤ H2q τ := by unfold H2q; omega
theorem two_polySup_le_H2q (τ : Tag) : 2 * polySup τ ≤ H2q τ := by unfold H2q; omega
theorem two_polySupX_le_H2q (τ : Tag) : 2 * polySupX τ ≤ H2q τ := by unfold H2q; omega

theorem sum_ddeg_le_Dsum (k : Fin τ.rank) : ∑ i ∈ Finset.univ.erase k, ddeg τ k i ≤ Dsum τ :=
  Finset.le_sup (f := fun k : Fin τ.rank => ∑ i ∈ Finset.univ.erase k, ddeg τ k i)
    (Finset.mem_univ k)

/-- `max_j ∑_{k > j} ddeg τ j k`: the sum that actually enters the H1′ iteration (only later nodes). -/
@[expose] def DsumUp (τ : Tag) : ℕ :=
  Finset.univ.sup fun j : Fin τ.rank => ∑ k ∈ Finset.univ.filter (fun k : Fin τ.rank => j < k), ddeg τ j k

theorem sum_ddeg_up_le_DsumUp (j : Fin τ.rank) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin τ.rank => j < k), ddeg τ j k ≤ DsumUp τ :=
  Finset.le_sup (f := fun j : Fin τ.rank =>
    ∑ k ∈ Finset.univ.filter (fun k : Fin τ.rank => j < k), ddeg τ j k) (Finset.mem_univ j)

theorem DsumUp_le_Dsum (τ : Tag) : DsumUp τ ≤ Dsum τ := by
  refine Finset.sup_le fun j _ => ?_
  refine le_trans ?_ (sum_ddeg_le_Dsum j)
  refine Finset.sum_le_sum_of_subset ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  exact hk.ne'

theorem DsumUp_check_G2 : ∀ k : Fin Tag.G2.rank,
    ∑ i ∈ Finset.univ.filter (fun i : Fin Tag.G2.rank => k < i), ((Finset.range 3).filter fun j : ℕ =>
        (-(Pi.single i 1 : Fin Tag.G2.rank → ℤ) - ((j : ℤ) + 1) • Pi.single k 1) ∈
          rootFinset Tag.G2).card ≤ 1 := by
  decide +kernel

/-- For `G2` (index `0` long, `1` short) the iteration only needs `3 + 1 < q`, i.e. `q ≥ 5`. -/
theorem DsumUp_G2_le_one : DsumUp Tag.G2 ≤ 1 := by
  refine Finset.sup_le fun k _ => ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i hi => ?_)) (DsumUp_check_G2 k)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact stringDown_neg_single_eq_card hi.ne'

theorem rootVec_inl_apply {R : Type*} [CommRing R] (β : Fin τ.rank → ℤ) (i : Fin τ.rank) :
    rootVec τ R β (Sum.inl i) = 0 := by
  unfold rootVec
  split_ifs <;> simp

theorem hVec_inr_apply {R : Type*} [CommRing R] (j : Fin τ.rank) (α : {v : Fin τ.rank → ℤ // IsRoot τ v}) :
    hVec τ R j (Sum.inr α) = 0 := by
  simp [hVec, Finsupp.single_apply]

/-- Row `h_i` of the universal `y_k(X)` matrix is the unit row (`i ≠ k`). -/
theorem Ay_row_h {k i : Fin τ.rank} (hik : i ≠ k) (a : Fin (nLab τ)) :
    Ay τ k (idxH i) a = if a = idxH i then 1 else 0 := by
  classical
  obtain ⟨b, rfl⟩ := (posEquiv τ).surjective a
  have e : Ay τ k (idxH i) (posEquiv τ b) =
      yOp τ ℤ[X] k X (Finsupp.single b 1) (Sum.inl i) := by
    change natMat τ ℤ[X] (yOp τ ℤ[X] k X) (posEquiv τ (Sum.inl i)) (posEquiv τ b) = _
    rw [natMat_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [e]
  have hiff : (posEquiv τ b = idxH i) ↔ b = Sum.inl i := by
    change posEquiv τ b = posEquiv τ (Sum.inl i) ↔ _
    exact (posEquiv τ).apply_eq_iff_eq
  simp only [hiff]
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  rcases b with j | α
  · simp only
    rw [Finsupp.add_apply, Finsupp.smul_apply, rootVec_inl_apply]
    simp [hVec, Finsupp.single_apply, eq_comm]
  · simp only
    have hz : (if (Sum.inr α : Label τ) = Sum.inl i then (1 : ℤ[X]) else 0) = 0 := if_neg (by simp)
    rw [hz]
    split_ifs with h1 h2
    · simp [Finsupp.single_apply]
    · rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        rootVec_inl_apply]
      simp [hVec, Finsupp.single_apply, hik]
    · rw [Finsupp.finset_sum_apply]
      simp [rootVec_inl_apply]

/-- Column `e_{-α_i}` of `y_k(X)` has degree `≤ ddeg` and constant term the identity. -/
theorem Ay_col_neg_deg {k i : Fin τ.rank} (hik : i ≠ k) (b : Fin (nLab τ)) :
    (Ay τ k b (idxNeg i)).natDegree ≤ ddeg τ k i := by
  classical
  obtain ⟨a, rfl⟩ := (posEquiv τ).surjective b
  have hr : IsRoot τ (-(Pi.single i 1 : Fin τ.rank → ℤ)) := isRoot_neg_single τ i
  have e : Ay τ k (posEquiv τ a) (idxNeg i) =
      yOp τ ℤ[X] k X (Finsupp.single (Sum.inr ⟨-Pi.single i 1, hr⟩) 1) a := by
    change natMat τ ℤ[X] (yOp τ ℤ[X] k X) (posEquiv τ a) (posEquiv τ (Sum.inr ⟨-Pi.single i 1, hr⟩)) = _
    rw [natMat_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [e]
  have h1 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ -Pi.single k 1 := fun h => hik (by
    have := congrFun (neg_injective h) i
    simpa [Pi.single_apply, hik] using this)
  have h2 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ Pi.single k 1 := fun h => by
    have := congrFun h i
    by_cases hik' : i = k
    · exact hik hik'
    · simp [Pi.single_apply, hik'] at this
  rw [yOp, Finsupp.linearCombination_single, one_smul]
  simp only [if_neg h1, if_neg h2]
  rw [Finsupp.finset_sum_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have hm' := Finset.mem_range.1 hm
  rw [Finsupp.smul_apply, smul_eq_mul]
  refine natDegree_mul_le.trans ?_
  have h3 := natDegree_natCast_mul_X_pow ((stringUp τ k (-Pi.single i 1) + m).choose m) m
  have h4 : ((rootVec τ ℤ[X] (-Pi.single i 1 - (m : ℤ) • Pi.single k 1)) a).natDegree ≤ 0 := by
    unfold rootVec; split_ifs <;> simp [Finsupp.single_apply] <;> split_ifs <;> simp
  unfold ddeg
  omega

/-- Sharpened conjugation polynomial for the `(h_i, e_{-α_i})` entry, `i ≠ k`. -/
theorem y_conj_coord_poly {k i : Fin τ.rank} (hik : i ≠ k)
    (Q : Matrix (Fin (nLab τ)) (Fin (nLab τ)) K) :
    ∃ R : K[X], R.natDegree ≤ ddeg τ k i ∧
      (∀ w : K, (Ymat k (-w) * Q * Ymat k w) (idxH i) (idxNeg i) = R.eval w) ∧
      R.coeff 0 = Q (idxH i) (idxNeg i) ∧
      R.coeff 1 = (Q * Fmat τ K k - Fmat τ K k * Q) (idxH i) (idxNeg i) := by
  classical
  set PA : Fin (nLab τ) → Fin (nLab τ) → K[X] := fun a b => (Ay τ k a b).map (Int.castRingHom K)
    with hPA
  have hev : ∀ a b (w : K), (PA a b).eval w = Ymat k w a b := by
    intro a b w
    rw [hPA, eval_map, ← natMat_yUnit]
    simp only [Ymat]
  have hrow : ∀ a (w : K), Ymat k w (idxH i) a = if a = idxH i then 1 else 0 := by
    intro a w
    rw [← hev, hPA]
    by_cases h : a = idxH i <;> simp [Ay_row_h hik, h]
  have hF : ∀ a, Fmat τ K k (idxH i) a = 0 := by
    intro a
    by_cases h : a = idxH i <;> simp [Fmat, Ay_row_h hik, h, coeff_one]
  have hc0 : ∀ b, (PA b (idxNeg i)).coeff 0 = if b = idxNeg i then 1 else 0 := by
    intro b
    simp only [hPA, coeff_map]
    exact Ay_coeff_zero k b (idxNeg i)
  refine ⟨∑ b, C (Q (idxH i) b) * PA b (idxNeg i), ?_, fun w => ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    exact (natDegree_map_le).trans (Ay_col_neg_deg hik b)
  · simp only [Matrix.mul_apply, eval_finset_sum, eval_mul, eval_C, hev]
    simp only [hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp [finset_sum_coeff, coeff_C_mul, hc0]
  · have h1 : ∀ b, (PA b (idxNeg i)).coeff 1 = Fmat τ K k b (idxNeg i) := by
      intro b; simp only [hPA, coeff_map, Fmat]; rfl
    simp only [finset_sum_coeff, coeff_C_mul, h1, Matrix.sub_apply, Matrix.mul_apply, hF,
      zero_mul, Finset.sum_const_zero, sub_zero]

end CFSG.LeanEval.Ore.Chev
