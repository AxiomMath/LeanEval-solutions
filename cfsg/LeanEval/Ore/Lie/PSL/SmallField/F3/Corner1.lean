module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiRho4

/-!
`n = 4`, `rank (A - 1) = 3`, `rank (A + 1) = 2`: the matrix `S` with columns `z, y, e₃, e₄` (a basis
adapted to `ker (A - 1)`, `y ↦ z`, `ker (A + 1)`) conjugating `A` to `J₂(1) ⊕ (-1) I₂`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

/-- the matrix with the four given columns -/
@[expose] def colMat4 (v0 v1 v2 v3 : Fin 4 → K) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => (![v0, v1, v2, v3] j) i

theorem colMat4_mulVec (v0 v1 v2 v3 x : Fin 4 → K) :
    colMat4 v0 v1 v2 v3 *ᵥ x = x 0 • v0 + x 1 • v1 + x 2 • v2 + x 3 • v3 := by
  ext i
  simp [colMat4, Matrix.mulVec, dotProduct, Fin.sum_univ_four, mul_comm]

theorem isUnit_colMat4 (v0 v1 v2 v3 : Fin 4 → K)
    (h : ∀ a b c d : K, a • v0 + b • v1 + c • v2 + d • v3 = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) :
    IsUnit (colMat4 v0 v1 v2 v3) := by
  rw [← Matrix.linearIndependent_cols_iff_isUnit]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hg' : g 0 • v0 + g 1 • v1 + g 2 • v2 + g 3 • v3 = 0 := by
    have : (∑ j, g j • (colMat4 v0 v1 v2 v3).col j) = 0 := hg
    ext k
    have := congrFun this k
    simpa [colMat4, Fin.sum_univ_four, Matrix.col] using this
  obtain ⟨h0, h1, h2, h3⟩ := h _ _ _ _ hg'
  fin_cases i <;> assumption


theorem corner_M_eq (hK : Fintype.card K = 3) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    (A - 1) *ᵥ x = (A + 1) *ᵥ x + x := by
  have h3 := hi_three_eq_zero hK
  ext i
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.add_apply]
  linear_combination (-(x i)) * h3

theorem corner_A_comm {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    A *ᵥ ((A - 1) *ᵥ x) = (A - 1) *ᵥ (A *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]

theorem corner_exists_y (hK : Fintype.card K = 3) (A : Matrix (Fin 4) (Fin 4) K)
    (hdet : A.det = 1) (hρ : (A - 1).rank = 3) (hN : (A + 1).rank = 2)
    (z : Fin 4 → K) (hz0 : z ≠ 0) (hz : (A - 1) *ᵥ z = 0)
    (hzspan : ∀ k, (A - 1) *ᵥ k = 0 → ∃ t : K, k = t • z) :
    ∃ y, (A - 1) *ᵥ y = z := by
  by_contra hno
  push Not at hno
  set W : Submodule K (Fin 4 → K) := LinearMap.range (A - 1).mulVecLin with hW
  set E : Submodule K (Fin 4 → K) := LinearMap.ker (A + 1).mulVecLin with hE
  have hWdim : finrank K W = 3 := hρ
  have hEdim : finrank K E = 2 := by
    have := finrank_ker_mulVec (A + 1)
    rw [hE]; omega
  have hmemW : ∀ x, (A - 1) *ᵥ x ∈ W := fun x => ⟨x, rfl⟩
  have hmemE : ∀ x, x ∈ E ↔ (A + 1) *ᵥ x = 0 := fun x => by rw [hE, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hEW : ∀ e, (A + 1) *ᵥ e = 0 → e ∈ W := by
    intro e he
    have : (A - 1) *ᵥ e = e := by rw [corner_M_eq hK, he, zero_add]
    rw [← this]; exact hmemW e
  have hzW : z ∉ W := by
    rintro ⟨y, hy⟩
    exact hno y hy
  obtain ⟨e3, he3, e4, he4, hind⟩ := exists_indep_pair E (by omega)
  have he3' := (hmemE e3).1 he3
  have he4' := (hmemE e4).1 he4
  obtain ⟨w3, hw3W, hw3E⟩ : ∃ w ∈ W, w ∉ E := by
    by_contra h
    push Not at h
    have : W ≤ E := fun w hw => h w hw
    have := Submodule.finrank_mono this
    omega
  have hw3N : (A + 1) *ᵥ w3 ≠ 0 := fun h => hw3E ((hmemE w3).2 h)
  -- independence of e3 e4 w3 z
  have hind4 : ∀ a b c d : K, a • e3 + b • e4 + c • w3 + d • z = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have hd : d = 0 := by
      by_contra hd
      apply hzW
      have : z = (-(d⁻¹)) • (a • e3 + b • e4 + c • w3) := by
        have h' : d • z = -(a • e3 + b • e4 + c • w3) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
        rw [neg_smul, ← smul_neg, ← h', smul_smul, inv_mul_cancel₀ hd, one_smul]
      rw [this]
      refine W.smul_mem _ ?_
      refine W.add_mem (W.add_mem (W.smul_mem _ (hEW _ he3')) (W.smul_mem _ (hEW _ he4'))) (W.smul_mem _ hw3W)
    subst hd
    simp only [zero_smul, add_zero] at h
    have hc : c = 0 := by
      by_contra hc
      apply hw3E
      have : w3 = (-(c⁻¹)) • (a • e3 + b • e4) := by
        have h' : c • w3 = -(a • e3 + b • e4) := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
        rw [neg_smul, ← smul_neg, ← h', smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this]
      exact E.smul_mem _ (E.add_mem (E.smul_mem _ he3) (E.smul_mem _ he4))
    subst hc
    simp only [zero_smul, add_zero] at h
    obtain ⟨ha, hb⟩ := hind a b h
    exact ⟨ha, hb, rfl, rfl⟩
  set S0 := colMat4 e3 e4 w3 z with hS0
  have hS0u : IsUnit S0 := isUnit_colMat4 e3 e4 w3 z hind4
  -- coordinates of A w3
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 → K, A *ᵥ w3 = S0 *ᵥ p := by
    refine ⟨S0⁻¹ *ᵥ (A *ᵥ w3), ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hS0u),
      Matrix.one_mulVec]
  rw [hS0, colMat4_mulVec] at hp
  -- A w3 ∈ W
  have hAw3W : A *ᵥ w3 ∈ W := by
    obtain ⟨x, hx⟩ := hw3W
    have hx' : (A - 1) *ᵥ x = w3 := hx
    rw [← hx', corner_A_comm]
    exact hmemW _
  have hp3 : p 3 = 0 := by
    by_contra h3
    apply hzW
    have : z = (p 3)⁻¹ • (A *ᵥ w3 - (p 0 • e3 + p 1 • e4 + p 2 • w3)) := by
      rw [hp, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h3, one_smul]
    rw [this]
    refine W.smul_mem _ (W.sub_mem hAw3W ?_)
    exact W.add_mem (W.add_mem (W.smul_mem _ (hEW _ he3')) (W.smul_mem _ (hEW _ he4'))) (W.smul_mem _ hw3W)
  have hAe3 : A *ᵥ e3 = -e3 := by
    have : A *ᵥ e3 + e3 = 0 := by
      have h := he3'; rw [Matrix.add_mulVec, Matrix.one_mulVec] at h; exact h
    exact eq_neg_of_add_eq_zero_left this
  have hAe4 : A *ᵥ e4 = -e4 := by
    have : A *ᵥ e4 + e4 = 0 := by
      have h := he4'; rw [Matrix.add_mulVec, Matrix.one_mulVec] at h; exact h
    exact eq_neg_of_add_eq_zero_left this
  have hAz : A *ᵥ z = z := by
    have h := hz; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h; exact sub_eq_zero.1 h
  set T : Matrix (Fin 4) (Fin 4) K :=
    !![-1, 0, p 0, 0; 0, -1, p 1, 0; 0, 0, p 2, 0; 0, 0, 0, 1] with hT
  have hAS : A * S0 = S0 * T := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hs : ∀ (v : Fin 4 → K), S0 *ᵥ v = v 0 • e3 + v 1 • e4 + v 2 • w3 + v 3 • z := by
      intro v; rw [hS0, colMat4_mulVec]
    fin_cases j
    · simp only [Fin.zero_eta, hs, hT]
      simp [Matrix.mulVec_single_one, hAe3]
    · simp only [Fin.mk_one, hs, hT]
      simp [Matrix.mulVec_single_one, hAe4]
    · simp only [Fin.reduceFinMk, hs, hT]
      simp [Matrix.mulVec_single_one]
      rw [hp]; simp [hp3]
    · simp only [Fin.reduceFinMk, hs, hT]
      simp [Matrix.mulVec_single_one, hAz]
  have hdetT : T.det = p 2 := by
    simp [hT, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  have hdetS : IsUnit S0.det := (Matrix.isUnit_iff_isUnit_det _).1 hS0u
  have hp2 : p 2 = 1 := by
    have h := congrArg Matrix.det hAS
    rw [Matrix.det_mul, Matrix.det_mul, hdet, hdetT] at h
    have h2 : S0.det * p 2 = S0.det * 1 := by rw [← h]; ring
    exact mul_left_cancel₀ hdetS.ne_zero h2
  have hMw3 : (A - 1) *ᵥ w3 = p 0 • e3 + p 1 • e4 := by
    have h1 : A *ᵥ w3 = p 0 • e3 + p 1 • e4 + w3 := by
      rw [hp, hp3, hp2]; simp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1]; abel
  set e := p 0 • e3 + p 1 • e4 with he
  have heN : (A + 1) *ᵥ e = 0 := by
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, he3', he4']; simp
  have hMe : (A - 1) *ᵥ e = e := by rw [corner_M_eq hK, heN, zero_add]
  have hq : (A - 1) *ᵥ ((A - 1) *ᵥ w3 - w3) = 0 := by
    rw [Matrix.mulVec_sub, hMw3, hMe, sub_self]
  obtain ⟨t, ht⟩ := hzspan _ hq
  have hqW : (A - 1) *ᵥ w3 - w3 ∈ W := W.sub_mem (hmemW _) hw3W
  have ht0 : t = 0 := by
    by_contra h
    apply hzW
    have : z = t⁻¹ • ((A - 1) *ᵥ w3 - w3) := by
      rw [ht, smul_smul, inv_mul_cancel₀ h, one_smul]
    rw [this]
    exact W.smul_mem _ hqW
  rw [ht0, zero_smul] at ht
  have h5 : (A - 1) *ᵥ w3 = w3 := sub_eq_zero.1 ht
  apply hw3N
  have := corner_M_eq hK A w3
  rw [h5] at this
  have h6 : (A + 1) *ᵥ w3 + w3 = w3 := this.symm
  exact add_eq_right.1 h6


/-- the normal form `J₂(1) ⊕ (-1) I₂` -/
@[expose] def cornerNF : Matrix (Fin 4) (Fin 4) K :=
  !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]

theorem corner_basis (hK : Fintype.card K = 3) (A : Matrix (Fin 4) (Fin 4) K)
    (hdet : A.det = 1) (hρ : (A - 1).rank = 3) (hN : (A + 1).rank = 2) :
    ∃ S : Matrix (Fin 4) (Fin 4) K, IsUnit S.det ∧ A * S = S * cornerNF := by
  set E : Submodule K (Fin 4 → K) := LinearMap.ker (A + 1).mulVecLin with hE
  have hEdim : finrank K E = 2 := by
    have := finrank_ker_mulVec (A + 1)
    rw [hE]; omega
  have hmemE : ∀ x, x ∈ E ↔ (A + 1) *ᵥ x = 0 := fun x => by
    rw [hE, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hKdim : finrank K (LinearMap.ker (A - 1).mulVecLin) = 1 := by
    have := finrank_ker_mulVec (A - 1)
    omega
  obtain ⟨zz, hzz0, hzz⟩ := finrank_eq_one_iff'.1 hKdim
  set z : Fin 4 → K := zz.1 with hzdef
  have hz0 : z ≠ 0 := fun h => hzz0 (Subtype.ext h)
  have hz : (A - 1) *ᵥ z = 0 := by
    have := zz.2; rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
  have hzspan : ∀ k, (A - 1) *ᵥ k = 0 → ∃ t : K, k = t • z := by
    intro k hk
    obtain ⟨c, hc⟩ := hzz ⟨k, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hk⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩
  obtain ⟨y, hy⟩ := corner_exists_y hK A hdet hρ hN z hz0 hz hzspan
  obtain ⟨e3, he3, e4, he4, hind⟩ := exists_indep_pair E (by omega)
  have he3' := (hmemE e3).1 he3
  have he4' := (hmemE e4).1 he4
  have hMe : ∀ e, (A + 1) *ᵥ e = 0 → (A - 1) *ᵥ e = e := by
    intro e he; rw [corner_M_eq hK, he, zero_add]
  have hzE : ∀ t : K, t ≠ 0 → ∀ e ∈ E, t • z ≠ e := by
    intro t ht e he hte
    have h1 : (A + 1) *ᵥ (t • z) = 0 := by rw [hte]; exact (hmemE e).1 he
    have h2 : (A - 1) *ᵥ (t • z) = 0 := by rw [Matrix.mulVec_smul, hz, smul_zero]
    have h3 := corner_M_eq hK A (t • z)
    rw [h1, h2, zero_add] at h3
    have : t • z = 0 := h3.symm
    rcases smul_eq_zero.1 this with h | h
    · exact ht h
    · exact hz0 h
  have hind4 : ∀ a b c d : K, a • z + b • y + c • e3 + d • e4 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
    intro a b c d h
    have h1 : (A - 1) *ᵥ (a • z + b • y + c • e3 + d • e4) = 0 := by rw [h]; simp
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, hz, hy, hMe e3 he3', hMe e4 he4'] at h1
    simp only [smul_zero, zero_add] at h1
    have hb : b = 0 := by
      by_contra hb
      refine hzE b hb (-(c • e3 + d • e4)) ?_ ?_
      · exact E.neg_mem (E.add_mem (E.smul_mem _ he3) (E.smul_mem _ he4))
      · rw [eq_neg_iff_add_eq_zero, ← add_assoc]; exact h1
    subst hb
    simp only [zero_smul, zero_add] at h1 h
    obtain ⟨hc, hd⟩ := hind c d h1
    subst hc; subst hd
    simp only [zero_smul, add_zero] at h
    rcases smul_eq_zero.1 h with ha | ha
    · exact ⟨ha, rfl, rfl, rfl⟩
    · exact absurd ha hz0
  refine ⟨colMat4 z y e3 e4, (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_colMat4 z y e3 e4 hind4), ?_⟩
  have hAe3 : A *ᵥ e3 = -e3 := by
    have : A *ᵥ e3 + e3 = 0 := by
      have h := he3'; rw [Matrix.add_mulVec, Matrix.one_mulVec] at h; exact h
    exact eq_neg_of_add_eq_zero_left this
  have hAe4 : A *ᵥ e4 = -e4 := by
    have : A *ᵥ e4 + e4 = 0 := by
      have h := he4'; rw [Matrix.add_mulVec, Matrix.one_mulVec] at h; exact h
    exact eq_neg_of_add_eq_zero_left this
  have hAz : A *ᵥ z = z := by
    have h := hz; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h; exact sub_eq_zero.1 h
  have hAy : A *ᵥ y = y + z := by
    have h := hy; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h
    rw [← h]; abel
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, colMat4_mulVec, colMat4_mulVec]
  fin_cases j
  · simp [cornerNF, Matrix.mulVec_single_one, hAz]
  · simp [cornerNF, Matrix.mulVec_single_one, hAy]; abel
  · simp [cornerNF, Matrix.mulVec_single_one, hAe3]
  · simp [cornerNF, Matrix.mulVec_single_one, hAe4]

end CFSG.LeanEval.Ore.F3
