module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.RadPair

/-!
# The radical pair: the concrete `2 × 2` blocks (node `wSU-rad-conc`)
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {α : F}

/-- The companion matrix of `x² + αx + 1`. -/
@[expose] def bmat (α : F) : Matrix (Fin 2) (Fin 2) F := !![0, -1; 1, -α]

theorem det_bmat : (bmat α).det = 1 := by
  simp [bmat, det_fin_two]

/-- `Φ_b` is injective on `2 × 2` matrices when `σ α ≠ α`. -/
theorem bmat_phi_inj (hα : σ α ≠ α) (t : Fin 2 → Fin 2 → F)
    (h : ∀ i j, ∑ i', ∑ j', bmat α i i' * t i' j' * σ (bmat α j j') = t i j) :
    ∀ i j, t i j = 0 := by
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp [bmat, Fin.sum_univ_two] at h00 h01 h10 h11
  have hne : α - σ α ≠ 0 := sub_ne_zero.2 (Ne.symm hα)
  have e1 : (α - σ α) * t 1 1 = 0 := by linear_combination h10 - h01
  have t11 : t 1 1 = 0 := (mul_eq_zero.1 e1).resolve_left hne
  have t00 : t 0 0 = 0 := by rw [← h00, t11]
  have t01 : t 0 1 = - t 1 0 := by rw [t11] at h01; linear_combination -h01
  have e2 : (σ α - α) * t 1 0 = 0 := by
    rw [t11, t00, t01] at h11; linear_combination h11
  have hne' : σ α - α ≠ 0 := sub_ne_zero.2 hα
  have t10 : t 1 0 = 0 := (mul_eq_zero.1 e2).resolve_left hne'
  intro i j
  fin_cases i <;> fin_cases j <;> simp [t00, t10, t11, t01]

theorem bmat_sub_one_inj (hα : σ α ≠ α) (v : Fin 2 → F)
    (h : (bmat α).mulVec v = v) : v = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [bmat, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hα2 : α + 2 ≠ 0 := by
    intro h2
    apply hα
    have : α = -2 := by linear_combination h2
    rw [this, map_neg, map_ofNat]
  have e : (α + 2) * v 1 = 0 := by linear_combination -h0 - h1
  have v1 : v 1 = 0 := (mul_eq_zero.1 e).resolve_left hα2
  have v0 : v 0 = 0 := by rw [v1] at h0; simpa using h0.symm
  ext i; fin_cases i <;> simp [v0, v1]

section Model

variable {K E : Type*} [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E]

/-- `I_K ⊗ b`. -/
@[expose] def amat1 (α : F) (K : Type*) [Fintype K] [DecidableEq K] :
    Matrix (Fin 2 × K) (Fin 2 × K) F := Matrix.blockDiagonal (fun _ : K => bmat α)

theorem amat1_apply (i j : Fin 2) (k l : K) :
    amat1 α K (i, k) (j, l) = if k = l then bmat α i j else 0 := by
  simp [amat1, Matrix.blockDiagonal_apply]

theorem amat1_conj_apply (T : Matrix (Fin 2 × K) (Fin 2 × K) F) (i j : Fin 2) (k l : K) :
    (amat1 α K * T * cj σ (amat1 α K)) (i, k) (j, l) =
      ∑ i', ∑ j', bmat α i i' * T (i', k) (j', l) * σ (bmat α j j') := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, cj_apply, amat1_apply]
  simp [Finset.sum_ite_eq, mul_comm, mul_left_comm, Finset.mul_sum, Finset.sum_comm]
  simp only [apply_ite σ, map_zero, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

theorem amat1_mul_apply (T : Matrix (Fin 2 × K) E F) (i : Fin 2) (k : K) (e : E) :
    (amat1 α K * T) (i, k) e = ∑ j, bmat α i j * T (j, k) e := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, amat1_apply]
  simp [Finset.sum_ite_eq]

theorem amat1_mul_eq_self (hα : σ α ≠ α) (T : Matrix (Fin 2 × K) E F)
    (h : amat1 α K * T = T) : T = 0 := by
  ext ⟨i, k⟩ e
  have key : ∀ k e, (fun j => T (j, k) e) = 0 := by
    intro k e
    apply bmat_sub_one_inj hα
    ext i
    have := congrFun (congrFun h (i, k)) e
    rw [amat1_mul_apply] at this
    simpa [Matrix.mulVec, dotProduct] using this
  have := congrFun (key k e) i
  simpa using this

/-- The full matrix `diag(I ⊗ b, 1_E)`. -/
@[expose] def amat (α : F) (K E : Type*) [Fintype K] [DecidableEq K] [Fintype E] [DecidableEq E] :
    Matrix ((Fin 2 × K) ⊕ E) ((Fin 2 × K) ⊕ E) F := fromBlocks (amat1 α K) 0 0 1

theorem det_amat (α : F) : (amat α K E).det = 1 := by
  rw [amat, det_fromBlocks_zero₂₁, amat1, det_blockDiagonal]
  simp [det_bmat]

theorem amat1_phi_zero (hα : σ α ≠ α) (T : Matrix (Fin 2 × K) (Fin 2 × K) F)
    (h : amat1 α K * T * cj σ (amat1 α K) = T) : T = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  have := bmat_phi_inj hα (fun i' j' => T (i', k) (j', l)) (fun i j => by
    rw [← amat1_conj_apply, h]) i j
  simpa using this

theorem amat_ker (hσ : IsUnitaryInvolution σ) (hα : σ α ≠ α) (T : Matrix ((Fin 2 × K) ⊕ E) ((Fin 2 × K) ⊕ E) F)
    (h : Phi σ (amat α K E) T = 0) :
    ∀ i j, ¬ (i.isRight = true ∧ j.isRight = true) → T i j = 0 := by
  have hT : T = fromBlocks T.toBlocks₁₁ T.toBlocks₁₂ T.toBlocks₂₁ T.toBlocks₂₂ :=
    (fromBlocks_toBlocks T).symm
  have h' : amat α K E * T * cj σ (amat α K E) = T := sub_eq_zero.1 h
  rw [amat, hT] at h'
  simp only [cj_fromBlocks, cj_zero, cj_one, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at h'
  have e11 := congrArg Matrix.toBlocks₁₁ h'
  have e12 := congrArg Matrix.toBlocks₁₂ h'
  have e21 := congrArg Matrix.toBlocks₂₁ h'
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁] at e11 e12 e21
  have h11 := amat1_phi_zero hα _ e11
  have h12 := amat1_mul_eq_self hα _ e12
  have h21 : T.toBlocks₂₁ = 0 := by
    have : amat1 α K * cj σ T.toBlocks₂₁ = cj σ T.toBlocks₂₁ := by
      have h2 := congrArg (cj σ) e21
      rwa [cj_mul, cj_cj hσ.invol] at h2
    have h3 := amat1_mul_eq_self hα _ this
    have h4 := congrArg (cj σ) h3
    rwa [cj_cj hσ.invol, cj_zero] at h4
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · have := congrFun (congrFun h11 i) j
    simpa [Matrix.toBlocks₁₁] using this
  · have := congrFun (congrFun h12 i) j
    simpa [Matrix.toBlocks₁₂] using this
  · have := congrFun (congrFun h21 i) j
    simpa [Matrix.toBlocks₂₁] using this
  · exact absurd ⟨rfl, rfl⟩ hij

theorem radPair_model (hσ : IsUnitaryInvolution σ) (hα : σ α ≠ α)
    (π : Equiv.Perm ((Fin 2 × K) ⊕ E))
    (hπ : ∀ i : (Fin 2 × K) ⊕ E, i.isRight = true → ¬ ((π.symm i).isRight = true)) :
    RadPair σ ((Fin 2 × K) ⊕ E) := by
  have hdet : (amat α K E).det ≠ 0 := by rw [det_amat]; exact one_ne_zero
  refine RadPair.of_pad hσ (Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet) (det_amat α)
    (fun i => i.isRight = true) π hπ ?_ ?_
  · intro z hz u
    rcases z with z | z
    · simp at hz
    · rcases u with u | u
      · simp [amat]
      · simp [amat, Matrix.one_apply]
  · exact amat_ker hσ hα

end Model

/-- (`wSU-rad-card`) A radical pair exists on every index type with at least two elements. -/
theorem radPair_of_card (hσ : IsUnitaryInvolution σ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) : RadPair σ ι := by
  obtain ⟨α, hα⟩ := hσ.exists_ne
  set n := Fintype.card ι with hn
  rcases Nat.even_or_odd' n with ⟨k, hk | hk⟩
  · -- n = 2k
    have e : ι ≃ (Fin 2 × Fin k) ⊕ Empty :=
      Fintype.equivOfCardEq (by simp [hk, ← hn])
    refine RadPair.of_equiv e (radPair_model hσ hα (Equiv.refl _) ?_)
    intro i hi
    cases i with
    | inl _ => simp at hi
    | inr x => exact x.elim
  · -- n = 2k+1
    have hk1 : 1 ≤ k := by omega
    have e : ι ≃ (Fin 2 × Fin k) ⊕ Unit :=
      Fintype.equivOfCardEq (by simp [hk, ← hn])
    have hk0 : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨k₀⟩ := hk0
    refine RadPair.of_equiv e (radPair_model hσ hα
      (Equiv.swap (Sum.inr ()) (Sum.inl (0, k₀))) ?_)
    intro i hi
    cases i with
    | inl _ => simp at hi
    | inr x => simp

end NikolovSegal.Quasisimple.Width.SU
