module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Model

/-!
# The radical pair: abstract part (node `wSU-rad-pair`)

`Φ_a T = a T a* - T`.  Abstract lemma: if the rows of `a` indexed by the "pad" set `Z` are standard
basis rows and `ker Φ_a` is supported on `Z × Z`, then every skew-hermitian `S` vanishing on
`Z × Z` is `Φ_a T` for a skew-hermitian `T`.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `Φ_a T = a T a* - T`. -/
@[expose] def Phi (σ : F ≃+* F) (a T : Matrix κ κ F) : Matrix κ κ F := a * T * cj σ a - T

theorem Phi_add (a S T : Matrix κ κ F) : Phi σ a (S + T) = Phi σ a S + Phi σ a T := by
  simp only [Phi, Matrix.mul_add, Matrix.add_mul]; abel

theorem Phi_smul (a T : Matrix κ κ F) (c : F) : Phi σ a (c • T) = c • Phi σ a T := by
  simp only [Phi, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

theorem Phi_neg (a T : Matrix κ κ F) : Phi σ a (-T) = -Phi σ a T := by
  simp only [Phi, Matrix.mul_neg, Matrix.neg_mul, neg_sub_neg]; abel

theorem cj_Phi (hσ : IsUnitaryInvolution σ) (a T : Matrix κ κ F) :
    cj σ (Phi σ a T) = Phi σ a (cj σ T) := by
  simp only [Phi, cj_sub, cj_mul, cj_cj' hσ, Matrix.mul_assoc]

/-- The mask of the pad block. -/
@[expose] def mask (Z : κ → Prop) [DecidablePred Z] (T : Matrix κ κ F) : Matrix κ κ F :=
  Matrix.of fun i j => if Z i ∧ Z j then T i j else 0

theorem cj_mask (Z : κ → Prop) [DecidablePred Z] (T : Matrix κ κ F) :
    cj σ (mask Z T) = mask Z (cj σ T) := by
  ext i j
  by_cases h : Z i ∧ Z j
  · simp [mask, h, and_comm]
  · have : ¬ (Z j ∧ Z i) := fun h' => h h'.symm
    simp [mask, h, this]

theorem Phi_ZZ (Z : κ → Prop) (a T : Matrix κ κ F)
    (hrow : ∀ z, Z z → ∀ u, a z u = if z = u then 1 else 0) {i j : κ} (hi : Z i) (hj : Z j) :
    Phi σ a T i j = 0 := by
  simp only [Phi, Matrix.sub_apply, Matrix.mul_apply, cj_apply, hrow i hi, hrow j hj]
  simp [Finset.sum_ite_eq, mul_comm]

/-- `Φ_a + mask`. -/
@[expose] def Psi (σ : F ≃+* F) (a : Matrix κ κ F) (Z : κ → Prop) [DecidablePred Z] :
    Matrix κ κ F →ₗ[F] Matrix κ κ F where
  toFun T := Phi σ a T + mask Z T
  map_add' S T := by
    rw [Phi_add]
    ext i j
    by_cases h : Z i ∧ Z j <;> simp [mask, h] <;> ring
  map_smul' c T := by
    rw [Phi_smul]
    ext i j
    by_cases h : Z i ∧ Z j <;> simp [mask, h] <;> ring

theorem Psi_apply (a : Matrix κ κ F) (Z : κ → Prop) [DecidablePred Z] (T : Matrix κ κ F) :
    Psi σ a Z T = Phi σ a T + mask Z T := rfl

/-- (`wSU-rad-skew`) Skew-hermitian preimages. -/
theorem exists_skew_preimage (hσ : IsUnitaryInvolution σ) (Z : κ → Prop) [DecidablePred Z]
    (a : Matrix κ κ F) (hrow : ∀ z, Z z → ∀ u, a z u = if z = u then 1 else 0)
    (hker : ∀ T : Matrix κ κ F, Phi σ a T = 0 → ∀ i j, ¬ (Z i ∧ Z j) → T i j = 0)
    (S : Matrix κ κ F) (hS : S ∈ skew σ κ) (hSZ : ∀ i j, Z i → Z j → S i j = 0) :
    ∃ T ∈ skew σ κ, Phi σ a T = S := by
  have hinj : Function.Injective (Psi σ a Z) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro T hT
    rw [Psi_apply] at hT
    have h1 : ∀ i j, Z i → Z j → T i j = 0 := by
      intro i j hi hj
      have := congrFun (congrFun hT i) j
      simp [Phi_ZZ Z a T hrow hi hj, mask, hi, hj] at this
      exact this
    have h2 : mask Z T = 0 := by
      ext i j
      by_cases h : Z i ∧ Z j
      · simp [mask, h, h1 i j h.1 h.2]
      · simp [mask, h]
    rw [h2, add_zero] at hT
    ext i j
    by_cases h : Z i ∧ Z j
    · exact h1 i j h.1 h.2
    · exact hker T hT i j h
  have hsurj : Function.Surjective (Psi σ a Z) := LinearMap.injective_iff_surjective.1 hinj
  obtain ⟨T, hT⟩ := hsurj S
  have hT' : ∀ i j, Z i → Z j → T i j = 0 := by
    intro i j hi hj
    have := congrFun (congrFun hT i) j
    rw [Psi_apply] at this
    simp [Phi_ZZ Z a T hrow hi hj, mask, hi, hj, hSZ i j hi hj] at this
    exact this
  have hmask : mask Z T = 0 := by
    ext i j
    by_cases h : Z i ∧ Z j
    · simp [mask, h, hT' i j h.1 h.2]
    · simp [mask, h]
  have hPhi : Phi σ a T = S := by
    rw [Psi_apply, hmask, add_zero] at hT; exact hT
  have hskew : T ∈ skew σ κ := by
    have h1 : Psi σ a Z (-cj σ T) = S := by
      rw [Psi_apply, Phi_neg, ← cj_Phi hσ, hPhi]
      have : mask Z (-cj σ T) = - cj σ (mask Z T) := by
        rw [cj_mask]; ext i j; by_cases h : Z i ∧ Z j <;> simp [mask, h]
      rw [this, hmask, cj_zero, neg_zero, add_zero, (mem_skew σ).1 hS]; simp
    have := hinj (h1.trans hT.symm)
    rw [mem_skew]
    have h2 := congrArg (cj σ) this
    rw [cj_neg, cj_cj' hσ] at h2
    rw [← h2]
  exact ⟨T, hskew, hPhi⟩

theorem cj_submatrix {κ' : Type*} [Fintype κ'] (e : κ' ≃ κ) (T : Matrix κ κ F) :
    cj σ (T.submatrix e e) = (cj σ T).submatrix e e := by
  ext i j; simp

theorem Phi_submatrix {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ)
    (a T : Matrix κ κ F) :
    Phi σ (a.submatrix e e) (T.submatrix e e) = (Phi σ a T).submatrix e e := by
  unfold Phi
  rw [cj_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext i j; simp

theorem skew_submatrix {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ) {T : Matrix κ κ F}
    (hT : T ∈ skew σ κ) : T.submatrix e e ∈ skew σ κ' := by
  refine (mem_skew σ).2 ?_
  rw [cj_submatrix, (mem_skew σ).1 hT]; ext i j; simp

/-- The conclusion of `exists_radical_pair`, in terms of `Phi`. -/
@[expose] def RadPair (σ : F ≃+* F) (κ : Type*) [Fintype κ] [DecidableEq κ] : Prop :=
  ∃ a a' : GL κ F, (a : Matrix κ κ F).det = 1 ∧ (a' : Matrix κ κ F).det = 1 ∧
    ∀ S : Matrix κ κ F, S ∈ skew σ κ → ∃ T₁ T₂ : Matrix κ κ F, T₁ ∈ skew σ κ ∧ T₂ ∈ skew σ κ ∧
      S = Phi σ (a : Matrix κ κ F) T₁ + Phi σ (a' : Matrix κ κ F) T₂

theorem RadPair.of_equiv {κ' : Type*} [Fintype κ'] [DecidableEq κ'] (e : κ' ≃ κ)
    (h : RadPair σ κ) : RadPair σ κ' := by
  obtain ⟨a, a', ha, ha', hS⟩ := h
  have hdet : ∀ b : GL κ F, (b : Matrix κ κ F).det = 1 →
      ((b : Matrix κ κ F).submatrix e e).det ≠ 0 := by
    intro b hb; rw [det_submatrix_equiv_self]; rw [hb]; exact one_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet a ha),
    Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet a' ha'), ?_, ?_, ?_⟩
  · change ((a : Matrix κ κ F).submatrix e e).det = 1
    rw [det_submatrix_equiv_self, ha]
  · change ((a' : Matrix κ κ F).submatrix e e).det = 1
    rw [det_submatrix_equiv_self, ha']
  · intro S hSk
    obtain ⟨T₁, T₂, h1, h2, hE⟩ := hS (S.submatrix e.symm e.symm) (skew_submatrix e.symm hSk)
    refine ⟨T₁.submatrix e e, T₂.submatrix e e, skew_submatrix _ h1, skew_submatrix _ h2, ?_⟩
    change S = Phi σ ((a : Matrix κ κ F).submatrix e e) (T₁.submatrix e e) +
      Phi σ ((a' : Matrix κ κ F).submatrix e e) (T₂.submatrix e e)
    rw [Phi_submatrix, Phi_submatrix]
    ext i j
    have := congrFun (congrFun hE (e i)) (e j)
    simpa using this

theorem mask_sub (Z : κ → Prop) [DecidablePred Z] (S T : Matrix κ κ F) :
    mask Z (S - T) = mask Z S - mask Z T := by
  ext i j; by_cases h : Z i ∧ Z j <;> simp [mask, h]

theorem mask_neg (Z : κ → Prop) [DecidablePred Z] (S : Matrix κ κ F) :
    mask Z (-S) = -mask Z S := by
  ext i j; by_cases h : Z i ∧ Z j <;> simp [mask, h]

/-- (`wSU-rad-of-pad`) A matrix `a` with a pad set `Z` and a permutation `π` moving `Z` off itself
gives a radical pair. -/
theorem RadPair.of_pad (hσ : IsUnitaryInvolution σ) (a : GL κ F) (ha : (a : Matrix κ κ F).det = 1)
    (Z : κ → Prop) [DecidablePred Z] (π : κ ≃ κ) (hπ : ∀ i, Z i → ¬ Z (π.symm i))
    (hrow : ∀ z, Z z → ∀ u, (a : Matrix κ κ F) z u = if z = u then 1 else 0)
    (hker : ∀ T : Matrix κ κ F, Phi σ (a : Matrix κ κ F) T = 0 → ∀ i j, ¬ (Z i ∧ Z j) → T i j = 0) :
    RadPair σ κ := by
  have hdet : ((a : Matrix κ κ F).submatrix π π).det ≠ 0 := by
    rw [det_submatrix_equiv_self, ha]; exact one_ne_zero
  refine ⟨a, Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, ha, ?_, ?_⟩
  · change ((a : Matrix κ κ F).submatrix π π).det = 1
    rw [det_submatrix_equiv_self, ha]
  · intro S hS
    have hS' := (mem_skew σ).1 hS
    have hS₂ : mask Z S ∈ skew σ κ := by
      rw [mem_skew, cj_mask, hS', mask_neg]
    have hS₁ : S - mask Z S ∈ skew σ κ := (skew σ κ).sub_mem hS hS₂
    have hS₁Z : ∀ i j, Z i → Z j → (S - mask Z S) i j = 0 := by
      intro i j hi hj; simp [mask, hi, hj]
    obtain ⟨T₁, hT₁, hΦ₁⟩ := exists_skew_preimage hσ Z (a : Matrix κ κ F) hrow hker _ hS₁ hS₁Z
    have hS₂' : (mask Z S).submatrix π.symm π.symm ∈ skew σ κ := skew_submatrix _ hS₂
    have hS₂'Z : ∀ i j, Z i → Z j → ((mask Z S).submatrix π.symm π.symm) i j = 0 := by
      intro i j hi hj
      simp [mask, hπ i hi]
    obtain ⟨T₂', hT₂', hΦ₂⟩ := exists_skew_preimage hσ Z (a : Matrix κ κ F) hrow hker _ hS₂' hS₂'Z
    refine ⟨T₁, T₂'.submatrix π π, hT₁, skew_submatrix _ hT₂', ?_⟩
    change S = Phi σ (a : Matrix κ κ F) T₁ + Phi σ ((a : Matrix κ κ F).submatrix π π) (T₂'.submatrix π π)
    rw [Phi_submatrix, hΦ₁, hΦ₂]
    ext i j
    simp

end NikolovSegal.Quasisimple.Width.SU
