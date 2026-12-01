module

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SU.Model

/-!
# Siegel–Bruhat decomposition `UH = L · R⁺ R⁻ R⁺` (node `wSU-bruhat`)

Plan (no Witt theorem needed): for `g = [[A,B],[C,D]]` find a skew-hermitian `s` with `A + sC`
invertible (rank-one descent: while `M = A + sC` is singular pick `x ∈ ker M`; `Cx ≠ 0` since
`[A;C]` is injective; pick `z ∉ im M` with `z*Cx ≠ 0` and replace `s` by `s + τ z z*`, `τ` of trace
zero; the kernel strictly shrinks).  Then `u(s) g = l(T) · diag(A', A'^{-*}) · u(S₂)` with
`T = C A'⁻¹`, `S₂ = A'⁻¹ B'` skew-hermitian by unitarity.
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open Matrix CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem isUnit_det_of_inj {M : Matrix ι ι F} (h : ∀ x, M *ᵥ x = 0 → x = 0) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  exact hv (h v hMv)

/-- `z* v = ∑ σ(zᵢ) vᵢ`. -/
@[expose] def phi (σ : F ≃+* F) (z v : ι → F) : F := ∑ i, σ (z i) * v i

/-- The subspace `{z | z* y = 0}`. -/
def perpSub (σ : F ≃+* F) (y : ι → F) : Submodule F (ι → F) where
  carrier := {z | phi σ z y = 0}
  zero_mem' := by simp [phi]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, phi] at *
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c z hz := by
    simp only [Set.mem_setOf_eq, phi] at *
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum, hz, mul_zero]

theorem exists_not_mem_of_ne_top {V : Type*} [AddCommGroup V] [Module F V] {P Q : Submodule F V}
    (hP : P ≠ ⊤) (hQ : Q ≠ ⊤) : ∃ z, z ∉ P ∧ z ∉ Q := by
  obtain ⟨a, haP⟩ : ∃ a, a ∉ P := by
    by_contra h; push Not at h; exact hP (eq_top_iff.2 fun x _ => h x)
  obtain ⟨b, hbQ⟩ : ∃ b, b ∉ Q := by
    by_contra h; push Not at h; exact hQ (eq_top_iff.2 fun x _ => h x)
  by_cases h1 : a ∈ Q
  · by_cases h2 : b ∈ P
    · refine ⟨a + b, fun h => haP ?_, fun h => hbQ ?_⟩
      · have := P.sub_mem h h2
        simpa using this
      · have := Q.sub_mem h h1
        simpa using this
    · exact ⟨b, h2, hbQ⟩
  · exact ⟨a, haP, h1⟩

/-- One step of the descent. -/
theorem skew_descent (hσ : IsUnitaryInvolution σ) (A C : Matrix ι ι F)
    (hAC : ∀ x : ι → F, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (S : skew σ ι) {x : ι → F}
    (hx0 : x ≠ 0) (hx : (A + (S : Matrix ι ι F) * C) *ᵥ x = 0) :
    ∃ S' : skew σ ι, LinearMap.ker (Matrix.mulVecLin (A + (S' : Matrix ι ι F) * C)) <
      LinearMap.ker (Matrix.mulVecLin (A + (S : Matrix ι ι F) * C)) := by
  set M : Matrix ι ι F := A + (S : Matrix ι ι F) * C with hM
  set y : ι → F := C *ᵥ x with hy
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx0
    have hCx : C *ᵥ x = 0 := h0
    apply hAC x _ hCx
    have : A *ᵥ x = M *ᵥ x - (S : Matrix ι ι F) *ᵥ (C *ᵥ x) := by
      rw [hM, add_mulVec, Matrix.mulVec_mulVec]; abel
    rw [this, hx, hCx]; simp
  have hP : LinearMap.range (Matrix.mulVecLin M) ≠ ⊤ := by
    intro h
    have hs : Function.Surjective (Matrix.mulVecLin M) := LinearMap.range_eq_top.1 h
    have hi := LinearMap.injective_iff_surjective.2 hs
    exact hx0 (hi (by simpa using hx))
  have hQ : perpSub σ y ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy0
    intro h
    have : (Pi.single i (1 : F) : ι → F) ∈ perpSub σ y := by rw [h]; trivial
    change phi σ (Pi.single i (1 : F)) y = 0 at this
    simp only [phi] at this
    rw [Finset.sum_eq_single i] at this
    · simp at this; exact hi this
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  obtain ⟨z, hzP, hzQ⟩ := exists_not_mem_of_ne_top hP hQ
  obtain ⟨τ, hτ0, hτ⟩ := hσ.exists_traceZero
  let H : Matrix ι ι F := Matrix.vecMulVec z (fun i => σ (z i))
  have hH : cj σ H = H := by
    ext i j; simp [H, Matrix.vecMulVec_apply, hσ.invol, mul_comm]
  have hHv : ∀ v, H *ᵥ v = phi σ z v • z := by
    intro v; ext i
    simp [H, Matrix.mulVec, dotProduct, phi, Matrix.vecMulVec_apply, Finset.sum_mul,
      Finset.mul_sum, mul_comm, mul_left_comm]
  let S' : skew σ ι := ⟨(S : Matrix ι ι F) + τ • H, by
    rw [mem_skew, cj_add, cj_smul, hH, (mem_skew σ).1 S.2]
    have : σ τ = -τ := by linear_combination hτ
    rw [this]; simp [neg_smul, add_comm]⟩
  have hMu : ∀ u, (A + (S' : Matrix ι ι F) * C) *ᵥ u =
      M *ᵥ u + (τ * phi σ z (C *ᵥ u)) • z := by
    intro u
    have : A + (S' : Matrix ι ι F) * C = M + τ • (H * C) := by
      simp only [S', hM, add_mul, smul_mul_assoc]; abel
    rw [this, add_mulVec, smul_mulVec, ← Matrix.mulVec_mulVec, hHv, smul_smul]
  refine ⟨S', ?_⟩
  rw [SetLike.lt_iff_le_and_exists]
  constructor
  · intro u hu
    rw [LinearMap.mem_ker] at hu ⊢
    simp only [Matrix.mulVecLin_apply] at hu ⊢
    rw [hMu] at hu
    by_cases hφ : phi σ z (C *ᵥ u) = 0
    · rw [hφ, mul_zero, zero_smul, add_zero] at hu; exact hu
    · exfalso
      apply hzP
      have hc : τ * phi σ z (C *ᵥ u) ≠ 0 := mul_ne_zero hτ0 hφ
      have h1 : (τ * phi σ z (C *ᵥ u)) • z = -(M *ᵥ u) := eq_neg_of_add_eq_zero_right hu
      have : z = (-(τ * phi σ z (C *ᵥ u))⁻¹) • (M *ᵥ u) := by
        rw [neg_smul, ← smul_neg, ← h1, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ ⟨u, rfl⟩
  · refine ⟨x, ?_, ?_⟩
    · rw [LinearMap.mem_ker]; exact hx
    · rw [LinearMap.mem_ker]
      simp only [Matrix.mulVecLin_apply]
      rw [hMu, hx, zero_add]
      intro h
      have hφ : phi σ z (C *ᵥ x) ≠ 0 := hzQ
      have hz0 : z ≠ 0 := fun h0 => hzP (h0 ▸ Submodule.zero_mem _)
      rcases smul_eq_zero.1 h with h | h
      · exact mul_ne_zero hτ0 hφ h
      · exact hz0 h

/-- Rank-one descent: for `[A;C]` injective there is a skew-hermitian `S` with `A + S C` invertible.
-/
theorem exists_skew_nonsing (hσ : IsUnitaryInvolution σ) (A C : Matrix ι ι F)
    (hAC : ∀ x : ι → F, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    ∃ S : skew σ ι, IsUnit (A + (S : Matrix ι ι F) * C).det := by
  have key : ∀ k : ℕ, ∀ S : skew σ ι,
      Module.finrank F (LinearMap.ker (Matrix.mulVecLin (A + (S : Matrix ι ι F) * C))) ≤ k →
        ∃ S' : skew σ ι, IsUnit (A + (S' : Matrix ι ι F) * C).det := by
    intro k
    induction k with
    | zero =>
      intro S hS
      refine ⟨S, isUnit_det_of_inj fun x hx => ?_⟩
      have h0 : Module.finrank F (LinearMap.ker (Matrix.mulVecLin (A + (S : Matrix ι ι F) * C))) =
        0 :=
        Nat.le_zero.1 hS
      have hb := Submodule.finrank_eq_zero.1 h0
      have : x ∈ LinearMap.ker (Matrix.mulVecLin (A + (S : Matrix ι ι F) * C)) := by
        rw [LinearMap.mem_ker]; exact hx
      rw [hb] at this
      simpa using this
    | succ k ih =>
      intro S hS
      by_cases hu : IsUnit (A + (S : Matrix ι ι F) * C).det
      · exact ⟨S, hu⟩
      · rw [isUnit_iff_ne_zero, not_not] at hu
        obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hu
        obtain ⟨S', hlt⟩ := skew_descent hσ A C hAC S hx0 hx
        exact ih S' (by have := Submodule.finrank_lt_finrank_of_lt hlt; omega)
  exact key _ 0 le_rfl

theorem J_mul_J : (J : Matrix (ι ⊕ ι) (ι ⊕ ι) F) * J = 1 := by
  simp [J, fromBlocks_multiply, fromBlocks_one]

/-- The block relations of an element of `UH`. -/
theorem UH.blocks (g : UH σ ι) :
    cj σ (UH.mat g).toBlocks₁₁ * (UH.mat g).toBlocks₂₁ +
        cj σ (UH.mat g).toBlocks₂₁ * (UH.mat g).toBlocks₁₁ = 0 ∧
      cj σ (UH.mat g).toBlocks₁₁ * (UH.mat g).toBlocks₂₂ +
        cj σ (UH.mat g).toBlocks₂₁ * (UH.mat g).toBlocks₁₂ = 1 ∧
      (UH.mat g).toBlocks₁₁ * cj σ (UH.mat g).toBlocks₁₂ +
        (UH.mat g).toBlocks₁₂ * cj σ (UH.mat g).toBlocks₁₁ = 0 := by
  set M := UH.mat g with hMdef
  have hM : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (fromBlocks_toBlocks M).symm
  have h1 : cj σ M * J * M = J := UH.cj_J_mul g
  have hN : (J * cj σ M * J) * M = 1 := by
    calc (J * cj σ M * J) * M = J * (cj σ M * J * M) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, J_mul_J]
  have hN' : M * (J * cj σ M * J) = 1 := mul_eq_one_comm.1 hN
  have h2 : M * J * cj σ M = J := by
    calc M * J * cj σ M = (M * (J * cj σ M * J)) * J := by
          simp only [Matrix.mul_assoc, J_mul_J, Matrix.mul_one]
      _ = J := by rw [hN', Matrix.one_mul]
  rw [hM] at h1 h2
  simp only [J, cj_fromBlocks, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, zero_add, add_zero] at h1 h2
  have e1 := congrArg Matrix.toBlocks₁₁ h1
  have e2 := congrArg Matrix.toBlocks₁₂ h1
  have e3 := congrArg Matrix.toBlocks₁₁ h2
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm]; exact e1
  · rw [add_comm]; exact e2
  · rw [add_comm]; exact e3

/-- `g = l(T) ℓ(a) u(S₂)` when the top-left block is invertible. -/
theorem bruhat_aux (hσ : IsUnitaryInvolution σ) (g : UH σ ι)
    (hA : IsUnit (UH.mat g).toBlocks₁₁.det) :
    ∃ (a : GL ι F) (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det)
      (T S₂ : skew σ ι), g = lMi σ T * levi hσ a h * uPl σ S₂ := by
  obtain ⟨hc, hd, hb⟩ := UH.blocks g
  set M := UH.mat g with hMdef
  set A := M.toBlocks₁₁ with hAdef
  set B := M.toBlocks₁₂ with hBdef
  set C := M.toBlocks₂₁ with hCdef
  set D := M.toBlocks₂₂ with hDdef
  have hM : M = fromBlocks A B C D := (fromBlocks_toBlocks M).symm
  have hdet0 : A.det ≠ 0 := hA.ne_zero
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  set Ai := A⁻¹ with hAi
  have hcAi : cj σ A * cj σ Ai = 1 := by rw [← cj_mul, hAiA, cj_one]
  have hcAi' : cj σ Ai * cj σ A = 1 := by rw [← cj_mul, hAAi, cj_one]
  -- T and S₂
  have hT : cj σ (C * Ai) = -(C * Ai) := by
    have : cj σ (C * Ai) + C * Ai = 0 := by
      have e : cj σ (C * Ai) + C * Ai =
          cj σ Ai * (cj σ A * C + cj σ C * A) * Ai := by
        have : cj σ Ai * (cj σ A * C + cj σ C * A) * Ai =
            (cj σ Ai * cj σ A) * C * Ai + cj σ Ai * cj σ C * (A * Ai) := by noncomm_ring
        rw [this, hcAi', hAAi, cj_mul, Matrix.one_mul, Matrix.mul_one, add_comm]
      rw [e, hc]; simp
    exact eq_neg_of_add_eq_zero_left this
  have hS : cj σ (Ai * B) = -(Ai * B) := by
    have : cj σ (Ai * B) + Ai * B = 0 := by
      have e : cj σ (Ai * B) + Ai * B =
          Ai * (A * cj σ B + B * cj σ A) * cj σ Ai := by
        have : Ai * (A * cj σ B + B * cj σ A) * cj σ Ai =
            (Ai * A) * cj σ B * cj σ Ai + Ai * B * (cj σ A * cj σ Ai) := by noncomm_ring
        rw [this, hAiA, hcAi, cj_mul]; simp [add_comm]
      rw [e, hb]; simp
    exact eq_neg_of_add_eq_zero_left this
  have hD : D = C * Ai * B + cj σ Ai := by
    have h1 : cj σ A * (D - C * Ai * B) = 1 := by
      have : cj σ A * C * Ai * B = - (cj σ C * A * Ai * B) := by
        have := congrArg (fun X => X * Ai * B) (eq_neg_of_add_eq_zero_left hc)
        simpa [Matrix.mul_assoc] using this
      calc cj σ A * (D - C * Ai * B) = cj σ A * D - cj σ A * C * Ai * B := by
            simp only [Matrix.mul_sub, Matrix.mul_assoc]
        _ = cj σ A * D + cj σ C * B := by
            rw [this]; simp [Matrix.mul_assoc, hAAi, sub_neg_eq_add]
        _ = 1 := hd
    have : D - C * Ai * B = cj σ Ai := by
      calc D - C * Ai * B = (cj σ Ai * cj σ A) * (D - C * Ai * B) := by rw [hcAi', Matrix.one_mul]
        _ = cj σ Ai * (cj σ A * (D - C * Ai * B)) := by rw [Matrix.mul_assoc]
        _ = cj σ Ai := by rw [h1, Matrix.mul_one]
    rw [← this]; abel
  let a : GL ι F := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet0
  have ha : (a : Matrix ι ι F) = A := rfl
  have hainv : ((a⁻¹ : GL ι F) : Matrix ι ι F) = Ai := by
    rw [Matrix.coe_units_inv, ha]
  have hfac : M = fromBlocks 1 0 (C * Ai) 1 * leviMat σ a * fromBlocks 1 (Ai * B) 0 1 := by
    rw [leviMat, ha, hainv]
    simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one,
      Matrix.one_mul,
      add_zero, zero_add]
    rw [hM, hD]
    refine (fromBlocks_inj).2 ⟨?_, ?_, ?_, ?_⟩
    · rfl
    · rw [← Matrix.mul_assoc, hAAi, Matrix.one_mul]
    · rw [Matrix.mul_assoc, hAiA, Matrix.mul_one]
    · simp [Matrix.mul_assoc, add_comm, ← Matrix.mul_assoc A, hAAi]
  have hdetAi : Ai.det = (A.det)⁻¹ := by
    have : A.det * Ai.det = 1 := by rw [← det_mul, hAAi, det_one]
    exact eq_inv_of_mul_eq_one_right this
  have hh : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det := by
    have h1 : M.det = 1 := UH.det_mat g
    rw [hfac, det_mul, det_mul, leviMat, hainv] at h1
    rw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_cj, hdetAi] at h1
    simp only [det_one, one_mul, mul_one, map_inv₀] at h1
    rw [ha]
    have hd0 : σ A.det ≠ 0 := by simpa using hdet0
    field_simp at h1
    rw [ha] at h1
    exact h1.symm
  refine ⟨a, hh, ⟨C * Ai, (mem_skew σ).2 hT⟩, ⟨Ai * B, (mem_skew σ).2 hS⟩, ?_⟩
  apply UH.ext_mat
  rw [UH.mat_mul, UH.mat_mul, lMi_mat, levi_mat, uPl_mat]
  exact hfac

/-- **Bruhat decomposition for the Siegel parabolic**: `g = ℓ(a) · u(S₁) · l(T) · u(S₂)`. -/
theorem bruhat (hσ : IsUnitaryInvolution σ) (g : UH σ ι) :
    ∃ (a : GL ι F) (h : σ (a : Matrix ι ι F).det = (a : Matrix ι ι F).det)
      (S₁ T S₂ : skew σ ι), g = levi hσ a h * uPl σ S₁ * lMi σ T * uPl σ S₂ := by
  set M := UH.mat g with hMdef
  have hM : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ :=
    (fromBlocks_toBlocks M).symm
  have hdet : M.det ≠ 0 := by rw [UH.det_mat g]; exact one_ne_zero
  have hAC : ∀ x : ι → F, M.toBlocks₁₁ *ᵥ x = 0 → M.toBlocks₂₁ *ᵥ x = 0 → x = 0 := by
    intro x h1 h2
    have h3 : M *ᵥ (Sum.elim x 0) = 0 := by
      rw [hM, fromBlocks_mulVec]
      simp [h1, h2]
    have h4 := Matrix.eq_zero_of_mulVec_eq_zero hdet h3
    ext i
    simpa using congrFun h4 (Sum.inl i)
  obtain ⟨s, hs⟩ := exists_skew_nonsing hσ _ _ hAC
  set g' : UH σ ι := uPl σ s * g with hg'
  have hA' : IsUnit (UH.mat g').toBlocks₁₁.det := by
    have : (UH.mat g').toBlocks₁₁ = M.toBlocks₁₁ + (s : Matrix ι ι F) * M.toBlocks₂₁ := by
      rw [hg', UH.mat_mul, uPl_mat, ← hMdef, hM, fromBlocks_multiply]
      simp
    rw [this]; exact hs
  obtain ⟨a, h, T, S₂, hg''⟩ := bruhat_aux hσ g' hA'
  have hg : g = uPl σ (-s) * (lMi σ T * levi hσ a h * uPl σ S₂) := by
    rw [← hg'', hg', ← mul_assoc, uPl_mul, neg_add_cancel, uPl_zero, one_mul]
  refine ⟨a, h, skewConj hσ (((a⁻¹ : GL ι F)) : Matrix ι ι F) (-s),
    skewConj' hσ (a : Matrix ι ι F) T,
    S₂, ?_⟩
  rw [hg]
  calc uPl σ (-s) * (lMi σ T * levi hσ a h * uPl σ S₂)
      = (uPl σ (-s) * (lMi σ T * levi hσ a h)) * uPl σ S₂ := by simp only [mul_assoc]
    _ = _ := by
      rw [lMi_mul_levi hσ a h T, ← mul_assoc, uPl_mul_levi hσ a h (-s)]

end NikolovSegal.Quasisimple.Width.SU
