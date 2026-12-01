module

public import LeanEval.Ore.Lie.F4.GaussSupp
public import LeanEval.Ore.Lie.F4.GaussH2Gen

/-!
# Support and nonvanishing of `F_j`, `E_j`; single-term commutators.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag}

theorem Ay_entry (j : Fin τ.rank) (ρ γ : Label τ) :
    ∃ c : ℤ, Ay τ j (posEquiv τ ρ) (posEquiv τ γ) = C c * X ^ (γ.weight - ρ.weight).toNat ∧
      (c ≠ 0 → ρ.weight ≤ γ.weight ∧
        γ.latticeWeight = ρ.latticeWeight + (γ.weight - ρ.weight) • (Pi.single j 1 : Fin τ.rank → ℤ)) := by
  have := MSy_yOp j γ
  have h2 := this ρ
  unfold Ay
  rw [natMat_apply_posEquiv]
  exact h2

theorem Ax_entry (j : Fin τ.rank) (ρ γ : Label τ) :
    ∃ c : ℤ, Ax τ j (posEquiv τ ρ) (posEquiv τ γ) = C c * X ^ (ρ.weight - γ.weight).toNat ∧
      (c ≠ 0 → γ.weight ≤ ρ.weight ∧
        ρ.latticeWeight = γ.latticeWeight + (ρ.weight - γ.weight) • (Pi.single j 1 : Fin τ.rank → ℤ)) := by
  have := MSx_xOp j γ
  have h2 := this ρ
  unfold Ax AxP
  rw [natMat_apply_posEquiv]
  exact h2

variable {K : Type} [Field K]

theorem Fsupp {j : Fin τ.rank} {ρ γ : Label τ} (h : Fmat τ K j (posEquiv τ ρ) (posEquiv τ γ) ≠ 0) :
    γ.weight = ρ.weight + 1 ∧
      γ.latticeWeight = ρ.latticeWeight + (Pi.single j 1 : Fin τ.rank → ℤ) := by
  obtain ⟨c, hc, hc'⟩ := Ay_entry j ρ γ
  have h1 : (((Ay τ j (posEquiv τ ρ) (posEquiv τ γ)).coeff 1 : ℤ) : K) ≠ 0 := h
  rw [hc, coeff_C_mul_X_pow] at h1
  by_cases hk : (1 : ℕ) = (γ.weight - ρ.weight).toNat
  · rw [if_pos hk] at h1
    have hc0 : c ≠ 0 := fun e => h1 (by simp [e])
    obtain ⟨h2, h3⟩ := hc' hc0
    have : γ.weight - ρ.weight = 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [h3, this, one_smul]
  · rw [if_neg hk] at h1; exact absurd (by simp) h1

theorem Esupp {j : Fin τ.rank} {ρ γ : Label τ} (h : Emat τ K j (posEquiv τ ρ) (posEquiv τ γ) ≠ 0) :
    ρ.weight = γ.weight + 1 ∧
      ρ.latticeWeight = γ.latticeWeight + (Pi.single j 1 : Fin τ.rank → ℤ) := by
  obtain ⟨c, hc, hc'⟩ := Ax_entry j ρ γ
  have h1 : (((Ax τ j (posEquiv τ ρ) (posEquiv τ γ)).coeff 1 : ℤ) : K) ≠ 0 := h
  rw [hc, coeff_C_mul_X_pow] at h1
  by_cases hk : (1 : ℕ) = (ρ.weight - γ.weight).toNat
  · rw [if_pos hk] at h1
    have hc0 : c ≠ 0 := fun e => h1 (by simp [e])
    obtain ⟨h2, h3⟩ := hc' hc0
    have : ρ.weight - γ.weight = 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [h3, this, one_smul]
  · rw [if_neg hk] at h1; exact absurd (by simp) h1

/-- Labels are determined by their (nonzero) lattice weight. -/
theorem label_eq_of_lw {ρ γ : Label τ} (h : ρ.latticeWeight = γ.latticeWeight)
    (h0 : ρ.latticeWeight ≠ 0) : ρ = γ := by
  rcases ρ with i | ⟨β, hβ⟩ <;> rcases γ with k | ⟨δ, hδ⟩
  · exact absurd rfl h0
  · exact absurd rfl h0
  · exact absurd (by simpa [Label.latticeWeight] using h : β = 0) hβ.ne_zero
  · simp only [Label.latticeWeight] at h
    subst h; rfl

theorem label_inl_of_lw_zero {ρ : Label τ} (h : ρ.latticeWeight = 0) : ∃ i, ρ = Sum.inl i := by
  rcases ρ with i | ⟨β, hβ⟩
  · exact ⟨i, rfl⟩
  · exact absurd (by simpa [Label.latticeWeight] using h : β = 0) hβ.ne_zero

section Comm
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem comm_single_left (A F : Matrix ι ι K) (r c a0 : ι) (h1 : ∀ x, F x c ≠ 0 → x = a0)
    (h2 : ∀ x, F r x ≠ 0 → A x c = 0) : (A * F - F * A) r c = A r a0 * F a0 c := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a0, Finset.sum_eq_zero (s := Finset.univ), sub_zero]
  · intro x _; by_cases hx : F r x = 0
    · simp [hx]
    · rw [h2 x hx, mul_zero]
  · intro x _ hx
    have : F x c = 0 := by by_contra hne; exact hx (h1 x hne)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ a0) h

theorem comm_single_right (A F : Matrix ι ι K) (r c a0 : ι) (h1 : ∀ x, F x c ≠ 0 → A r x = 0)
    (h2 : ∀ x, F r x ≠ 0 → x = a0) : (A * F - F * A) r c = -(F r a0 * A a0 c) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single a0 (s := Finset.univ) (f := fun x => F r x * A x c),
    Finset.sum_eq_zero (s := Finset.univ), zero_sub]
  · intro x _; by_cases hx : F x c = 0
    · simp [hx]
    · rw [h1 x hx, zero_mul]
  · intro x _ hx
    have : F r x = 0 := by by_contra hne; exact hx (h2 x hne)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ a0) h

theorem comm_witness (A F : Matrix ι ι K) (r c : ι) (h : (A * F - F * A) r c ≠ 0) :
    (∃ x, F x c ≠ 0 ∧ A r x ≠ 0) ∨ (∃ x, F r x ≠ 0 ∧ A x c ≠ 0) := by
  by_contra hcon
  push Not at hcon
  apply h
  simp only [Matrix.sub_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro x _
    by_cases hx : F r x = 0
    · simp [hx]
    · rw [hcon.2 x hx, mul_zero]
  · intro x _
    by_cases hx : F x c = 0
    · simp [hx]
    · rw [hcon.1 x hx, zero_mul]

end Comm

end CFSG.LeanEval.Ore.Chev
