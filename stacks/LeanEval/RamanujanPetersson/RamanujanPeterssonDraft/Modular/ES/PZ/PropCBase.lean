module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Region
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.FormStab

set_option maxSynthPendingDepth 3

/-!
# `PMConj` API and finite-sum helpers for (C)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-! ### `PMConj` basics -/


/-- conjugation by `γ ∈ SL₂(ℤ)`. -/
def cj (γ : SL2Z) (M : Mat2) : Mat2 := (γ⁻¹ : SL2Z).1 * M * γ.1

theorem cj_det (γ : SL2Z) (M : Mat2) : (cj γ M).det = M.det := by
  rw [cj, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
    Matrix.SpecialLinearGroup.det_coe]; simp

theorem cj_trace (γ : SL2Z) (M : Mat2) : (cj γ M).trace = M.trace := by
  unfold cj
  rw [Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]
  simp

theorem cj_neg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := by
  simp [cj]

theorem cj_neg_arg (γ : SL2Z) (M : Mat2) : cj γ (-M) = -cj γ M := cj_neg γ M

theorem cj_mul (γ δ : SL2Z) (M : Mat2) : cj δ (cj γ M) = cj (γ * δ) M := by
  simp [cj, mul_assoc]

theorem cj_one (M : Mat2) : cj 1 M = M := by simp [cj]

theorem pmConj_iff {M N : Mat2} : PMConj M N ↔ ∃ γ : SL2Z, N = cj γ M ∨ N = -cj γ M := Iff.rfl

theorem pmConj_refl (M : Mat2) : PMConj M M := ⟨1, Or.inl (cj_one M).symm⟩

theorem cj_cj_inv (γ : SL2Z) (M : Mat2) : cj γ⁻¹ (cj γ M) = M := by
  rw [cj_mul]; simp [cj_one]

theorem cj_inv_cj (γ : SL2Z) (M : Mat2) : cj γ (cj γ⁻¹ M) = M := by
  rw [cj_mul]; simp [cj_one]

theorem pmConj_det {M N : Mat2} (h : PMConj M N) : N.det = M.det := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact cj_det γ M
  · rw [Matrix.det_neg]; simpa using cj_det γ M

theorem pmConj_trace_sq {M N : Mat2} (h : PMConj M N) : N.trace ^ 2 = M.trace ^ 2 := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · rw [cj_trace]
  · rw [Matrix.trace_neg, neg_sq, cj_trace]

theorem pmConj_neg {M N : Mat2} : PMConj M (-N) ↔ PMConj M N := by
  simp only [pmConj_iff]
  constructor
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (neg_eq_iff_eq_neg.mp h)⟩
    · exact ⟨γ, Or.inl (neg_inj.mp h)⟩
  · rintro ⟨γ, h | h⟩
    · exact ⟨γ, Or.inr (by rw [h])⟩
    · exact ⟨γ, Or.inl (by rw [h, neg_neg])⟩

theorem pmConj_symm {M N : Mat2} (h : PMConj M N) : PMConj N M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨γ⁻¹, Or.inl (by rw [cj_cj_inv])⟩
  · refine pmConj_iff.mpr ⟨γ⁻¹, Or.inr ?_⟩
    rw [cj_neg, cj_cj_inv]; simp

theorem pmConj_trans {M N P : Mat2} (h : PMConj M N) (h' : PMConj N P) : PMConj M P := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h <;> obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h' <;>
    refine pmConj_iff.mpr ⟨γ * δ, ?_⟩
  · exact Or.inl (by rw [cj_mul])
  · exact Or.inr (by rw [cj_mul])
  · exact Or.inr (by rw [cj_neg, cj_mul])
  · exact Or.inl (by rw [cj_neg, cj_mul]; simp)

theorem pmConj_neg_left {M N : Mat2} : PMConj (-M) N ↔ PMConj M N := by
  simp only [pmConj_iff, cj_neg_arg]
  constructor <;> rintro ⟨γ, h⟩ <;> exact ⟨γ, by rcases h with h | h <;> simp [h]⟩

theorem cj_scalar {M : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (γ : SL2Z) :
    cj γ M = M := by
  obtain ⟨h1, h2, h3⟩ := hM
  have : M = M 0 0 • (1 : Mat2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  rw [this]
  simp only [cj, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp

theorem pmConj_scalar {M N : Mat2} (hM : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) (h : PMConj M N) :
    N = M ∨ N = -M := by
  obtain ⟨γ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact Or.inl (cj_scalar hM γ)
  · exact Or.inr (by rw [cj_scalar hM γ])

/-- conjugating by `γ ∈ SL₂(ℤ)` preserves the class. -/
theorem pmConj_conj {M N : Mat2} (h : PMConj M N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    PMConj M ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * γ.1) := by
  obtain ⟨δ, rfl | rfl⟩ := pmConj_iff.mp h
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inl (by rw [← cj_mul]; rfl)⟩
  · exact pmConj_iff.mpr ⟨δ * γ, Or.inr (by rw [← cj_mul]; exact cj_neg γ (cj δ M))⟩

/-! ### Reduction of (C) to class sums of `E` and `H` -/

theorem finite_bdd (n : ℕ) : {N : Mat2 | ∀ i j, |N i j| ≤ n}.Finite := by
  have : {N : Mat2 | ∀ i j, |N i j| ≤ n} =
      Set.pi Set.univ (fun _ : Fin 2 => Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(n : ℤ)) n)) := by
    ext N
    simp only [Set.mem_setOf_eq, abs_le]
    exact ⟨fun h i _ j _ => h i j, fun h i j => h i (Set.mem_univ _) j (Set.mem_univ _)⟩
  rw [this]
  exact Set.Finite.pi (fun i => Set.Finite.pi (fun j => Set.finite_Icc _ _))

theorem supp_fin (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support g).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ => hg N (hs N h1) h2)

theorem supp_fin_neg (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) :
    (s ∩ Function.support (fun N => g (-N))).Finite :=
  (finite_bdd n).subset (fun N ⟨h1, h2⟩ i j => by
    have := hg (-N) (by simp [Matrix.det_neg, hs N h1]) h2 i j
    simpa using this)

theorem supp_fin_hat (g : Mat2 → ℚ) (n : ℕ)
    (hg : ∀ M : Mat2, M.det = n → g M ≠ 0 → ∀ i j, |M i j| ≤ n)
    (s : Set Mat2) (hs : ∀ N ∈ s, N.det = n) : (s ∩ Function.support (pzHat g)).Finite := by
  refine ((supp_fin g n hg s hs).union (supp_fin_neg g n hg s hs)).subset ?_
  rintro N ⟨h1, h2⟩
  by_cases h : g N = 0
  · right; refine ⟨h1, ?_⟩
    intro h'; apply h2; simp [pzHat, h, h']
  · exact Or.inl ⟨h1, h⟩

theorem pzHat_neg (g : Mat2 → ℚ) (N : Mat2) : pzHat g (-N) = pzHat g N := by
  simp [pzHat, add_comm]

/-- the class is closed under `N ↦ -N` -/
theorem finsum_class_neg (M₀ : Mat2) (g : Mat2 → ℚ) :
    ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g (-N) = ∑ᶠ N ∈ {N : Mat2 | PMConj M₀ N}, g N := by
  refine finsum_mem_eq_of_bijOn (fun N => -N) ⟨?_, ?_, ?_⟩ (fun _ _ => rfl)
  · intro N hN; exact pmConj_neg.mpr hN
  · intro a _ b _ h; exact neg_injective h
  · intro N hN; exact ⟨-N, pmConj_neg.mpr hN, neg_neg N⟩

theorem class_det {M₀ : Mat2} {n : ℕ} (hM₀ : M₀.det = n) :
    ∀ N ∈ {N : Mat2 | PMConj M₀ N}, N.det = n := fun _ h => (pmConj_det h).trans hM₀

theorem fm_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i + g i) = ∑ᶠ i ∈ s, f i + ∑ᶠ i ∈ s, g i := by
  simp only [finsum_mem_def]
  have h1 : (Function.support (s.indicator f)).Finite := by
    rw [Set.support_indicator]; exact hf
  have h2 : (Function.support (s.indicator g)).Finite := by
    rw [Set.support_indicator]; exact hg
  rw [← finsum_add_distrib h1 h2]
  congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]

theorem fm_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, f i - ∑ᶠ i ∈ s, g i := by
  have : ∑ᶠ i ∈ s, (f i - g i) = ∑ᶠ i ∈ s, (f i + (-g i)) := finsum_mem_congr rfl (fun i _ => sub_eq_add_neg _ _)
  rw [this, fm_add hf (by simpa [Function.support_neg] using hg)]
  have : ∑ᶠ i ∈ s, -g i = - ∑ᶠ i ∈ s, g i := by
    simp only [finsum_mem_def]
    rw [← finsum_neg_distrib]; congr 1; ext i
    by_cases hi : i ∈ s <;> simp [hi]
  rw [this, sub_eq_add_neg]

theorem fm_congr_supp {α : Type*} {s t : Set α} {f : α → ℚ}
    (h : s ∩ Function.support f = t ∩ Function.support f) :
    ∑ᶠ i ∈ s, f i = ∑ᶠ i ∈ t, f i := by
  simp only [finsum_mem_def]
  congr 1; ext i
  by_cases hf : f i = 0
  · simp [Set.indicator, hf]
  · have : i ∈ s ↔ i ∈ t := by
      have := Set.ext_iff.mp h i
      simpa [hf] using this
    by_cases hi : i ∈ s
    · simp [hi, this.mp hi]
    · simp [hi, show i ∉ t from fun h' => hi (this.mpr h')]

theorem FS_add {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i + g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)

theorem FS_sub {α : Type*} {s : Set α} {f g : α → ℚ} (hf : (s ∩ Function.support f).Finite)
    (hg : (s ∩ Function.support g).Finite) :
    (s ∩ Function.support (fun i => f i - g i)).Finite :=
  (hf.union hg).subset (fun i ⟨hs, h⟩ => by
    by_cases h' : f i = 0
    · right; exact ⟨hs, fun h'' => h (by simp [h', h''])⟩
    · exact Or.inl ⟨hs, h'⟩)

theorem fm_neg {α : Type*} {s : Set α} (f : α → ℚ) :
    ∑ᶠ i ∈ s, -f i = -∑ᶠ i ∈ s, f i := by
  simp only [finsum_mem_def]
  rw [← finsum_neg_distrib]; congr 1; ext i
  by_cases hi : i ∈ s <;> simp [hi]

end RamanujanPetersson
