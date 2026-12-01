module

public import LeanEval.Ore.Lie.POmegaMinus.SmallField.EscapeSel
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.EichTwo
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Escape, main case `um ≠ 1`: one Eichler move
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix CFSG.Open

variable {m : ℕ} {K : Type} [Field K]

theorem rank_ge_two_of_pair' {n : ℕ} (E : Matrix (Fin n) (Fin n) K) (a b : Fin n → K)
    (h : ∀ s t : K, s • (E *ᵥ a) + t • (E *ᵥ b) = 0 → s = 0 ∧ t = 0) : 2 ≤ E.rank := by
  have hli : LinearIndependent K ![E *ᵥ a, E *ᵥ b] := by
    rw [LinearIndependent.pair_iff]; exact h
  have h1 := finrank_span_eq_card hli
  simp only [Fintype.card_fin] at h1
  have h2 : Submodule.span K (Set.range ![E *ᵥ a, E *ᵥ b]) ≤ LinearMap.range E.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨a, rfl⟩
    · exact ⟨b, rfl⟩
  have := Submodule.finrank_mono h2
  rw [Matrix.rank]
  omega

theorem vecMulVec_mulVec_single {n : ℕ} (a b : Fin n → K) (j : Fin n) :
    Matrix.vecMulVec a b *ᵥ Pi.single j 1 = b j • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.single_apply, mul_comm]

/-- three vectors `a, x, a + x` are pairwise independent over `𝔽₂` when `a ≠ x`, both nonzero -/
theorem pair_indep (hK2 : Nat.card K = 2) {n : ℕ} (u v : Fin n → K) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : u ≠ v) : ∀ s t : K, s • u + t • v = 0 → s = 0 ∧ t = 0 := by
  intro s t h
  rcases eq_zero_or_one_of_card_two hK2 s with rfl | rfl <;>
    rcases eq_zero_or_one_of_card_two hK2 t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at h; exact absurd h hv
  · simp at h; exact absurd h hu
  · simp at h
    have h2 := char_two_of_card_two hK2
    exfalso; apply huv
    have : u = -v := eq_neg_of_add_eq_zero_left h
    rw [this]
    ext i
    simp only [Pi.neg_apply]
    have : v i + v i = 0 := by
      have : v i + v i = 2 * v i := by ring
      rw [this, h2, zero_mul]
    linear_combination (-1 : K) * this

/-- the rank of `a bᵀ + x ρᵀ` is `2` or `0` when `x ≠ a, ρ ∉ {0,b}` or `x = a, ρ = b` -/
theorem rank_ab_add (hK2 : Nat.card K = 2) (a b x ρ : Fin m → K) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (x ≠ a ∧ x ≠ 0 ∧ ρ ≠ 0 ∧ ρ ≠ b) ∨ (x = a ∧ ρ = b)) :
    (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ).rank ≠ 1 := by
  have h2 := char_two_of_card_two hK2
  have hsum : ∀ u v : Fin m → K, u + v = 0 → u = v := by
    intro u v huv
    ext i
    have := congrFun huv i
    simp only [Pi.add_apply, Pi.zero_apply] at this
    have h3 : u i = - v i := eq_neg_of_add_eq_zero_left this
    rw [h3]
    have : v i + v i = 0 := by
      have : v i + v i = 2 * v i := by ring
      rw [this, h2, zero_mul]
    linear_combination (-1 : K) * this
  have hcol : ∀ j : Fin m, (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ) *ᵥ Pi.single j 1 =
      b j • a + ρ j • x := by
    intro j
    rw [Matrix.add_mulVec, vecMulVec_mulVec_single, vecMulVec_mulVec_single]
  rcases h with ⟨hxa, hx0, hρ0, hρb⟩ | ⟨hxa', hρb'⟩
  · have hax : a ≠ x := fun h => hxa h.symm
    have hsx : a + x ≠ 0 := fun h => hax (hsum _ _ h)
    have hone : ∀ y : Fin m → K, y ≠ 0 → ∃ j, y j = 1 := by
      intro y hy
      by_contra hno
      push Not at hno
      apply hy
      ext j
      rcases eq_zero_or_one_of_card_two hK2 (y j) with h | h
      · exact h
      · exact absurd h (hno j)
    have key : ∀ j1 j2 : Fin m, ∀ u v : Fin m → K, u ≠ 0 → v ≠ 0 → u ≠ v →
        (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ) *ᵥ Pi.single j1 1 = u →
        (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ) *ᵥ Pi.single j2 1 = v →
        (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ).rank ≠ 1 := by
      intro j1 j2 u v hu hv huv e1 e2
      have := rank_ge_two_of_pair' (Matrix.vecMulVec a b + Matrix.vecMulVec x ρ)
        (Pi.single j1 1) (Pi.single j2 1) (by rw [e1, e2]; exact pair_indep hK2 u v hu hv huv)
      omega
    by_cases h1 : ∃ j, b j = 1 ∧ ρ j = 0
    · obtain ⟨j1, hb1, hρ1⟩ := h1
      by_cases h2' : ∃ j, b j = 0 ∧ ρ j = 1
      · obtain ⟨j2, hb2, hρ2⟩ := h2'
        exact key j1 j2 a x ha hx0 hax (by rw [hcol, hb1, hρ1]; simp)
          (by rw [hcol, hb2, hρ2]; simp)
      · obtain ⟨j3, hρ3⟩ := hone ρ hρ0
        have hb3 : b j3 = 1 := by
          rcases eq_zero_or_one_of_card_two hK2 (b j3) with h | h
          · exact absurd ⟨j3, h, hρ3⟩ h2'
          · exact h
        exact key j1 j3 a (a + x) ha hsx (fun h => hx0 (by
            have : x = 0 := by
              have := congrArg (fun z => z - a) h
              simpa using this.symm
            exact this)) (by rw [hcol, hb1, hρ1]; simp)
          (by rw [hcol, hb3, hρ3]; simp)
    · by_cases h2' : ∃ j, b j = 0 ∧ ρ j = 1
      · obtain ⟨j2, hb2, hρ2⟩ := h2'
        obtain ⟨j3, hb3⟩ := hone b hb
        have hρ3 : ρ j3 = 1 := by
          rcases eq_zero_or_one_of_card_two hK2 (ρ j3) with h | h
          · exact absurd ⟨j3, hb3, h⟩ h1
          · exact h
        exact key j2 j3 x (a + x) hx0 hsx (fun h => ha (by
            have : a = 0 := by
              have := congrArg (fun z => z - x) h
              simpa using this.symm
            exact this)) (by rw [hcol, hb2, hρ2]; simp)
          (by rw [hcol, hb3, hρ3]; simp [add_comm])
      · exfalso
        apply hρb
        ext j
        rcases eq_zero_or_one_of_card_two hK2 (b j) with h | h <;>
          rcases eq_zero_or_one_of_card_two hK2 (ρ j) with h' | h'
        · rw [h, h']
        · exact absurd ⟨j, h, h'⟩ h2'
        · exact absurd ⟨j, h, h'⟩ h1
        · rw [h, h']
  · rw [hxa', hρb']
    have : Matrix.vecMulVec a b + Matrix.vecMulVec a b = 0 := by
      ext i j
      simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
      have : a i * b j + a i * b j = 2 * (a i * b j) := by ring
      rw [this, h2, zero_mul]
    rw [this, Matrix.rank_zero]
    omega

theorem exists_vecMulVec_of_rank_eq_one (X : Matrix (Fin m) (Fin m) K) (h : X.rank = 1) :
    ∃ a b : Fin m → K, a ≠ 0 ∧ b ≠ 0 ∧ X = Matrix.vecMulVec a b := by
  have h1 : Module.finrank K (LinearMap.range X.mulVecLin) = 1 := h
  obtain ⟨v, hv0, hv⟩ := finrank_eq_one_iff'.1 h1
  have hcol : ∀ j : Fin m, ∃ c : K, c • (v : Fin m → K) = X *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨c, hc⟩ := hv ⟨X *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, by simpa using congrArg Subtype.val hc⟩
  choose c hc using hcol
  have hX : X = Matrix.vecMulVec (v : Fin m → K) c := by
    ext i j
    have := congrFun (hc j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one] at this
    rw [Matrix.vecMulVec_apply]
    have h3 : X.col j i = X i j := rfl
    rw [← h3, ← this, mul_comm]
  refine ⟨v, c, fun h' => hv0 (Subtype.ext h'), fun hc0 => ?_, hX⟩
  have : X = 0 := by rw [hX, hc0]; ext i j; simp [Matrix.vecMulVec_apply]
  rw [this, Matrix.rank_zero] at h
  omega

theorem vmv_mulVec {n : ℕ} (a b v : Fin n → K) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]

theorem vec_vmv {n : ℕ} (v a b : Fin n → K) :
    v ᵥ* Matrix.vecMulVec a b = (v ⬝ᵥ a) • b := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem vmv_mul {n : ℕ} (x τ : Fin n → K) (R : Matrix (Fin n) (Fin n) K) :
    Matrix.vecMulVec x τ * R = Matrix.vecMulVec x (τ ᵥ* R) := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
    mul_assoc]

theorem F_sym (h2 : (2 : K) = 0) (D : Matrix (Fin 2) (Fin m) K) (F : Matrix (Fin m) (Fin m) K)
    (h0 : ∀ x : Fin m → K, x ⬝ᵥ (F *ᵥ x) + QA 1 1 (D *ᵥ x) = 0) :
    F + Fᵀ = Dᵀ * JA (1 : K) 1 * D := by
  ext i j
  have h := h0 (Pi.single i 1 + Pi.single j 1)
  have hi := h0 (Pi.single i 1)
  have hj := h0 (Pi.single j 1)
  simp only [Matrix.mulVec_add, QA_add, dotProduct_add, add_dotProduct] at h
  have e1 : (Pi.single i 1 : Fin m → K) ⬝ᵥ (F *ᵥ Pi.single j 1) = F i j := by
    simp [Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single]
  have e2 : (Pi.single j 1 : Fin m → K) ⬝ᵥ (F *ᵥ Pi.single i 1) = F j i := by
    simp [Matrix.mulVec_single_one, dotProduct_comm, dotProduct_single]
  have e3 : (D *ᵥ Pi.single i 1) ⬝ᵥ (JA (1 : K) 1 *ᵥ (D *ᵥ Pi.single j 1)) =
      (Dᵀ * JA (1 : K) 1 * D) i j := by
    simp only [Matrix.mulVec_single_one, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Fin.sum_univ_two, Matrix.transpose_apply, Matrix.col_apply]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, JA]
    simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
    ring
  rw [Matrix.add_apply, Matrix.transpose_apply, ← e3, ← e1, ← e2]
  linear_combination (h - hi - hj) - (D *ᵥ Pi.single i 1) ⬝ᵥ (JA (1 : K) 1 *ᵥ (D *ᵥ Pi.single j 1)) * h2

theorem escape_main (hK2 : Nat.card K = 2) (hm : 5 ≤ m) (H : GL (Idx m) K) (hI : H ∈ Iso m K 1 1)
    (hC : CellB (H : Matrix (Idx m) (Idx m) K))
    (hr : (tEE (H : Matrix (Idx m) (Idx m) K) - 1).rank = 1)
    (hum : ¬ (tAE (H : Matrix (Idx m) (Idx m) K) = 0 ∧ tFE (H : Matrix (Idx m) (Idx m) K) = 0)) :
    ∃ c : GL (Idx m) K, c ∈ Iso m K 1 1 ∧ CellB ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) ∧
      (tEE ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) - 1).rank ≠ 1 := by
  classical
  have h2 := char_two_of_card_two hK2
  obtain ⟨D, F, Bu, Cu, Yu, hH, h0, hD, hF, hBu, hCu⟩ := cell_explicit 1 1 H hI hC
  have hunit : IsUnit (tEE (H : Matrix (Idx m) (Idx m) K)) := hC.1
  set R : Matrix (Fin m) (Fin m) K := tEE (H : Matrix (Idx m) (Idx m) K) with hRdef
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).1 hunit
  have hRR : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hRR' : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul _ hdet
  obtain ⟨a, b, ha, hb, hRab⟩ := exists_vecMulVec_of_rank_eq_one (R - 1) hr
  have hRe : R = 1 + Matrix.vecMulVec a b := by rw [← hRab]; abel
  have hba : b ⬝ᵥ a = 0 := by
    by_contra hne
    have h1 : b ⬝ᵥ a = 1 := by
      rcases eq_zero_or_one_of_card_two hK2 (b ⬝ᵥ a) with h | h
      · exact absurd h hne
      · exact h
    have : R *ᵥ a = 0 := by
      rw [hRe, Matrix.add_mulVec, Matrix.one_mulVec, vmv_mulVec, h1, one_smul]
      ext i
      simp only [Pi.add_apply, Pi.zero_apply]
      have : a i + a i = 2 * a i := by ring
      rw [this, h2, zero_mul]
    exact ha (Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero this)
  have hab : a ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact hba
  have hne : ¬ (D = 0 ∧ F = 0) := by
    rintro ⟨hD0, hF0⟩
    apply hum
    constructor
    · have : tAE (H : Matrix (Idx m) (Idx m) K) = D * R := by
        rw [hD, Matrix.mul_assoc, hRR', Matrix.mul_one]
      rw [this, hD0, Matrix.zero_mul]
    · have : tFE (H : Matrix (Idx m) (Idx m) K) = F * R := by
        rw [hF, Matrix.mul_assoc, hRR', Matrix.mul_one]
      rw [this, hF0, Matrix.zero_mul]
  obtain ⟨α, x, hq, hx0, hDx, hcase⟩ :=
    select_move hK2 hm D F a b ha hb hab h0 (F_sym h2 D F h0) hne
  obtain ⟨c, hc, hcI, hcinv⟩ := cMat_mem_iso h2 α hq x
  obtain ⟨hCell, hEE⟩ := cellB_conj_cMat h2 α hq x R hunit D F Bu Cu Yu h0 hDx
  have hmat : ((c⁻¹ * H * c : GL (Idx m) K) : Matrix (Idx m) (Idx m) K) =
      cMat α x * (umM D F (Gm 1 1 D) * levMat R (R⁻¹)ᵀ * upM Bu Cu Yu) * cMat α x := by
    rw [hcinv, Units.val_mul, Units.val_mul, hc, ← hH]
  refine ⟨c, hcI, ?_, ?_⟩
  · rw [hmat]; exact hCell
  · rw [hmat, hEE]
    set τ := tauV D F α x with hτ
    have e1 : (1 + Matrix.vecMulVec x τ) * R - 1 =
        Matrix.vecMulVec a b + Matrix.vecMulVec x (τ ᵥ* R) := by
      rw [add_mul, one_mul, add_sub_right_comm, hRab, vmv_mul]
    rw [e1]
    have hρ : τ ᵥ* R = τ + (τ ⬝ᵥ a) • b := by
      rw [hRe, Matrix.vecMul_add, Matrix.vecMul_one, vec_vmv]
    have hdot : ∀ w : Fin m → K, w = τ + (τ ⬝ᵥ a) • b → w ⬝ᵥ a = τ ⬝ᵥ a := by
      intro w hw
      rw [hw, add_dotProduct, smul_dotProduct, hba]
      simp
    apply rank_ab_add hK2 a b x (τ ᵥ* R) ha hb
    rcases hcase with ⟨hxa, hτ0, hτb⟩ | ⟨hxa, hτb⟩
    · left
      refine ⟨hxa, hx0, ?_, ?_⟩
      · intro h
        have h' := hdot _ hρ
        rw [h, zero_dotProduct] at h'
        apply hτ0
        rw [hρ, ← h'] at h
        simpa using h
      · intro h
        have h' := hdot _ hρ
        rw [h, hba] at h'
        apply hτb
        rw [hρ, ← h'] at h
        simpa using h
    · right
      refine ⟨hxa, ?_⟩
      rw [hρ, hτb, hba, zero_smul, add_zero]

end CFSG.LeanEval.Ore.OmegaMinus
