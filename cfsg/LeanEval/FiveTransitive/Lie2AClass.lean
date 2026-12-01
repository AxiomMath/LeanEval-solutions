module

public import CFSG.Open.StatedDefs

public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Lie2AClass

open Matrix CFSG.Open

theorem charP_of_card {K : Type} [Field K] [Finite K] {p f : ℕ} (hp : p.Prime)
    (hK : Nat.card K = (p ^ f) ^ 2) : CharP K p := by
  haveI := Fintype.ofFinite K
  haveI := ringChar.charP K
  obtain ⟨n, hl, hn⟩ := FiniteField.card K (ringChar K)
  have hdvd : ringChar K ∣ p := by
    have h1 : ringChar K ∣ (p ^ f) ^ 2 := by
      rw [← hK, Nat.card_eq_fintype_card, hn]
      exact dvd_pow_self _ n.ne_zero
    exact hl.dvd_of_dvd_pow (hl.dvd_of_dvd_pow h1)
  have : ringChar K = p := (Nat.prime_dvd_prime_iff_eq hl hp).1 hdvd
  rw [← this]; infer_instance

section
variable {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]

variable (K p f) in
/-- the Frobenius `x ↦ x ^ (p ^ f)` -/
noncomputable def fr : K →+* K := iterateFrobenius K p f

theorem fr_apply (x : K) : fr K p f x = x ^ (p ^ f) := iterateFrobenius_def _ _ _

theorem fr_fr (hK : Nat.card K = (p ^ f) ^ 2) (x : K) : fr K p f (fr K p f x) = x := by
  haveI := Fintype.ofFinite K
  rw [fr_apply, fr_apply, ← pow_mul, ← sq, ← hK, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card x

variable (K p f) in
/-- hermitian adjoint -/
noncomputable def hs {ι : Type} (A : Matrix ι ι K) : Matrix ι ι K := (A.map (fr K p f))ᵀ

theorem hs_mul {ι : Type} [Fintype ι] (A B : Matrix ι ι K) :
    hs K p f (A * B) = hs K p f B * hs K p f A := by
  simp [hs, Matrix.map_mul, Matrix.transpose_mul]

theorem hs_one {ι : Type} [Fintype ι] [DecidableEq ι] : hs K p f (1 : Matrix ι ι K) = 1 := by
  simp [hs]

theorem hs_hs (hK : Nat.card K = (p ^ f) ^ 2) {ι : Type} (A : Matrix ι ι K) :
    hs K p f (hs K p f A) = A := by
  ext i j
  simp [hs, fr_fr hK]

theorem mem_SU (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} {A : GL (Fin n) K}
    (hA : A ∈ StatedSU n (p ^ f) K) :
    hs K p f (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1 ∧
      (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  have hφ : (fun x : K => x ^ (p ^ f)) = fr K p f := funext fun x => (fr_apply x).symm
  unfold StatedSU at hA
  induction hA using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h1, h2⟩ := hx
    rw [hφ] at h2
    exact ⟨h2, h1⟩
  | one => simp [hs_one]
  | mul x y _ _ hx hy =>
    refine ⟨?_, by simp [hx.2, hy.2]⟩
    simp only [Units.val_mul, hs_mul]
    calc hs K p f (y : Matrix (Fin n) (Fin n) K) * hs K p f (x : Matrix (Fin n) (Fin n) K) *
          ((x : Matrix (Fin n) (Fin n) K) * (y : Matrix (Fin n) (Fin n) K))
        = hs K p f (y : Matrix (Fin n) (Fin n) K) *
          (hs K p f (x : Matrix (Fin n) (Fin n) K) * (x : Matrix (Fin n) (Fin n) K)) *
            (y : Matrix (Fin n) (Fin n) K) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hx.1]; simp [hy.1]
  | inv x _ hx =>
    have h1 : ((x⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = hs K p f (x : Matrix _ _ K) :=
      Matrix.inv_eq_left_inv hx.1 ▸ Matrix.coe_units_inv x
    refine ⟨?_, ?_⟩
    · rw [h1, hs_hs hK]
      exact mul_eq_one_comm.1 hx.1
    · have := congrArg Matrix.det (Units.inv_mul x)
      rw [Matrix.det_mul, hx.2, mul_one, Matrix.det_one] at this
      exact this

theorem SU_of (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (A : GL (Fin n) K)
    (h1 : hs K p f (A : Matrix (Fin n) (Fin n) K) * (A : Matrix (Fin n) (Fin n) K) = 1)
    (h2 : (A : Matrix (Fin n) (Fin n) K).det = 1) : A ∈ StatedSU n (p ^ f) K := by
  have hφ : (fun x : K => x ^ (p ^ f)) = fr K p f := funext fun x => (fr_apply x).symm
  unfold StatedSU
  apply Subgroup.subset_closure
  refine ⟨h2, ?_⟩
  rw [hφ]; exact h1

variable (K p f) in
/-- the transvection-like matrix `1 + c u u^*` -/
noncomputable def tv {n : ℕ} (c : K) (u : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  1 + c • Matrix.vecMulVec u (fun i => fr K p f (u i))

/-- isotropy -/
def Iso {n : ℕ} (u : Fin n → K) : Prop := (fun i => fr K p f (u i)) ⬝ᵥ u = 0

theorem hs_tv (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (c : K) (u : Fin n → K) :
    hs K p f (tv K p f c u) = tv K p f (fr K p f c) u := by
  ext i j
  by_cases h : i = j
  · subst h; simp [hs, tv, Matrix.vecMulVec_apply, fr_fr hK, mul_comm]
  · simp [hs, tv, Matrix.vecMulVec_apply, Matrix.one_apply, fr_fr hK, mul_comm, h, Ne.symm h]

theorem vMV_mul_self {n : ℕ} (u : Fin n → K) (hu : Iso (K := K) (p := p) (f := f) u) :
    Matrix.vecMulVec u (fun i => fr K p f (u i)) * Matrix.vecMulVec u (fun i => fr K p f (u i))
      = 0 := by
  rw [Matrix.vecMulVec_mul_vecMulVec]
  have : (fun i => fr K p f (u i)) ⬝ᵥ u = 0 := hu
  rw [this]; simp

theorem hs_tv_mul (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (c : K) (hc : fr K p f c = -c)
    (u : Fin n → K) (hu : Iso (K := K) (p := p) (f := f) u) :
    hs K p f (tv K p f c u) * tv K p f c u = 1 := by
  rw [hs_tv hK, hc]
  have := vMV_mul_self (p := p) (f := f) u hu
  simp only [tv, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, this, neg_smul, smul_zero]
  simp [this]

theorem det_tv {n : ℕ} (c : K) (u : Fin n → K) (hu : Iso (K := K) (p := p) (f := f) u) :
    (tv K p f c u).det = 1 := by
  have h1 : tv K p f c u = 1 + Matrix.replicateCol Unit (c • u) *
      Matrix.replicateRow Unit (fun i => fr K p f (u i)) := by
    rw [← Matrix.vecMulVec_eq Unit]
    ext i j; simp [tv, Matrix.vecMulVec_apply]
  rw [h1, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have : (fun i => fr K p f (u i)) ⬝ᵥ u = 0 := hu
  simp [dotProduct_smul, this]

theorem frmulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (u : Fin n → K) :
    (fun i => fr K p f ((B *ᵥ u) i)) = (fun i => fr K p f (u i)) ᵥ* hs K p f B := by
  ext j
  simp [hs, Matrix.mulVec, Matrix.vecMul, dotProduct, map_sum, mul_comm]

theorem conj_tv {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : hs K p f B * B = 1) (c : K)
    (u : Fin n → K) : B * tv K p f c u * hs K p f B = tv K p f c (B *ᵥ u) := by
  have hBB : B * hs K p f B = 1 := mul_eq_one_comm.1 hB
  have key : B * Matrix.vecMulVec u (fun i => fr K p f (u i)) * hs K p f B =
      Matrix.vecMulVec (B *ᵥ u) (fun i => fr K p f ((B *ᵥ u) i)) := by
    rw [frmulVec, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
  simp only [tv, mul_add, add_mul, mul_one, hBB, mul_smul_comm, smul_mul_assoc, key]

theorem iso_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) K) (hB : hs K p f B * B = 1)
    (u : Fin n → K) (hu : Iso (K := K) (p := p) (f := f) u) :
    Iso (K := K) (p := p) (f := f) (B *ᵥ u) := by
  unfold Iso at *
  rw [frmulVec, ← Matrix.dotProduct_mulVec]
  rw [show hs K p f B *ᵥ B *ᵥ u = u by rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]]
  exact hu
open Polynomial in
theorem card_pow_eq_le [Fintype K] [DecidableEq K] (d : ℕ) (hd : 0 < d) (a : K) :
    (Finset.univ.filter fun x : K => x ^ d = a).card ≤ d := by
  have hne : (X ^ d - C a : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hd a
  calc _ ≤ (X ^ d - C a : K[X]).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [Multiset.mem_toFinset, mem_roots hne, hx]
    _ ≤ (X ^ d - C a : K[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ d - C a : K[X]).natDegree := card_roots' _
    _ = d := natDegree_X_pow_sub_C

theorem one_lt_Q (hK : Nat.card K = (p ^ f) ^ 2) : 1 < p ^ f := by
  by_contra h
  have h1 : p ^ f = 1 := by
    have := (Fact.out : p.Prime).pos
    have : 0 < p ^ f := pow_pos this _
    omega
  rw [h1] at hK
  have := Finite.one_lt_card (α := K)
  simp at hK
  omega

open Polynomial in
theorem card_fix_le [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) :
    (Finset.univ.filter fun x : K => fr K p f x = x).card ≤ p ^ f := by
  have hQ := one_lt_Q hK
  have hne : (X ^ (p ^ f) - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hQ
  calc _ ≤ (X ^ (p ^ f) - X : K[X]).roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fr_apply] at hx
        simp [Multiset.mem_toFinset, mem_roots hne, hx]
    _ ≤ (X ^ (p ^ f) - X : K[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ (X ^ (p ^ f) - X : K[X]).natDegree := card_roots' _
    _ = p ^ f := FiniteField.X_pow_card_sub_X_natDegree_eq K hQ

theorem norm_fix (hK : Nat.card K = (p ^ f) ^ 2) (x : K) :
    fr K p f (x * fr K p f x) = x * fr K p f x := by
  rw [map_mul, fr_fr hK, mul_comm]

theorem norm_eq_pow (x : K) : x * fr K p f x = x ^ (p ^ f + 1) := by
  rw [fr_apply, pow_succ']

theorem norm_image_eq [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) :
    Finset.univ.image (fun x : K => x * fr K p f x) =
      Finset.univ.filter fun y : K => fr K p f y = y := by
  have hQ := one_lt_Q hK
  have hcard : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  set Q := p ^ f with hQdef
  set N : K → K := fun x => x * fr K p f x with hN
  have hfib : ∀ a, (Finset.univ.filter fun x : K => N x = a).card ≤ Q + 1 := by
    intro a
    have := card_pow_eq_le (K := K) (Q + 1) (Nat.succ_pos _) a
    simpa [hN, norm_eq_pow] using this
  set A := Finset.univ.image N with hA
  have hsub : A ⊆ Finset.univ.filter fun y : K => fr K p f y = y := by
    intro y hy
    simp only [hA, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := hy
    simp [hN, norm_fix hK]
  have hAQ : Q ≤ A.card := by
    have h : (Finset.univ : Finset K).card ≤ (Q + 1) * A.card :=
      Finset.card_le_mul_card_image (Finset.univ : Finset K) (Q + 1)
        (f := N) (fun a _ => hfib a)
    rw [Finset.card_univ, hcard] at h
    by_contra hlt
    rw [not_le] at hlt
    have : (Q + 1) * A.card ≤ (Q + 1) * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (Q + 1) * (Q - 1) + 1 = Q ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by omega⟩
      rw [hk]; simp; ring
    omega
  exact Finset.eq_of_subset_of_card_le hsub (le_trans (card_fix_le hK) hAQ)

theorem norm_fibre [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) (y : K)
    (hy : fr K p f y = y) (hy0 : y ≠ 0) :
    (Finset.univ.filter fun x : K => x * fr K p f x = y).card = p ^ f + 1 := by
  have hQ := one_lt_Q hK
  have hcard : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  set Q := p ^ f with hQdef
  set N : K → K := fun x => x * fr K p f x with hN
  have hfib : ∀ a, (Finset.univ.filter fun x : K => N x = a).card ≤ Q + 1 := by
    intro a
    have := card_pow_eq_le (K := K) (Q + 1) (Nat.succ_pos _) a
    simpa [hN, norm_eq_pow] using this
  set A := Finset.univ.image N with hA
  have hAB : A.card ≤ Q := by
    refine le_trans (Finset.card_le_card ?_) (card_fix_le hK)
    intro y hy
    simp only [hA, Finset.mem_image, Finset.mem_univ, true_and] at hy
    obtain ⟨x, rfl⟩ := hy
    simp [hN, norm_fix hK]
  have hAQ : Q ≤ A.card := by
    have h : (Finset.univ : Finset K).card ≤ (Q + 1) * A.card :=
      Finset.card_le_mul_card_image (Finset.univ : Finset K) (Q + 1)
        (f := N) (fun a _ => hfib a)
    rw [Finset.card_univ, hcard] at h
    by_contra hlt
    rw [not_le] at hlt
    have : (Q + 1) * A.card ≤ (Q + 1) * (Q - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : (Q + 1) * (Q - 1) + 1 = Q ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by omega⟩
      rw [hk]; simp; ring
    omega
  have hAc : A.card = Q := le_antisymm hAB hAQ
  have h0 : (0 : K) ∈ A := by simp [hA, hN]
  have hfib0 : (Finset.univ.filter fun x : K => N x = 0).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨0, ?_⟩
    ext x
    simp only [hN, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact (fr K p f).injective (by simpa using h)
    · rintro rfl; simp
  have hsum : ∑ a ∈ A, (Finset.univ.filter fun x : K => N x = a).card = Q ^ 2 := by
    rw [← Finset.card_eq_sum_card_image N Finset.univ, Finset.card_univ, hcard]
  rw [← Finset.add_sum_erase A _ h0, hfib0] at hsum
  have hcE : (A.erase 0).card = Q - 1 := by rw [Finset.card_erase_of_mem h0, hAc]
  have hle : ∀ a ∈ A.erase 0, (Finset.univ.filter fun x : K => N x = a).card ≤ Q + 1 :=
    fun a _ => hfib a
  have hsumeq : ∑ a ∈ A.erase 0, (Finset.univ.filter fun x : K => N x = a).card =
      ∑ a ∈ A.erase 0, (Q + 1) := by
    rw [Finset.sum_const, hcE, smul_eq_mul]
    obtain ⟨k, hk⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by omega⟩
    rw [hk] at hsum ⊢
    simp at hsum ⊢
    nlinarith
  have h1 : y ∈ A.erase 0 := by
    have := norm_image_eq hK
    rw [Finset.mem_erase]
    refine ⟨hy0, ?_⟩
    have hy' : y ∈ Finset.univ.filter fun y : K => fr K p f y = y := by simp [hy]
    rw [← this] at hy'
    exact hy'
  exact (Finset.sum_eq_sum_iff_of_le hle).1 hsumeq y h1

theorem norm_fibre_one [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) :
    (Finset.univ.filter fun x : K => x * fr K p f x = 1).card = p ^ f + 1 :=
  norm_fibre hK 1 (by simp) one_ne_zero

theorem norm_fibre_zero [Fintype K] [DecidableEq K] :
    (Finset.univ.filter fun x : K => x * fr K p f x = 0).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact (fr K p f).injective (by simpa using h)
  · rintro rfl; simp

theorem exists_norm_eq [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) (y : K)
    (hy : fr K p f y = y) : ∃ x : K, x * fr K p f x = y := by
  have : y ∈ Finset.univ.filter fun y : K => fr K p f y = y := by simp [hy]
  rw [← norm_image_eq hK] at this
  simpa using this

theorem exists_trace_zero [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) :
    ∃ c : K, c ≠ 0 ∧ fr K p f c = -c := by
  have hQ := one_lt_Q hK
  have hcard : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  obtain ⟨z, hz⟩ : ∃ z : K, fr K p f z ≠ z := by
    by_contra h
    push Not at h
    have h1 := card_fix_le (K := K) (p := p) (f := f) hK
    have : (Finset.univ.filter fun x : K => fr K p f x = x) = Finset.univ := by
      ext x; simp [h x]
    rw [this, Finset.card_univ, hcard] at h1
    nlinarith
  refine ⟨z - fr K p f z, sub_ne_zero.2 (Ne.symm hz), ?_⟩
  rw [map_sub, fr_fr hK]; ring

theorem exists_iso [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) (r : ℕ)
    (hr : 2 ≤ r) : ∃ u : Fin (r + 1) → K, u ≠ 0 ∧ Iso (K := K) (p := p) (f := f) u := by
  obtain ⟨x, hx⟩ := exists_norm_eq (p := p) (f := f) hK (-1) (by simp)
  have h10 : (1 : Fin (r + 1)) ≠ 0 := by rw [Ne, Fin.one_eq_zero_iff]; omega
  have h01 : (0 : Fin (r + 1)) ≠ 1 := h10.symm
  refine ⟨Pi.single 0 1 + Pi.single 1 x, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [Pi.single_apply, h10] at this
  · have h1 : (fun i => fr K p f ((Pi.single 0 1 + Pi.single 1 x : Fin (r + 1) → K) i)) =
        Pi.single 0 1 + Pi.single 1 (fr K p f x) := by
      ext i
      by_cases h0 : i = 0
      · subst h0; simp [Pi.single_apply, h10]
      · by_cases h1 : i = 1
        · subst h1; simp [Pi.single_apply, h10]
        · simp [h0, h1, Pi.single_apply]
    unfold Iso
    rw [h1]
    simp [dotProduct_add, add_dotProduct, Pi.single_apply, h10, h01]
    linear_combination hx

theorem iso_iff {r : ℕ} (w : Fin (r + 1) → K) :
    Iso (K := K) (p := p) (f := f) w ↔
      w 0 * fr K p f (w 0) = -∑ i : Fin r, w i.succ * fr K p f (w i.succ) := by
  unfold Iso
  simp only [dotProduct, Fin.sum_univ_succ]
  constructor
  · intro h
    simp only [mul_comm (fr K p f _)] at h
    linear_combination h
  · intro h
    simp only [mul_comm (fr K p f _)]
    linear_combination h

open scoped Classical in
theorem card_iso_le [Fintype K] [DecidableEq K] (hK : Nat.card K = (p ^ f) ^ 2) (r : ℕ) :
    (Finset.univ.filter fun w : Fin (r + 1) → K => Iso (K := K) (p := p) (f := f) w).card ≤
      (p ^ f + 1) * (p ^ f) ^ (2 * r) := by
  classical
  have hcard : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  set S := Finset.univ.filter fun w : Fin (r + 1) → K => Iso (K := K) (p := p) (f := f) w
  have h1 : S.card ≤ (p ^ f + 1) * (S.image Fin.tail).card := by
    apply Finset.card_le_mul_card_image
    intro t _
    set T := Finset.univ.filter fun x : K =>
      x ^ (p ^ f + 1) = -∑ i : Fin r, t i * fr K p f (t i)
    have hT := card_pow_eq_le (K := K) (p ^ f + 1) (Nat.succ_pos _)
      (-∑ i : Fin r, t i * fr K p f (t i))
    refine le_trans (Finset.card_le_card_of_injOn (fun w => w 0) ?_ ?_) hT
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have := (iso_iff (p := p) (f := f) w).1 hw1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← norm_eq_pow, this]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have : w i.succ = t i := by rw [← hw2]; rfl
      rw [this]
    · intro w hw w' hw' h
      simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_univ, true_and] at hw hw'
      have : w = w' := by
        rw [← Fin.cons_self_tail w, ← Fin.cons_self_tail w', hw.2, hw'.2]
        simp only at h
        rw [h]
      exact this
  have h2 : (S.image Fin.tail).card ≤ (p ^ f) ^ (2 * r) := by
    refine le_trans (Finset.card_le_univ _) ?_
    rw [Fintype.card_fun, Fintype.card_fin, hcard, ← pow_mul]
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)

open scoped Classical in
theorem zcount_succ [Fintype K] (hK : Nat.card K = (p ^ f) ^ 2) (r : ℕ) :
    ((Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0).card : ℤ) =
      ((p ^ f : ℕ) + 1) * ((p ^ f : ℕ) : ℤ) ^ (2 * r) - (p ^ f : ℕ) *
        (Finset.univ.filter fun t : Fin r → K => ∑ i, t i * fr K p f (t i) = 0).card := by
  have hcard : Fintype.card K = (p ^ f) ^ 2 := by rw [← Nat.card_eq_fintype_card]; exact hK
  set Q := p ^ f with hQ
  set s : (Fin r → K) → K := fun t => ∑ i, t i * fr K p f (t i) with hs
  have hsfix : ∀ t, fr K p f (-s t) = -s t := by
    intro t
    simp only [hs, map_neg, map_sum, neg_inj]
    exact Finset.sum_congr rfl fun i _ => norm_fix hK _
  have hfibre : ∀ t : Fin r → K,
      (Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0 ∧ Fin.tail w = t).card =
      if s t = 0 then 1 else Q + 1 := by
    intro t
    have himg : (Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0 ∧ Fin.tail w = t) =
        (Finset.univ.filter fun x : K => x * fr K p f x = -s t).image
          (fun x => (Fin.cons x t : Fin (r + 1) → K)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, rfl⟩
        refine ⟨w 0, ?_, Fin.cons_self_tail w⟩
        rw [Fin.sum_univ_succ] at h1
        simp only [hs, Fin.tail]
        linear_combination h1
      · rintro ⟨x, hx, rfl⟩
        refine ⟨?_, by simp⟩
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simp only [hs] at hx
        linear_combination hx
    rw [himg, Finset.card_image_of_injective _
      (fun a b h => by have := congrFun h 0; simpa using this)]
    by_cases h0 : s t = 0
    · rw [if_pos h0, h0, neg_zero]; exact norm_fibre_zero
    · rw [if_neg h0, norm_fibre hK _ (hsfix t) (neg_ne_zero.2 h0)]
  have hsplit : (Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0).card =
      ∑ t : Fin r → K, (Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0 ∧ Fin.tail w = t).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Fin.tail) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1; ext w; simp [and_comm]
  rw [hsplit]
  push_cast
  simp only [hfibre]
  have : ∀ t : Fin r → K, ((if s t = 0 then 1 else Q + 1 : ℕ) : ℤ) =
      ((Q : ℤ) + 1) - Q * (if s t = 0 then 1 else 0) := by
    intro t; split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, hcard, Finset.sum_boole]
  simp only [nsmul_eq_mul, hs]
  push_cast
  ring

open scoped Classical in
theorem zcount_closed [Fintype K] (hK : Nat.card K = (p ^ f) ^ 2) (m : ℕ) :
    ((Finset.univ.filter fun w : Fin (m + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0).card : ℤ) =
      ((p ^ f : ℕ) : ℤ) ^ (2 * m + 1) + (-1) ^ (m + 1) *
        (((p ^ f : ℕ) : ℤ) ^ (m + 1) - ((p ^ f : ℕ) : ℤ) ^ m) := by
  have hz0 : ((Finset.univ.filter fun t : Fin 0 → K =>
        ∑ i, t i * fr K p f (t i) = 0).card : ℤ) = 1 := by
    simp
  induction m with
  | zero =>
    rw [zcount_succ hK 0, hz0]; simp
  | succ m ih =>
    rw [zcount_succ hK (m + 1), ih]
    ring


theorem tv_smul_norm (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (c μ : K) (w : Fin n → K)
    (hμ : μ * fr K p f μ = 1) : tv K p f c (μ • w) = tv K p f c w := by
  ext i j
  simp only [tv, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
    smul_eq_mul, map_mul]
  congr 2
  linear_combination (w i * fr K p f (w j)) * hμ

theorem iso_smul_norm {n : ℕ} (μ : K) (w : Fin n → K) (hμ : μ * fr K p f μ = 1)
    (hw : Iso (K := K) (p := p) (f := f) w) : Iso (K := K) (p := p) (f := f) (μ • w) := by
  unfold Iso at *
  have : (fun i => fr K p f ((μ • w) i)) = fr K p f μ • (fun i => fr K p f (w i)) := by
    ext i; simp [map_mul]
  rw [this, smul_dotProduct, dotProduct_smul, hw]; simp

open scoped Classical in
theorem card_image_tv_le [Fintype K] (hK : Nat.card K = (p ^ f) ^ 2) (c : K) (r : ℕ) :
    ((Finset.univ.filter fun w : Fin (r + 1) → K => w ≠ 0 ∧ Iso (K := K) (p := p) (f := f) w).image
      (fun w => tv K p f c w)).card * (p ^ f + 1) ≤ ((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) := by
  set S0 := Finset.univ.filter fun w : Fin (r + 1) → K => w ≠ 0 ∧ Iso (K := K) (p := p) (f := f) w
  set Fa : (Fin (r + 1) → K) → Matrix (Fin (r + 1)) (Fin (r + 1)) K := fun w => tv K p f c w
  have h1 : (p ^ f + 1) * (S0.image Fa).card ≤ S0.card := by
    apply Finset.mul_card_image_le_card
    intro a ha
    obtain ⟨w0, hw0, rfl⟩ := Finset.mem_image.1 ha
    simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw0
    obtain ⟨i0, hi0⟩ : ∃ i, w0 i ≠ 0 := by
      by_contra h; push Not at h; exact hw0.1 (funext h)
    rw [← norm_fibre_one hK]
    refine Finset.card_le_card_of_injOn (fun μ => μ • w0) ?_ ?_
    · intro μ hμ
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hμ
      simp only [Finset.mem_coe, S0, Finset.mem_filter, Finset.mem_univ, true_and, Fa]
      refine ⟨⟨?_, iso_smul_norm μ w0 hμ hw0.2⟩, tv_smul_norm hK c μ w0 hμ⟩
      intro h
      have := congrFun h i0
      have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
      simp [hμ0, hi0] at this
    · intro μ hμ μ' hμ' h
      have := congrFun h i0
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hi0 this
  have h2 : S0.card ≤ ((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) := by
    have hsub : S0.card ≤ (Finset.univ.filter fun w : Fin (r + 1) → K =>
        ∑ i, w i * fr K p f (w i) = 0).card := by
      apply Finset.card_le_card
      intro w hw
      simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have := hw.2
      unfold Iso dotProduct at this
      simpa [mul_comm] using this
    have hz := zcount_closed hK r
    have hle : ((S0.card : ℕ) : ℤ) ≤ (((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) : ℕ) := by
      have h3 : ((S0.card : ℕ) : ℤ) ≤ _ := Nat.cast_le.2 hsub
      refine le_trans h3 ?_
      rw [hz]
      push_cast
      have hx : (0 : ℤ) ≤ ((p ^ f : ℕ) : ℤ) ^ (r + 1) := by positivity
      have hy : (0 : ℤ) ≤ ((p ^ f : ℕ) : ℤ) ^ r := by positivity
      have e1 : ((p ^ f : ℕ) : ℤ) ^ (2 * r + 1) = ((p ^ f : ℕ) : ℤ) ^ (r + 1) * ((p ^ f : ℕ) : ℤ) ^ r := by
        rw [← pow_add]; congr 1; ring
      push_cast at e1 hx hy
      rcases neg_one_pow_eq_or ℤ (r + 1) with h | h <;> rw [h] <;> nlinarith
    exact_mod_cast hle
  calc _ = (p ^ f + 1) * (S0.image Fa).card := by ring
    _ ≤ S0.card := h1
    _ ≤ _ := h2

theorem not_scalar (hK : Nat.card K = (p ^ f) ^ 2) {n : ℕ} (c : K) (hc : c ≠ 0) (u : Fin n → K)
    (hu0 : u ≠ 0) (hu : Iso (K := K) (p := p) (f := f) u) (k : K) :
    tv K p f c u ≠ k • (1 : Matrix (Fin n) (Fin n) K) := by
  intro h
  obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by
    by_contra h'; push Not at h'; exact hu0 (funext h')
  have hfr : ∀ x : K, fr K p f x = 0 → x = 0 := fun x hx => (fr K p f).injective (by simpa using hx)
  have hoff : ∀ j, j ≠ i0 → u j = 0 := by
    intro j hj
    have := congrFun (congrFun h i0) j
    simp only [tv, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply,
      hj.symm, if_false, smul_eq_mul, add_zero, mul_zero] at this
    have h2 : c * u i0 * fr K p f (u j) = 0 := by rw [← this]; ring
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (mul_ne_zero hc hi0)
    · exact hfr _ h3
  have hs : ∑ i, fr K p f (u i) * u i = fr K p f (u i0) * u i0 := by
    apply Finset.sum_eq_single i0
    · intro j _ hj; simp [hoff j hj]
    · simp
  have : fr K p f (u i0) * u i0 = 0 := by
    have := hu; unfold Iso dotProduct at this; rw [← hs]; exact this
  rcases mul_eq_zero.1 this with h3 | h3
  · exact hi0 (hfr _ h3)
  · exact hi0 h3

theorem card_class_le {Γ : Type} [Group Γ] (H Z : Subgroup Γ) [Z.Normal] (t : H) {V : Type}
    (m : Γ → V) (hm : Function.Injective m) (M : Finset V)
    (hM : ∀ b : H, m ((b * t * b⁻¹ : H) : Γ) ∈ M) :
    Nat.card {h : H ⧸ Z.subgroupOf H // IsConj (QuotientGroup.mk t) h} ≤ M.card := by
  classical
  have hex : ∀ h : {h : H ⧸ Z.subgroupOf H // IsConj (QuotientGroup.mk t) h},
      ∃ b : H, QuotientGroup.mk (b * t * b⁻¹) = h.1 := by
    rintro ⟨h, hh⟩
    obtain ⟨b, hb⟩ := isConj_iff.1 hh
    obtain ⟨b', rfl⟩ := QuotientGroup.mk_surjective b
    exact ⟨b', by simpa using hb⟩
  choose b hb using hex
  let F : {h : H ⧸ Z.subgroupOf H // IsConj (QuotientGroup.mk t) h} → M :=
    fun h => ⟨m ((b h * t * (b h)⁻¹ : H) : Γ), hM _⟩
  have hinj : Function.Injective F := by
    intro h h' hh
    have h1 : m ((b h * t * (b h)⁻¹ : H) : Γ) = m ((b h' * t * (b h')⁻¹ : H) : Γ) :=
      congrArg Subtype.val hh
    have h2 := Subtype.ext (hm h1)
    apply Subtype.ext
    rw [← hb h, ← hb h', h2]
  calc _ ≤ Nat.card M := Nat.card_le_card_of_injective F hinj
    _ = M.card := by simp

open scoped Classical in
theorem exists_class [Fintype K] (hK : Nat.card K = (p ^ f) ^ 2) (r : ℕ) (hr : 2 ≤ r) :
    ∃ g : StatedProj (StatedSU (r + 1) (p ^ f) K), g ≠ 1 ∧
      Nat.card {h // IsConj g h} * (p ^ f + 1) ≤ ((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) := by
  obtain ⟨u, hu0, hu⟩ := exists_iso (p := p) (f := f) hK r hr
  obtain ⟨c, hc0, hc⟩ := exists_trace_zero (p := p) (f := f) hK
  have h1 := hs_tv_mul hK c hc u hu
  have h2 : tv K p f c u * hs K p f (tv K p f c u) = 1 := mul_eq_one_comm.1 h1
  let T : GL (Fin (r + 1)) K := ⟨tv K p f c u, hs K p f (tv K p f c u), h2, h1⟩
  have hTmem : T ∈ StatedSU (r + 1) (p ^ f) K :=
    SU_of hK T h1 (det_tv c u hu)
  let t : StatedSU (r + 1) (p ^ f) K := ⟨T, hTmem⟩
  refine ⟨QuotientGroup.mk t, ?_, ?_⟩
  · intro h
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
    obtain ⟨k, hk⟩ := h
    have := congrArg (fun x : GL (Fin (r + 1)) K => (x : Matrix (Fin (r + 1)) (Fin (r + 1)) K)) hk
    refine not_scalar hK c hc0 u hu0 hu (k : K) ?_
    simp [Matrix.GeneralLinearGroup.scalar] at this
    rw [Matrix.smul_one_eq_diagonal]
    exact this.symm
  · refine le_trans (Nat.mul_le_mul_right _ (card_class_le (StatedSU (r + 1) (p ^ f) K)
      (StatedScalars (Fin (r + 1)) K) t (fun x : GL (Fin (r + 1)) K => (x : Matrix _ _ K))
      (fun x y h => Units.ext h)
      ((Finset.univ.filter fun w : Fin (r + 1) → K =>
        w ≠ 0 ∧ Iso (K := K) (p := p) (f := f) w).image (fun w => tv K p f c w)) ?_))
      (card_image_tv_le hK c r)
    intro b
    set B : GL (Fin (r + 1)) K := b.1 with hBdef
    have hB : hs K p f (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) * (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) = 1 := (mem_SU hK b.2).1
    have hinv : ((B⁻¹ : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) =
        hs K p f (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) :=
      Matrix.inv_eq_left_inv hB ▸ Matrix.coe_units_inv _
    have hcoe : ((((b * t * b⁻¹ : StatedSU (r + 1) (p ^ f) K)) : GL (Fin (r + 1)) K) :
        Matrix (Fin (r + 1)) (Fin (r + 1)) K) = (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) * tv K p f c u * hs K p f (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) := by
      rw [← hinv]; rfl
    show (((b * t * b⁻¹ : StatedSU (r + 1) (p ^ f) K) : GL (Fin (r + 1)) K) : Matrix (Fin (r + 1)) (Fin (r + 1)) K) ∈ _
    rw [hcoe, conj_tv _ hB]
    refine Finset.mem_image.2 ⟨(B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) *ᵥ u, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, iso_mulVec _ hB u hu⟩
    intro h0
    apply hu0
    have := congrArg (fun v => hs K p f (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) *ᵥ v) h0
    simp only [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this

end

theorem psu_transvection_class_aux (r p f : ℕ) (hr : 2 ≤ r)
    {G : Type} [Group G] (hmodel : StatedClassicalModel G .PSU (r + 1) p f) :
    ∃ g : G, g ≠ 1 ∧ Nat.card {h : G // IsConj g h} * (p ^ f + 1) ≤
      ((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) := by
  obtain ⟨hadm, K, hF, hfin, hcard, ⟨e⟩⟩ := hmodel
  haveI : Fact p.Prime := ⟨hadm.1⟩
  haveI := charP_of_card hadm.1 hcard
  haveI := Fintype.ofFinite K
  obtain ⟨g0, hg0, hc⟩ := exists_class (p := p) (f := f) hcard r hr
  refine ⟨e.symm g0, fun h => hg0 (by simpa using h), ?_⟩
  have hiff : ∀ h : G, IsConj (e.symm g0) h ↔ IsConj g0 (e h) := by
    intro h
    constructor
    · intro hh
      obtain ⟨c, hc⟩ := isConj_iff.1 hh
      exact isConj_iff.2 ⟨e c, by rw [← hc]; simp⟩
    · intro hh
      obtain ⟨c, hc⟩ := isConj_iff.1 hh
      exact isConj_iff.2 ⟨e.symm c, by
        apply e.injective; simp [hc]⟩
  rw [Nat.card_congr (e.toEquiv.subtypeEquiv hiff)]
  exact hc

theorem psu_transvection_class_le (r p f : ℕ) (hr : 2 ≤ r)
    {G : Type} [Group G] (hmodel : StatedClassicalModel G .PSU (r + 1) p f) :
    ∃ g : G, g ≠ 1 ∧ Nat.card {h : G // IsConj g h} ≤ (p ^ f) ^ (2 * r) := by
  have hQ : 2 ≤ p ^ f := by
    obtain ⟨hp, hf, -⟩ := hmodel.1
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  obtain ⟨g, hg, hc⟩ := psu_transvection_class_aux r p f hr hmodel
  refine ⟨g, hg, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  set Q := p ^ f
  set a := Q ^ r with ha
  have h1 : Q ^ 2 ≤ a := by rw [ha]; exact Nat.pow_le_pow_right (by omega) hr
  have h2 : Q ^ (2 * r) = a * a := by rw [ha, ← pow_add]; ring_nf
  have h3 : Q ^ (r + 1) = a * Q := by rw [ha, pow_succ]
  rw [h2] at hlt
  rw [h3] at hc
  have h4 : (a * a + 1) * (Q + 1) ≤ Nat.card {h : G // IsConj g h} * (Q + 1) :=
    Nat.mul_le_mul_right _ hlt
  nlinarith

end CFSG.Applications.LeanEval.FiveTransitive.Lie2AClass
