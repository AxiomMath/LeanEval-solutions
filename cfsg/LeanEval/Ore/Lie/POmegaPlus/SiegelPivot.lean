module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelStep
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Pivot lemma (pure linear algebra)

If `Aᵀ C` is alternating, `[A; C]` is injective and `rank C` is even, then there is an alternating `S`
with `A + S C` invertible.  (Geometrically: a Lagrangian `L` with `dim (L ∩ E)` of the right parity has a
Lagrangian complement `F_S` transversal to both.)
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix Finset

variable {n : ℕ} {K : Type} [Field K]

theorem Jstd_alt {m : ℕ} (w : Fin m ⊕ Fin m → K) :
    w ⬝ᵥ ((fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ w) = 0 := by
  simp only [dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂]
  simp [Matrix.one_apply, Finset.sum_neg_distrib, mul_comm, Finset.mul_sum, mul_left_comm]

theorem Jstd_inj {m : ℕ} (w : Fin m ⊕ Fin m → K)
    (h : (fromBlocks 0 1 (-1) 0 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) *ᵥ w = 0) : w = 0 := by
  funext x
  cases x with
  | inl i =>
    have := congrFun h (Sum.inr i)
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using this
  | inr i =>
    have := congrFun h (Sum.inl i)
    simpa [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply] using this

/-- Invertible alternating matrix on a finset of even cardinality. -/
theorem exists_alt_inj_of_even (P : Finset (Fin n)) (hP : Even P.card) :
    ∃ J : Matrix P P K, (∀ z : P → K, z ⬝ᵥ (J *ᵥ z) = 0) ∧ (∀ z : P → K, J *ᵥ z = 0 → z = 0) := by
  obtain ⟨m, hm⟩ := hP
  have hcard : Fintype.card P = Fintype.card (Fin m ⊕ Fin m) := by
    simp [hm]
  let τ : P ≃ Fin m ⊕ Fin m := Fintype.equivOfCardEq hcard
  let Jstd : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K := fromBlocks 0 1 (-1) 0
  have key : ∀ z : P → K, ∀ p, (Jstd.submatrix τ τ *ᵥ z) p = (Jstd *ᵥ (z ∘ τ.symm)) (τ p) := by
    intro z p
    simp only [mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
    rw [← Equiv.sum_comp τ (fun b => Jstd (τ p) b * z (τ.symm b))]
    simp
  refine ⟨Jstd.submatrix τ τ, ?_, ?_⟩
  · intro z
    have h := Jstd_alt (K := K) (z ∘ τ.symm)
    simp only [dotProduct] at h ⊢
    rw [← Equiv.sum_comp τ (fun a => (z ∘ τ.symm) a * (Jstd *ᵥ (z ∘ τ.symm)) a)] at h
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [key]; simp
  · intro z hz
    have h0 : Jstd *ᵥ (z ∘ τ.symm) = 0 := by
      funext a
      have := congrFun hz (τ.symm a)
      rw [key] at this
      simpa using this
    have := Jstd_inj (z ∘ τ.symm) h0
    funext p
    have := congrFun this (τ p)
    simpa using this



/-- restriction of a vector to a finset (zero outside) -/
@[expose] def hat (P : Finset (Fin n)) (x : Fin n → K) : Fin n → K := fun i => if i ∈ P then x i else 0

theorem mulVec_diag (P : Finset (Fin n)) (C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (x : Fin n → K) : C *ᵥ x = hat P x := by
  funext i
  simp only [mulVec, dotProduct, hC, hat]
  by_cases hi : i ∈ P <;> simp [hi]

theorem AtC_apply (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (i j : Fin n) :
    (Aᵀ * C) i j = if j ∈ P then A j i else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hC]
  by_cases hj : j ∈ P
  · have : ∀ x, (x = j ∧ x ∈ P) ↔ x = j := fun x => ⟨fun h => h.1, fun h => ⟨h, h ▸ hj⟩⟩
    simp [this, hj]
  · have : ∀ x, ¬ (x = j ∧ x ∈ P) := fun x h => hj (h.1 ▸ h.2)
    simp [this, hj]

/-- block structure forced by `Aᵀ C` alternating -/
theorem block_zero (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C))
    {i j : Fin n} (hi : i ∈ P) (hj : j ∉ P) : A i j = 0 := by
  have h := hAC.transpose_eq_neg
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
  rw [AtC_apply P A C hC, AtC_apply P A C hC] at h1
  simp [hi, hj] at h1
  exact h1

theorem A_alt_on (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C)) (y : Fin n → K) :
    ∑ i ∈ P, ∑ j ∈ P, y i * A i j * y j = 0 := by
  have h := hAC (hat P y)
  simp only [dotProduct, mulVec, AtC_apply P A C hC, hat] at h
  have h' : ∑ i ∈ P, ∑ j ∈ P, y i * (A j i * y j) = 0 := by
    rw [← h]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, if_neg, ite_self]
    simp only [Finset.sum_ite_mem, Finset.univ_inter, ite_self, ite_eq_left_iff]
    simp only [Finset.inter_self, Finset.mul_sum]
  rw [← h', Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring



/-- Extension by zero of an invertible alternating matrix on `P`. -/
theorem exists_alt_ext (P : Finset (Fin n)) (hP : Even P.card) :
    ∃ J : Matrix (Fin n) (Fin n) K, (∀ i j, i ∉ P ∨ j ∉ P → J i j = 0) ∧
      (∀ y, y ⬝ᵥ (J *ᵥ y) = 0) ∧
      (∀ x, (∀ i ∈ P, (J *ᵥ x) i = 0) → ∀ i ∈ P, x i = 0) := by
  classical
  obtain ⟨J0, hJ0a, hJ0i⟩ := exists_alt_inj_of_even (K := K) P hP
  let J : Matrix (Fin n) (Fin n) K := fun i j => if h : i ∈ P ∧ j ∈ P then J0 ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  have hmv : ∀ (x : Fin n → K) (i : Fin n) (hi : i ∈ P),
      (J *ᵥ x) i = (J0 *ᵥ (fun p : P => x p)) ⟨i, hi⟩ := by
    intro x i hi
    simp only [mulVec, dotProduct, J]
    have e1 : ∑ q : P, J0 ⟨i, hi⟩ q * x q =
        ∑ j ∈ P, (if h : j ∈ P then J0 ⟨i, hi⟩ ⟨j, h⟩ * x j else 0) := by
      rw [← Finset.sum_attach P (fun j => if h : j ∈ P then J0 ⟨i, hi⟩ ⟨j, h⟩ * x j else 0)]
      rw [← Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp
    rw [e1]
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp [hi, hj]
    · intro j _ hj
      simp [hj]
  refine ⟨J, ?_, ?_, ?_⟩
  · intro i j hij
    have : ¬ (i ∈ P ∧ j ∈ P) := fun h => by rcases hij with h' | h' <;> tauto
    simp [J, this]
  · intro y
    have hzero : ∀ i ∉ P, (J *ᵥ y) i = 0 := by
      intro i hi
      simp [mulVec, dotProduct, J, hi]
    have e1 : y ⬝ᵥ (J *ᵥ y) = ∑ i ∈ P, y i * (J *ᵥ y) i := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ P)]
      intro i _ hi
      simp [hzero i hi]
    rw [e1]
    have := hJ0a (fun p : P => y p)
    simp only [dotProduct] at this
    rw [← this]
    rw [← Finset.sum_attach P (fun i => y i * (J *ᵥ y) i)]
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hmv y q.1 q.2]
  · intro x hx i hi
    have hz : J0 *ᵥ (fun p : P => x p) = 0 := by
      funext p
      have := hx p.1 p.2
      rw [hmv x p.1 p.2] at this
      simpa using this
    have := hJ0i _ hz
    exact congrFun this ⟨i, hi⟩



theorem sum_univ_eq_P (P : Finset (Fin n)) (f : Fin n → K) (hf : ∀ j ∉ P, f j = 0) :
    ∑ j, f j = ∑ j ∈ P, f j :=
  (Finset.sum_subset (Finset.subset_univ P) fun j _ hj => hf j hj).symm

theorem pivot_normalized (P : Finset (Fin n)) (hP : Even P.card) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C))
    (hinj : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) :
    ∃ S : Matrix (Fin n) (Fin n) K, Alt S ∧ ∀ x, (A + S * C) *ᵥ x = 0 → x = 0 := by
  classical
  obtain ⟨J, hJz, hJa, hJi⟩ := exists_alt_ext (K := K) P hP
  let AP : Matrix (Fin n) (Fin n) K := fun i j => if i ∈ P ∧ j ∈ P then A i j else 0
  have hAPmv : ∀ (x : Fin n → K) (i : Fin n), (AP *ᵥ x) i = if i ∈ P then ∑ j ∈ P, A i j * x j else 0 := by
    intro x i
    simp only [mulVec, dotProduct, AP]
    by_cases hi : i ∈ P
    · simp only [hi, true_and, if_true]
      rw [sum_univ_eq_P P]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp [hj]
      · intro j hj; simp [hj]
    · simp [hi]
  refine ⟨J - AP, ?_, ?_⟩
  · intro y
    rw [Matrix.sub_mulVec, dotProduct_sub, hJa y, zero_sub, neg_eq_zero]
    have : y ⬝ᵥ (AP *ᵥ y) = ∑ i ∈ P, ∑ j ∈ P, y i * A i j * y j := by
      simp only [dotProduct, hAPmv]
      rw [sum_univ_eq_P P]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [hi, if_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      · intro i hi; simp [hi]
    rw [this]; exact A_alt_on P A C hC hAC y
  · intro x hx
    have hCx := mulVec_diag P C hC x
    have hrow : ∀ i ∈ P, (J *ᵥ x) i = 0 := by
      intro i hi
      have h1 := congrFun hx i
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hCx, Matrix.sub_mulVec] at h1
      have hA : (A *ᵥ x) i = ∑ j ∈ P, A i j * x j := by
        simp only [mulVec, dotProduct]
        rw [sum_univ_eq_P P]
        intro j hj
        rw [block_zero P A C hC hAC hi hj]; simp
      have hAP : (AP *ᵥ hat P x) i = ∑ j ∈ P, A i j * x j := by
        rw [hAPmv, if_pos hi]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [hat, hj]
      have hJ : (J *ᵥ hat P x) i = (J *ᵥ x) i := by
        simp only [mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ P
        · simp [hat, hj]
        · simp [hJz i j (Or.inr hj)]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1
      rw [hA, hAP, hJ] at h1
      linear_combination h1
    have hxP := hJi x hrow
    have hhat : hat P x = 0 := by
      funext i
      by_cases hi : i ∈ P
      · simp [hat, hi, hxP i hi]
      · simp [hat, hi]
    have hCx0 : C *ᵥ x = 0 := by rw [hCx, hhat]
    refine hinj x ?_ hCx0
    have := hx
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hCx0, Matrix.mulVec_zero, add_zero] at this
    exact this



/-- antisymmetry of `A` on `P` (consequence of `Aᵀ C` alternating). -/
theorem A_antisym_P (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C))
    {i j : Fin n} (hi : i ∈ P) (hj : j ∈ P) : A i j = - A j i := by
  have h := hAC.transpose_eq_neg
  have h1 := congrFun (congrFun h i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
  rw [AtC_apply P A C hC, AtC_apply P A C hC] at h1
  simp [hi, hj] at h1
  linear_combination h1

theorem A_diag_P (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C))
    {i : Fin n} (hi : i ∈ P) : A i i = 0 := by
  have h := hAC (Pi.single i 1)
  have h' : (Aᵀ * C) i i = 0 := by
    simpa [Matrix.mulVec_single_one, dotProduct_single] using h
  rw [AtC_apply P A C hC] at h'
  simpa [hi] using h'

/-- **Scaling** one pivot coordinate: `A + S₂ C = R (A + S C) R` with `R = diag(λ at p₀, 1 elsewhere)`. -/
theorem scale_normalized (P : Finset (Fin n)) (A C : Matrix (Fin n) (Fin n) K)
    (hC : ∀ i j, C i j = if i = j ∧ i ∈ P then 1 else 0) (hAC : Alt (Aᵀ * C))
    (S : Matrix (Fin n) (Fin n) K) (hS : Alt S) {p₀ : Fin n} (hp : p₀ ∈ P) (lam : K) :
    ∃ S₂ : Matrix (Fin n) (Fin n) K, Alt S₂ ∧
      A + S₂ * C = diagonal (fun i => if i = p₀ then lam else 1) * (A + S * C) *
        diagonal (fun i => if i = p₀ then lam else 1) := by
  classical
  set R : Matrix (Fin n) (Fin n) K := diagonal (fun i => if i = p₀ then lam else 1) with hR
  set μ : K := lam - 1 with hμ
  set Corr : Matrix (Fin n) (Fin n) K :=
    Matrix.of fun i j => μ * (A i p₀ * (if j = p₀ then 1 else 0) - (if i = p₀ then 1 else 0) * A j p₀) with hCorr
  have hCdiag : C = diagonal (fun i => if i ∈ P then 1 else 0) := by
    ext i j
    rw [hC]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.diagonal_apply_ne _ hij]
  have hCR : C * R = R * C := by
    rw [hCdiag, hR, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hkey : Corr * C = R * A * R - A := by
    ext i j
    rw [hCdiag, Matrix.mul_diagonal, hR, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [hCorr, Matrix.of_apply, hμ]
    have hdiag := A_diag_P P A C hC hAC hp
    by_cases hi : i = p₀ <;> by_cases hj : j = p₀
    · subst hi; subst hj; simp [hdiag]
    · subst hi
      by_cases hjP : j ∈ P
      · have := A_antisym_P P A C hC hAC hp hjP
        simp [hj, hjP, this]; ring
      · have := block_zero P A C hC hAC hp hjP
        simp [hj, hjP, this]
    · subst hj; simp [hi, hp]; ring
    · simp [hi, hj]
  refine ⟨R * S * R + Corr, ?_, ?_⟩
  · apply Alt.add'
    · have := hS.conj R
      have hRT : Rᵀ = R := by rw [hR, diagonal_transpose]
      rwa [hRT] at this
    · intro y
      simp only [hCorr, dotProduct, mulVec, Matrix.of_apply]
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul]
      rw [sub_eq_zero]
      conv_rhs => rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
  · calc A + (R * S * R + Corr) * C = A + R * S * R * C + Corr * C := by rw [Matrix.add_mul]; abel
      _ = R * A * R + R * S * R * C := by rw [hkey]; abel
      _ = R * (A + S * C) * R := by
          rw [Matrix.mul_add, Matrix.add_mul]
          congr 1
          calc R * S * R * C = R * S * (R * C) := by simp only [Matrix.mul_assoc]
            _ = R * S * (C * R) := by rw [hCR]
            _ = R * (S * C) * R := by simp only [Matrix.mul_assoc]

theorem det_ne_zero_of_inj {M : Matrix (Fin n) (Fin n) K} (h : ∀ x, M *ᵥ x = 0 → x = 0) :
    M.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  exact hv (h v hMv)

/-- Pivot lemma: from the rank normal form of `C`. -/
theorem pivot_lemma (A C : Matrix (Fin n) (Fin n) K) (hAC : Alt (Aᵀ * C))
    (hinj : ∀ x, A *ᵥ x = 0 → C *ᵥ x = 0 → x = 0) (heven : Even C.rank) :
    ∃ S : Matrix (Fin n) (Fin n) K, Alt S ∧ (A + S * C).det ≠ 0 ∧
      (0 < C.rank → ∀ lam : K, ∃ S₂ : Matrix (Fin n) (Fin n) K, Alt S₂ ∧
        (A + S₂ * C).det = lam ^ 2 * (A + S * C).det) := by
  classical
  obtain ⟨V, U, e, hV, hU, hVCU⟩ := Matrix.exists_rank_normal_form C
  let P : Finset (Fin n) := Finset.univ.filter fun i => (e i).isLeft
  have hCnf : ∀ i j, (V * C * U) i j = if i = j ∧ i ∈ P then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun hVCU i) j
    rw [h]
    simp only [Matrix.submatrix_apply, P, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hei : e i with a | a <;> rcases hej : e j with b | b
    · have : i = j ↔ a = b := by
        constructor
        · intro hij; subst hij; rw [hei] at hej; exact Sum.inl_injective hej
        · intro hab; subst hab; exact e.injective (hei.trans hej.symm)
      simp [Matrix.fromBlocks, Matrix.one_apply, this]
    · have : i ≠ j := fun hij => by subst hij; rw [hei] at hej; cases hej
      simp [Matrix.fromBlocks, this]
    · have : i ≠ j := fun hij => by subst hij; rw [hei] at hej; cases hej
      simp [Matrix.fromBlocks, this]
    · simp [Matrix.fromBlocks]
  have hPcard : P.card = C.rank := by
    have hP : P = (Finset.univ : Finset (Fin C.rank)).image (fun a => e.symm (Sum.inl a)) := by
      ext i
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        rcases hei : e i with a | a
        · exact ⟨a, by rw [← hei]; simp⟩
        · rw [hei] at hi; simp at hi
      · rintro ⟨a, rfl⟩; simp
    rw [hP, Finset.card_image_of_injective _ (fun a b hab => Sum.inl_injective (e.symm.injective hab))]
    simp
  have hPeven : Even P.card := hPcard ▸ heven
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUdet : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hVdet
  have hVW : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hVdet
  have hUiU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hUdet
  have hUUi : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hUdet
  have hWTVT : (V⁻¹)ᵀ * Vᵀ = 1 := by rw [← Matrix.transpose_mul, hVW, Matrix.transpose_one]
  have hVTWT : Vᵀ * (V⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, hWV, Matrix.transpose_one]
  let A' : Matrix (Fin n) (Fin n) K := (V⁻¹)ᵀ * A * U
  let C' : Matrix (Fin n) (Fin n) K := V * C * U
  have hAC' : Alt (A'ᵀ * C') := by
    have e : A'ᵀ * C' = Uᵀ * (Aᵀ * C) * U := by
      calc A'ᵀ * C' = (Uᵀ * Aᵀ * V⁻¹) * (V * C * U) := by
            simp [A', C', Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = Uᵀ * (Aᵀ * (V⁻¹ * V) * C) * U := by simp only [Matrix.mul_assoc]
        _ = Uᵀ * (Aᵀ * C) * U := by rw [hWV]; simp [Matrix.mul_assoc]
    rw [e]; exact hAC.conj U
  have cancel_mv : ∀ (M N : Matrix (Fin n) (Fin n) K), M * N = 1 → ∀ v, M *ᵥ (N *ᵥ v) = v := by
    intro M N h v; rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have hA'mv : ∀ x, A' *ᵥ x = (V⁻¹)ᵀ *ᵥ (A *ᵥ (U *ᵥ x)) := by
    intro x; simp only [A']; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hC'mv : ∀ x, C' *ᵥ x = V *ᵥ (C *ᵥ (U *ᵥ x)) := by
    intro x; simp only [C']; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hinj' : ∀ x, A' *ᵥ x = 0 → C' *ᵥ x = 0 → x = 0 := by
    intro x h1 h2
    have e1 : A *ᵥ (U *ᵥ x) = 0 := by
      have : A *ᵥ (U *ᵥ x) = Vᵀ *ᵥ (A' *ᵥ x) := by
        rw [hA'mv, cancel_mv _ _ hVTWT]
      rw [this, h1, Matrix.mulVec_zero]
    have e2 : C *ᵥ (U *ᵥ x) = 0 := by
      have : C *ᵥ (U *ᵥ x) = V⁻¹ *ᵥ (C' *ᵥ x) := by
        rw [hC'mv, cancel_mv _ _ hWV]
      rw [this, h2, Matrix.mulVec_zero]
    have e3 := hinj _ e1 e2
    have : x = U⁻¹ *ᵥ (U *ᵥ x) := (cancel_mv _ _ hUiU x).symm
    rw [this, e3, Matrix.mulVec_zero]
  obtain ⟨S', hS'a, hS'i⟩ := pivot_normalized P hPeven A' C' hCnf hAC' hinj'
  have eT : ∀ S'' : Matrix (Fin n) (Fin n) K,
      A' + S'' * C' = (V⁻¹)ᵀ * (A + (Vᵀ * S'' * V) * C) * U := by
    intro S''
    have h2 : (V⁻¹)ᵀ * ((Vᵀ * S'' * V) * C) * U = S'' * (V * C * U) := by
      calc _ = ((V⁻¹)ᵀ * Vᵀ) * S'' * (V * C * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hWTVT, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, h2]
  have hdV : ((V⁻¹)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    have := congrArg Matrix.det hWV
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact left_ne_zero_of_mul_eq_one this
  have hdU : U.det ≠ 0 := hUdet.ne_zero
  have hdetrel : ∀ S'' : Matrix (Fin n) (Fin n) K,
      (A' + S'' * C').det = ((V⁻¹)ᵀ).det * (A + (Vᵀ * S'' * V) * C).det * U.det := by
    intro S''; rw [eT S'', Matrix.det_mul, Matrix.det_mul]
  refine ⟨Vᵀ * S' * V, hS'a.conj V, ?_, ?_⟩
  · refine det_ne_zero_of_inj fun y hy => ?_
    have hx : (A' + S' * C') *ᵥ (U⁻¹ *ᵥ y) = 0 := by
      rw [eT S', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cancel_mv _ _ hUUi, hy,
        Matrix.mulVec_zero]
    have h0 := hS'i _ hx
    have : y = U *ᵥ (U⁻¹ *ᵥ y) := (cancel_mv _ _ hUUi y).symm
    rw [this, h0, Matrix.mulVec_zero]
  · intro hrank lam
    obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (hPcard ▸ hrank)
    obtain ⟨S₂', hS₂'a, hS₂'e⟩ := scale_normalized P A' C' hCnf hAC' S' hS'a hp₀ lam
    refine ⟨Vᵀ * S₂' * V, hS₂'a.conj V, ?_⟩
    have h1 := hdetrel S'
    have h2 := hdetrel S₂'
    rw [hS₂'e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h2
    have hRdet : ∏ i : Fin n, (if i = p₀ then lam else 1) = lam := by
      rw [Finset.prod_eq_single p₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hRdet] at h2
    have hne : ((V⁻¹)ᵀ).det * U.det ≠ 0 := mul_ne_zero hdV hdU
    apply mul_left_cancel₀ hne
    calc ((V⁻¹)ᵀ).det * U.det * (A + (Vᵀ * S₂' * V) * C).det
        = ((V⁻¹)ᵀ).det * (A + (Vᵀ * S₂' * V) * C).det * U.det := by ring
      _ = lam * (A' + S' * C').det * lam := by rw [← h2]
      _ = ((V⁻¹)ᵀ).det * U.det * (lam ^ 2 * (A + (Vᵀ * S' * V) * C).det) := by
          rw [h1]; ring

end CFSG.LeanEval.Ore
