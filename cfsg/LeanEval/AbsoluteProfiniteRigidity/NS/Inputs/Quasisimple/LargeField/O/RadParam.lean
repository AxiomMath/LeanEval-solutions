module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Param
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.Om.Shape

/-!
# Parametrisation of `R⁺` (node `om_lf_radparam`)

Every `u ∈ Rp m M₀` is `omp_u M₀ T N` for a pair `(T, N)` with `T + NᵀM₀N` of zero quadratic form.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open Matrix NikolovSegal.Quasisimple.Width.Om

variable {K : Type} [Field K] {m : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The `(X, Y)`-block. -/
@[expose] def uT (u : GL (OI m κ) K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inr j)

/-- The `(V₀, Y)`-block. -/
@[expose] def uN (u : GL (OI m κ) K) : Matrix κ (Fin m) K :=
  Matrix.of fun k j => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inr j)

/-- The `(X, V₀)`-block. -/
@[expose] def uA (u : GL (OI m κ) K) : Matrix (Fin m) κ K :=
  Matrix.of fun i k => (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k))

theorem om_Rp_mulVec (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀)
    (v : OI m κ → K) :
    (u : Matrix (OI m κ) (OI m κ) K) *ᵥ v =
      omp_ins (vx v + uA u *ᵥ vz v + uT u *ᵥ vy v) (vz v + uN u *ᵥ vy v) (vy v) := by
  have key := hu.2
  funext r
  rcases r with (i | k) | j
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inl]
    have e1 : ∀ i', (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inl i')) =
        if i = i' then 1 else 0 := fun i' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    simp only [e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp [vx, vz, vy, uA, uT, Matrix.mulVec, dotProduct, add_assoc]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inl, Sum.elim_inr]
    have e0 : ∀ i', (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inl i')) = 0 := fun i' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    have e1 : ∀ k', (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inr k)) (.inl (.inr k')) =
        if k = k' then 1 else 0 := fun k' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    simp only [e0, e1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, zero_add]
    simp [vx, vz, vy, uN, Matrix.mulVec, dotProduct]
  · simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, omp_ins, Sum.elim_inr]
    have e0 : ∀ i', (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inl i')) = 0 := fun i' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    have e1 : ∀ k', (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inl (.inr k')) = 0 := fun k' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    have e2 : ∀ j', (u : Matrix (OI m κ) (OI m κ) K) (.inr j) (.inr j') =
        if j = j' then 1 else 0 := fun j' => by
      rw [key _ _ (by simp [rk])]; simp [Matrix.one_apply]
    simp only [e0, e1, e2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const_zero, zero_add]
    simp [vy]

theorem om_Qf_ins (M₀ : Matrix κ κ K) (a : Fin m → K) (b : κ → K) (c : Fin m → K) :
    Qf M₀ (omp_ins a b c) = a ⬝ᵥ c + b ⬝ᵥ (M₀ *ᵥ b) := by
  simp only [Qf, omp_vx_ins, omp_vy_ins, omp_vz_ins]

theorem om_Rp_param (M₀ : Matrix κ κ K) {u : GL (OI m κ) K} (hu : u ∈ Rp m M₀) :
    (∀ y, (uT u *ᵥ y) ⬝ᵥ y + (uN u *ᵥ y) ⬝ᵥ (M₀ *ᵥ (uN u *ᵥ y)) = 0) ∧
      (u : Matrix (OI m κ) (OI m κ) K) = omp_u M₀ (uT u) (uN u) := by
  have hiso : ∀ (z : κ → K) (y : Fin m → K),
      (uA u *ᵥ z + uT u *ᵥ y) ⬝ᵥ y + (z + uN u *ᵥ y) ⬝ᵥ (M₀ *ᵥ (z + uN u *ᵥ y)) =
        z ⬝ᵥ (M₀ *ᵥ z) := by
    intro z y
    have h := hu.1 (omp_ins 0 z y)
    rw [om_Rp_mulVec M₀ hu, om_Qf_ins, om_Qf_ins] at h
    simp only [omp_vx_ins, omp_vy_ins, omp_vz_ins, zero_add, Pi.zero_apply, zero_dotProduct] at h
    simpa [add_dotProduct] using h
  have hT : ∀ y, (uT u *ᵥ y) ⬝ᵥ y + (uN u *ᵥ y) ⬝ᵥ (M₀ *ᵥ (uN u *ᵥ y)) = 0 := by
    intro y
    simpa using hiso 0 y
  refine ⟨hT, ?_⟩
  have hcross : ∀ (z : κ → K) (y : Fin m → K), (uA u *ᵥ z) ⬝ᵥ y + z ⬝ᵥ (M₀ *ᵥ (uN u *ᵥ y)) +
      (uN u *ᵥ y) ⬝ᵥ (M₀ *ᵥ z) = 0 := by
    intro z y
    have h := hiso z y
    have h2 := hT y
    simp only [add_dotProduct, dotProduct_add, Matrix.mulVec_add] at h
    linear_combination h - h2
  have hA : ∀ i k, uA u i k = -(∑ l, uN u l i * (M₀ k l + M₀ l k)) := by
    intro i k
    have h := hcross (Pi.single k 1) (Pi.single i 1)
    have e1 : (uA u *ᵥ (Pi.single k 1 : κ → K)) ⬝ᵥ (Pi.single i 1 : Fin m → K) = uA u i k := by
      simp [Matrix.mulVec_single_one, dotProduct_single, Matrix.col_apply]
    have e2 : (Pi.single k 1 : κ → K) ⬝ᵥ (M₀ *ᵥ (uN u *ᵥ (Pi.single i 1 : Fin m → K))) =
        ∑ l, M₀ k l * uN u l i := by
      rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
      simp [Matrix.mulVec, dotProduct, Matrix.col_apply]
    have e3 : (uN u *ᵥ (Pi.single i 1 : Fin m → K)) ⬝ᵥ (M₀ *ᵥ (Pi.single k 1 : κ → K)) =
        ∑ l, uN u l i * M₀ l k := by
      simp [Matrix.mulVec_single_one, dotProduct, Matrix.col_apply]
    rw [e1, e2, e3] at h
    have : uA u i k = -(∑ l, M₀ k l * uN u l i + ∑ l, uN u l i * M₀ l k) := by linear_combination h
    rw [this, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun l _ => by ring
  have key := hu.2
  ext r c
  rcases r with (i | k) | j <;> rcases c with (i' | k') | j'
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]
  · rw [show (u : Matrix (OI m κ) (OI m κ) K) (.inl (.inl i)) (.inl (.inr k')) = uA u i k' from rfl,
      hA]
    simp [omp_u, Matrix.fromBlocks, Matrix.mul_apply, Matrix.add_apply, add_comm]
  · simp [omp_u, Matrix.fromBlocks, uT]
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]
  · simp [omp_u, Matrix.fromBlocks, uN]
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]
  · rw [key _ _ (by simp [rk])]
    simp [omp_u, Matrix.fromBlocks, Matrix.one_apply]

