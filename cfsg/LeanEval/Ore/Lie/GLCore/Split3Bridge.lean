module

public import LeanEval.Ore.Lie.GLCore.Split
public import LeanEval.Ore.Lie.GLCore.SplitCommon
public import LeanEval.Ore.Lie.GLCore.Split3Main
public import LeanEval.Ore.Lie.GLCore.Split3YZ

/-!
# From abstract data `Adm` to `SplitData` (matrix level), and `split_three` for `n ≥ 4`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

/-- The functional `v ↦ r ⬝ᵥ v`. -/
def dualOfVec {m : ℕ} (r : Fin m → K) : Module.Dual K (Fin m → K) where
  toFun v := r ⬝ᵥ v
  map_add' v w := by simp [dotProduct_add]
  map_smul' c v := by simp [dotProduct_smul]

/-- **Bridge**: abstract biorthogonal data for `toLin' A` give `SplitData 2 A c0 r0 Good3`. -/
theorem splitData_of_adm (n : ℕ) (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K)
    (c0 r0 : Fin (2 + n) → K) (x : Fin 2 → (Fin (2 + n) → K))
    (ℓ : Fin 2 → Module.Dual K (Fin (2 + n) → K))
    (h : Adm (Matrix.toLin' A) c0 (dualOfVec r0) x ℓ) : SplitData 2 A c0 r0 Good3 := by
  set Xm : Matrix (Fin (2 + n)) (Fin 2) K := Matrix.of fun i j => x j i with hXm
  set Lm : Matrix (Fin 2) (Fin (2 + n)) K :=
    Matrix.of fun j i => ℓ j (fun k => if i = k then 1 else 0) with hLm
  have hLv : ∀ (v : Fin (2 + n) → K) j, (Lm *ᵥ v) j = ℓ j v := by
    intro v j
    rw [LinearMap.pi_apply_eq_sum_univ (ℓ j) v]
    simp [Matrix.mulVec, dotProduct, hLm, mul_comm]
  have hXc : ∀ {p : Type} (M : Matrix p (Fin (2 + n)) K) i j, (M * Xm) i j = (M *ᵥ x j) i := by
    intro M i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, hXm]
  have hTv : ∀ v, Matrix.toLin' A v = A *ᵥ v := fun v => rfl
  have hshf : ∀ v, shf (Matrix.toLin' A) 1 v = (A - 1) *ᵥ v := by
    intro v; simp [shf, Matrix.sub_mulVec]
  have h1 : Lm * Xm = 1 := by
    ext i j
    rw [Matrix.mul_apply] 
    have := h.b1 i j
    rw [← hLv] at this
    simp only [hLm, Matrix.of_apply, hXm] at this ⊢
    rw [Matrix.one_apply]
    rw [← this]
    simp [Matrix.mulVec, dotProduct]
  obtain ⟨Y, Z, hY, hZ, hZX, hYZ⟩ := exists_YZ 2 n Xm Lm h1
  have hLT : ∀ v, Lm *ᵥ ((A - 1) *ᵥ v) = fun i => ℓ i (shf (Matrix.toLin' A) 1 v) := by
    intro v; ext i; rw [hLv, hshf]
  have h2 : Lm * (A - 1) * Xm = 0 := by
    ext i j
    rw [hXc, ← Matrix.mulVec_mulVec, hLT]
    simpa using h.b2 i j
  have h3 : (A - 1) * Xm ≠ 0 := by
    obtain ⟨j, hj⟩ := h.b3
    intro h0; apply hj
    rw [hshf]; ext k
    have := congrFun (congrFun h0 k) j
    rw [hXc] at this; simpa using this
  have h4 : Lm * (A - 1) * Y ≠ 0 := by
    obtain ⟨i, v, hiv⟩ := h.b4
    intro h0
    have hall : Lm * (A - 1) = 0 := by
      have e : Lm * (A - 1) = Lm * (A - 1) * (Y * Z + Xm * Lm) := by rw [hYZ, Matrix.mul_one]
      rw [e, Matrix.mul_add, ← Matrix.mul_assoc _ Y Z, ← Matrix.mul_assoc _ Xm Lm, h0, h2]; simp
    apply hiv
    have := congrFun (congrArg (fun M => M *ᵥ v) hall) i
    rw [← Matrix.mulVec_mulVec, hLT] at this
    simpa using this
  have h5 : Lm *ᵥ c0 ≠ 0 := by
    obtain ⟨i, hi⟩ := h.b5
    intro h0; apply hi; rw [← hLv, h0]; rfl
  have h6 : r0 ᵥ* Xm ≠ 0 := by
    obtain ⟨j, hj⟩ := h.b6
    intro h0; apply hj
    have := congrFun h0 j
    simpa [dualOfVec, Matrix.vecMul, dotProduct, hXm] using this
  have hrk : ∀ ε : K, (ε = 1 ∨ ε = -1) → 4 ≤ (A - ε • 1 + ε • (Xm * Lm)).rank := by
    intro ε hε
    have hb7 := h.b7 ε hε
    have hlin : Matrix.toLin' (A - ε • (1 : Matrix (Fin (2 + n)) (Fin (2 + n)) K) + ε • (Xm * Lm)) =
        shf (Matrix.toLin' A) ε + ε • Pm x ℓ := by
      refine LinearMap.ext fun v => ?_
      ext k
      simp only [Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, LinearMap.add_apply, shf, LinearMap.sub_apply,
        LinearMap.smul_apply, LinearMap.id_apply, Pm, LinearMap.sum_apply, LinearMap.smulRight_apply,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      have hLv2 : ∀ (v : Fin (2 + n) → K) i, ∑ x, v x * Lm i x = ℓ i v := by
        intro v i; rw [← hLv]; simp [Matrix.mulVec, dotProduct, mul_comm]
      simp [Matrix.mulVec, dotProduct, hXm, Fin.sum_univ_two, hLv2, mul_comm]
    have hr : (A - ε • (1 : Matrix (Fin (2 + n)) (Fin (2 + n)) K) + ε • (Xm * Lm)).rank =
        finrank K (LinearMap.range (Matrix.toLin' (A - ε • (1 : Matrix (Fin (2 + n)) (Fin (2 + n)) K)
          + ε • (Xm * Lm)))) := rfl
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Matrix.toLin' (A - ε • (1 : Matrix (Fin (2 + n)) (Fin (2 + n)) K) + ε • (Xm * Lm)))
    rw [hlin] at hrn hr
    have hdim : finrank K (Fin (2 + n) → K) = 2 + n := by simp
    rw [hdim] at hb7 hrn
    omega
  have hG : Good3 (Z * A * Y - (Z * A * Xm) * (Lm * A * Y)) := by
    right
    have e1 := rank_schur_sub_add 2 n A Xm Lm Y Z h1 h2 hY hZ hZX hYZ 1
    have e2 := rank_schur_sub_add 2 n A Xm Lm Y Z h1 h2 hY hZ hZX hYZ (-1)
    have r1 := hrk 1 (Or.inl rfl)
    have r2 := hrk (-1) (Or.inr rfl)
    refine ⟨?_, ?_⟩
    · simp only [one_smul] at e1 r1
      omega
    · simp only [neg_smul, one_smul, sub_neg_eq_add] at e2 r2
      omega
  exact splitData_of_biorth 2 n A c0 r0 Good3 Xm Lm Y Z h1 h2 hY hZ hZX hYZ h3 h4 h5 h6 hG

/-- `split_three` for `n ≥ 4` (i.e. `N = n + 2 ≥ 6`). -/
theorem split_three_large [Finite K] (hK : Nat.card K = 3) (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1) (hA : Good3 A) (h1 : A ≠ 1)
    (c0 r0 : Fin (2 + n) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    SplitData 2 A c0 r0 Good3 := by
  have hu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  let Ae : (Fin (2 + n) → K) ≃ₗ[K] (Fin (2 + n) → K) :=
    LinearEquiv.ofLinear (Matrix.toLin' A) (Matrix.toLin' A⁻¹)
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hu, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hu, Matrix.toLin'_one])
  have hAe : (Ae : (Fin (2 + n) → K) →ₗ[K] (Fin (2 + n) → K)) = Matrix.toLin' A := rfl
  have hshf : ∀ ε : K, shf (Matrix.toLin' A) ε = Matrix.toLin' (A - ε • 1) := by
    intro ε; refine LinearMap.ext fun v => ?_
    simp [shf, Matrix.sub_mulVec]
  have hrk : ∀ ε : K, finrank K (LinearMap.range (shf (Matrix.toLin' A) ε)) = (A - ε • 1).rank := by
    intro ε; rw [hshf]; rfl
  obtain ⟨h1', h2'⟩ := hA.resolve_left h1
  have hr2 : ∀ ε : K, (ε = 1 ∨ ε = -1) →
      2 ≤ finrank K (LinearMap.range (shf (Ae : (Fin (2 + n) → K) →ₗ[K] (Fin (2 + n) → K)) ε)) := by
    intro ε hε
    rw [hAe, hrk]
    rcases hε with rfl | rfl
    · simpa using h1'
    · simpa using h2'
  have hr0' : dualOfVec r0 ≠ 0 := by
    intro h; apply hr; ext k
    have := LinearMap.congr_fun h (Pi.single k 1)
    simpa [dualOfVec] using this
  have hN : 6 ≤ finrank K (Fin (2 + n) → K) := by simp; omega
  obtain ⟨x, ℓ, hadm⟩ := exists_adm hK hN Ae hr2 c0 hc (dualOfVec r0) hr0'
  exact splitData_of_adm n A c0 r0 x ℓ hadm


end CFSG.LeanEval.Ore.GLCore
