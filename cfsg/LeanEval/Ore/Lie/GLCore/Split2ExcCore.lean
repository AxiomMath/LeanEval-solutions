module

public import LeanEval.Ore.Lie.GLCore.Split2Biorth
public import LeanEval.Ore.Lie.GLCore.PhiOne
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# split_two exceptional classes: generic biorthogonal data adapted to `W = span x`, `E = span e`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

/-- The functional `v ↦ w ⬝ᵥ v`. -/
@[expose] def dotF (w : Fin 6 → K) : (Fin 6 → K) →ₗ[K] K where
  toFun v := w ⬝ᵥ v
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp] theorem dotF_apply (w v : Fin 6 → K) : dotF w v = w ⬝ᵥ v := rfl

theorem exc_core (x e : Fin 3 → (Fin 6 → K)) (hx : LinearIndependent K x)
    (he : LinearIndependent K e)
    (hd : Disjoint (Submodule.span K (Set.range x)) (Submodule.span K (Set.range e)))
    (c0 : Fin 6 → K) (hc0 : c0 ∉ Submodule.span K (Set.range e)) :
    ∃ (L : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (Y : Matrix (Fin 6) (Fin 3) K)
      (Z : Matrix (Fin 3) (Fin 6) K),
      (∀ j, L (x j) = Pi.single j 1) ∧ (∀ j, L (e j) = 0) ∧ L c0 ≠ 0 ∧
      (∀ v, L v = 0 → v ∈ Submodule.span K (Set.range e)) ∧
      LinearMap.toMatrix' L * Y = 0 ∧ Z * Y = 1 ∧ Z * colMat x = 0 ∧
      Y * Z + colMat x * LinearMap.toMatrix' L = 1 := by
  obtain ⟨L, hLx, hLE, hLc, -⟩ := exists_functionals x _ c0 c0 hx hd hc0 hc0
  have hLe : ∀ j, L (e j) = 0 := fun j => hLE _ (Submodule.subset_span ⟨j, rfl⟩)
  have hLX : ∀ a, L (colMat x *ᵥ a) = a := L_colMat L x hLx
  have hsurj : Function.Surjective L := fun a => ⟨colMat x *ᵥ a, hLX a⟩
  have hker : Module.finrank K (LinearMap.ker L) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h
    simp at h
    omega
  have hle : Submodule.span K (Set.range e) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hLe j
  have hfe : Module.finrank K (Submodule.span K (Set.range e)) = 3 := by
    rw [finrank_span_eq_card he]; simp
  have heq : Submodule.span K (Set.range e) = LinearMap.ker L :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfe, hker])
  obtain ⟨Y, Z, h1, h2, h3, h4⟩ := s2_exists_YZ 3 L x hLx
  exact ⟨L, Y, Z, hLx, hLe, hLc, fun v hv => by rw [heq]; exact hv, h1, h2, h3, h4⟩


theorem mul_colMat_apply {m : Type*} [Fintype m] {N : ℕ} (x : Fin 3 → (Fin N → K))
    (M : Matrix m (Fin N) K) (i : m)
    (j : Fin 3) : (M * colMat x) i j = (M *ᵥ x j) i := by
  simp [colMat, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem exc_LX (L : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (x : Fin 3 → (Fin 6 → K))
    (hLx : ∀ j, L (x j) = Pi.single j 1) : LinearMap.toMatrix' L * colMat x = 1 := by
  have hLm : ∀ v, LinearMap.toMatrix' L *ᵥ v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rw [Matrix.ext_iff_mulVec]
  intro a
  rw [← Matrix.mulVec_mulVec, hLm, L_colMat L x hLx, Matrix.one_mulVec]

theorem exc_LTX (A : Matrix (Fin 6) (Fin 6) K) (L : (Fin 6 → K) →ₗ[K] (Fin 3 → K))
    (x : Fin 3 → (Fin 6 → K)) (hT : ∀ j, L ((A - 1) *ᵥ x j) = 0) :
    LinearMap.toMatrix' L * (A - 1) * colMat x = 0 := by
  have hLm : ∀ v, LinearMap.toMatrix' L *ᵥ v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  ext i j
  rw [mul_colMat_apply, ← Matrix.mulVec_mulVec, hLm, hT j]
  simp

/-- The conclusion of `split2_biorth_exc` for `n = 3`. -/
@[expose] def ExcConcl (A : Matrix (Fin 6) (Fin 6) K) (c0 r0 : Fin 6 → K) : Prop :=
  ∃ (Xm : Matrix (Fin 6) (Fin 3) K) (Lm : Matrix (Fin 3) (Fin 6) K)
      (Y : Matrix (Fin 6) (Fin 3) K) (Z : Matrix (Fin 3) (Fin 6) K),
      Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧
      Y * Z + Xm * Lm = 1 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) * Y ≠ 0 ∧ Lm *ᵥ c0 ≠ 0 ∧
      r0 ᵥ* Xm ≠ 0 ∧
      (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) = 1 ∨
        2 ≤ (Z * A * Y - (Z * A * Xm) * (Lm * A * Y) - 1).rank)

theorem exc_assemble (A : Matrix (Fin 6) (Fin 6) K) (c0 r0 : Fin 6 → K)
    (x : Fin 3 → (Fin 6 → K)) (L : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (Y : Matrix (Fin 6) (Fin 3) K)
    (Z : Matrix (Fin 3) (Fin 6) K)
    (hLx : ∀ j, L (x j) = Pi.single j 1) (hT : ∀ j, L ((A - 1) *ᵥ x j) = 0) (hLc : L c0 ≠ 0)
    (hLY : LinearMap.toMatrix' L * Y = 0) (hZY : Z * Y = 1) (hZX : Z * colMat x = 0)
    (hYZ : Y * Z + colMat x * LinearMap.toMatrix' L = 1)
    (h3 : ∃ j, (A - 1) *ᵥ x j ≠ 0) (hr : ∃ j, r0 ⬝ᵥ x j ≠ 0)
    (hS : Z * A * Y - (Z * A * colMat x) * (LinearMap.toMatrix' L * A * Y) = 1)
    (h4 : LinearMap.toMatrix' L * (A - 1) * Y ≠ 0) : ExcConcl A c0 r0 := by
  have hLm : ∀ v, LinearMap.toMatrix' L *ᵥ v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  unfold ExcConcl
  refine ⟨colMat x, LinearMap.toMatrix' L, Y, Z, ?_, ?_, hLY, hZY, hZX, hYZ, ?_, h4, ?_, ?_,
    Or.inl hS⟩
  · rw [Matrix.ext_iff_mulVec]
    intro a
    rw [← Matrix.mulVec_mulVec, hLm, L_colMat L x hLx, Matrix.one_mulVec]
  · ext i j
    rw [mul_colMat_apply, ← Matrix.mulVec_mulVec, hLm, hT j]
    simp
  · obtain ⟨j, hj⟩ := h3
    intro h
    apply hj
    funext i
    have := congrFun (congrFun h i) j
    rw [mul_colMat_apply] at this
    simpa using this
  · rw [hLm]; exact hLc
  · obtain ⟨j, hj⟩ := hr
    intro h
    apply hj
    have := congrFun h j
    simpa [Matrix.vecMul, dotProduct, colMat] using this


/-- Schur complement formula in terms of `T = A - 1`. -/
theorem exc_S_formula (A : Matrix (Fin 6) (Fin 6) K) (Xm : Matrix (Fin 6) (Fin 3) K)
    (Lm : Matrix (Fin 3) (Fin 6) K) (Y : Matrix (Fin 6) (Fin 3) K) (Z : Matrix (Fin 3) (Fin 6) K)
    (hLY : Lm * Y = 0) (hZY : Z * Y = 1) (hZX : Z * Xm = 0) :
    Z * A * Y - (Z * A * Xm) * (Lm * A * Y) =
      1 + Z * (A - 1) * Y - (Z * (A - 1) * Xm) * (Lm * (A - 1) * Y) := by
  have hA : A = (A - 1) + 1 := by abel
  have e1 : Z * A * Y = Z * (A - 1) * Y + 1 := by
    conv_lhs => rw [hA]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hZY]
  have e2 : Z * A * Xm = Z * (A - 1) * Xm := by
    conv_lhs => rw [hA]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hZX, add_zero]
  have e3 : Lm * A * Y = Lm * (A - 1) * Y := by
    conv_lhs => rw [hA]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hLY, add_zero]
  rw [e1, e2, e3]; abel

theorem mat3_aux (D c b : Matrix (Fin 3) (Fin 3) K) (hDc : D * c = c) (hbc : b * c = 1) :
    D = c * b := by
  have hcb : c * b = 1 := (Matrix.mul_eq_one_comm_of_card_eq (Fin 3) (Fin 3) K rfl).mp hbc
  calc D = D * (c * b) := by rw [hcb, Matrix.mul_one]
    _ = (D * c) * b := by rw [Matrix.mul_assoc]
    _ = c * b := by rw [hDc]

theorem exc_X1_algebra (T : Matrix (Fin 6) (Fin 6) K) (Xm : Matrix (Fin 6) (Fin 3) K)
    (Lm : Matrix (Fin 3) (Fin 6) K) (Y : Matrix (Fin 6) (Fin 3) K) (Z : Matrix (Fin 3) (Fin 6) K)
    (hT2 : T * T = T + 1) (hLX : Lm * Xm = 1) (hLTX : Lm * T * Xm = 0) (hLY : Lm * Y = 0)
    (hZY : Z * Y = 1) (hZX : Z * Xm = 0) (hYZ : Y * Z + Xm * Lm = 1) :
    Z * T * Y = (Z * T * Xm) * (Lm * T * Y) ∧ (Lm * T * Y) * (Z * T * Xm) = 1 := by
  set c := Z * T * Xm with hc
  set D := Z * T * Y with hD
  set b := Lm * T * Y with hb
  have hTX : T * Xm = Y * c := by
    calc T * Xm = (Y * Z + Xm * Lm) * (T * Xm) := by rw [hYZ, Matrix.one_mul]
      _ = Y * (Z * T * Xm) + Xm * (Lm * T * Xm) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Y * c := by rw [hLTX, Matrix.mul_zero, add_zero]
  have hTY : T * Y = Y * D + Xm * b := by
    calc T * Y = (Y * Z + Xm * Lm) * (T * Y) := by rw [hYZ, Matrix.one_mul]
      _ = Y * (Z * T * Y) + Xm * (Lm * T * Y) := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have key : Y * (D * c) + Xm * (b * c) = Y * c + Xm := by
    have h1 : T * (T * Xm) = T * Xm + Xm := by
      rw [← Matrix.mul_assoc, hT2, Matrix.add_mul, Matrix.one_mul]
    rw [hTX, ← Matrix.mul_assoc, hTY] at h1
    calc Y * (D * c) + Xm * (b * c) = (Y * D + Xm * b) * c := by
          rw [Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = Y * c + Xm := h1
  have hDc : D * c = c := by
    have := congrArg (fun M => Z * M) key
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hZY, hZX, Matrix.one_mul, Matrix.zero_mul,
      zero_add, add_zero] at this
    simpa using this
  have hbc : b * c = 1 := by
    have := congrArg (fun M => Lm * M) key
    simp only [Matrix.mul_add, ← Matrix.mul_assoc, hLY, hLX, Matrix.one_mul, Matrix.zero_mul,
      zero_add] at this
    simpa using this
  exact ⟨mat3_aux D c b hDc hbc, hbc⟩

end CFSG.LeanEval.Ore.GLCore
