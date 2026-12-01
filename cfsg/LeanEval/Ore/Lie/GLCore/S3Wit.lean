module

public import LeanEval.Ore.Lie.GLCore.S3Spec

/-!
Witness form of `SpecT` (rank `≥ 4` certified by a `4 × 4` minor) and its transport along field
isomorphisms.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem rank_ge_of_minor {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i j : Fin (m + 1))
    (h : (M.submatrix i.succAbove j.succAbove).det ≠ 0) : m ≤ M.rank := by
  set U : Matrix (Fin m) (Fin (m + 1)) K := Matrix.of fun a b => if b = i.succAbove a then 1 else 0
    with hU
  set V : Matrix (Fin (m + 1)) (Fin m) K := Matrix.of fun a b => if a = j.succAbove b then 1 else 0
    with hV
  have hUMV : U * M * V = M.submatrix i.succAbove j.succAbove := by
    ext a b
    simp [hU, hV, Matrix.mul_apply, Matrix.submatrix_apply]
  have hunit : IsUnit (U * M * V) := by
    rw [hUMV, Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.2 h
  have h1 := Matrix.rank_of_isUnit _ hunit
  simp only [Fintype.card_fin] at h1
  calc m = (U * M * V).rank := h1.symm
    _ ≤ M.rank := le_trans (Matrix.rank_mul_le_left (U * M) V) (Matrix.rank_mul_le_right U M)

/-- witness form of `SpecT` for `N = 5` -/
@[expose] def SpecTW (A : Matrix (Fin 5) (Fin 5) K) (c0 r0 : Fin 5 → K) : Prop :=
  ∃ (Xm : Matrix (Fin 5) (Fin 2) K) (Lm : Matrix (Fin 2) (Fin 5) K),
    Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) ≠ 0 ∧
    Lm *ᵥ c0 ≠ 0 ∧ r0 ᵥ* Xm ≠ 0 ∧
    (∃ i j : Fin 5, ((A - 1 + Xm * Lm).submatrix i.succAbove j.succAbove).det ≠ 0) ∧
    (∃ i j : Fin 5, ((A + 1 - Xm * Lm).submatrix i.succAbove j.succAbove).det ≠ 0)

theorem specTW_specT (A : Matrix (Fin 5) (Fin 5) K) (c0 r0 : Fin 5 → K) (h : SpecTW A c0 r0) :
    SpecT (n := 3) A c0 r0 := by
  obtain ⟨Xm, Lm, h1, h2, h3, h4, h5, h6, ⟨i, j, h7⟩, ⟨i', j', h8⟩⟩ := h
  exact ⟨Xm, Lm, h1, h2, h3, h4, h5, h6, rank_ge_of_minor _ i j h7, rank_ge_of_minor _ i' j' h8⟩

theorem specTW_map {G : Type*} [Field G] (e : K ≃+* G) (A : Matrix (Fin 5) (Fin 5) K)
    (c0 r0 : Fin 5 → K) (h : SpecTW A c0 r0) : SpecTW (A.map e) (e ∘ c0) (e ∘ r0) := by
  obtain ⟨Xm, Lm, h1, h2, h3, h4, h5, h6, ⟨i, j, h7⟩, ⟨i', j', h8⟩⟩ := h
  have hinjM : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K), M.map e = 0 → M = 0 := by
    intro a b M hM
    ext p q
    have := congrFun (congrFun hM p) q
    simp only [Matrix.map_apply, Matrix.zero_apply] at this ⊢
    exact e.injective (by rw [this, map_zero])
  have hsub : (A.map e) - 1 = (A - 1).map e := by
    ext p q; by_cases hpq : p = q <;> simp [Matrix.sub_apply, Matrix.one_apply, hpq]
  have hadd : (A.map e) + 1 = (A + 1).map e := by
    ext p q; by_cases hpq : p = q <;> simp [Matrix.add_apply, Matrix.one_apply, hpq]
  have hmv : ∀ (B : Matrix (Fin 2) (Fin 5) K) (v : Fin 5 → K),
      (B.map e) *ᵥ (e ∘ v) = e ∘ (B *ᵥ v) := by
    intro B v; ext p
    exact (RingHom.map_mulVec e.toRingHom B v p).symm
  have hvm : ∀ (B : Matrix (Fin 5) (Fin 2) K) (v : Fin 5 → K),
      (e ∘ v) ᵥ* (B.map e) = e ∘ (v ᵥ* B) := by
    intro B v; ext p
    exact (RingHom.map_vecMul e.toRingHom B v p).symm
  have hinjv : ∀ {a : ℕ} (v : Fin a → K), e ∘ v = 0 → v = 0 := by
    intro a v hv; ext p; exact e.injective (by simpa using congrFun hv p)
  have hdet : ∀ M : Matrix (Fin 4) (Fin 4) K, (M.map e).det = e M.det := fun M =>
    (RingHom.map_det e.toRingHom M).symm
  refine ⟨Xm.map e, Lm.map e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero e) (map_one e)]
  · rw [hsub, ← Matrix.map_mul, ← Matrix.map_mul, h2, Matrix.map_zero _ (map_zero e)]
  · rw [hsub, ← Matrix.map_mul]; intro h0; exact h3 (hinjM _ h0)
  · rw [hsub, ← Matrix.map_mul]; intro h0; exact h4 (hinjM _ h0)
  · rw [hmv]; intro h0; exact h5 (hinjv _ h0)
  · rw [hvm]; intro h0; exact h6 (hinjv _ h0)
  · refine ⟨i, j, ?_⟩
    have : A.map e - 1 + Xm.map e * Lm.map e = (A - 1 + Xm * Lm).map e := by
      rw [hsub, Matrix.map_add _ (map_add e), Matrix.map_mul]
    rw [this, Matrix.submatrix_map, hdet]
    intro h0; exact h7 (e.injective (by simpa using h0))
  · refine ⟨i', j', ?_⟩
    have : A.map e + 1 - Xm.map e * Lm.map e = (A + 1 - Xm * Lm).map e := by
      rw [hadd, Matrix.map_sub _ (map_sub e), Matrix.map_mul]
    rw [this, Matrix.submatrix_map, hdet]
    intro h0; exact h8 (e.injective (by simpa using h0))

end CFSG.LeanEval.Ore.GLCore
