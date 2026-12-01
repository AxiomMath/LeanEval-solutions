module

public import LeanEval.Ore.Lie.GLCore.Split
public import LeanEval.Ore.Lie.GLCore.SplitCommon

/-!
Biorthogonal data for `split_three` and its translation to `SplitData`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K]

/-- complete `Xm` (with `Lm Xm = 1`) to full biorthogonal data -/
theorem s3_exists_YZ (d n : ℕ) (Xm : Matrix (Fin (d + n)) (Fin d) K) (Lm : Matrix (Fin d) (Fin (d + n)) K)
    (h1 : Lm * Xm = 1) :
    ∃ (Y : Matrix (Fin (d + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (d + n)) K),
      Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧ Y * Z + Xm * Lm = 1 := by
  classical
  have hsurj : LinearMap.range Lm.mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨Xm.mulVecLin c, ?_⟩
    simp [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h1]
  have hfin : finrank K (LinearMap.ker Lm.mulVecLin) = n := by
    have := LinearMap.finrank_range_add_finrank_ker Lm.mulVecLin
    rw [hsurj, finrank_top] at this
    simp only [finrank_fin_fun] at this
    omega
  let b : Basis (Fin n) K (LinearMap.ker Lm.mulVecLin) :=
    Module.finBasisOfFinrankEq K (LinearMap.ker Lm.mulVecLin) hfin
  let incl : (Fin n → K) →ₗ[K] (Fin (d + n) → K) :=
    (LinearMap.ker Lm.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let qU : (Fin (d + n) → K) →ₗ[K] (LinearMap.ker Lm.mulVecLin) :=
    LinearMap.codRestrict (LinearMap.ker Lm.mulVecLin) ((1 - Xm * Lm).mulVecLin) (by
      intro v
      show Lm.mulVecLin _ = 0
      simp only [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1, Matrix.one_mul, sub_self])
  let proj : (Fin (d + n) → K) →ₗ[K] (Fin n → K) := b.equivFun.toLinearMap ∘ₗ qU
  have hqU : ∀ v, (qU v : Fin (d + n) → K) = v - Xm *ᵥ (Lm *ᵥ v) := by
    intro v
    show (1 - Xm * Lm).mulVecLin v = _
    simp [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.mulVec_mulVec]
  have hLi : ∀ w, Lm *ᵥ incl w = 0 := by
    intro w
    have := (b.equivFun.symm w).2
    exact this
  have hpi : ∀ w, proj (incl w) = w := by
    intro w
    have h0 : qU (incl w) = b.equivFun.symm w := by
      apply Subtype.ext
      rw [hqU, hLi, Matrix.mulVec_zero, sub_zero]
      rfl
    show b.equivFun (qU (incl w)) = w
    rw [h0]; exact b.equivFun.apply_symm_apply w
  have hpX : ∀ c, proj (Xm *ᵥ c) = 0 := by
    intro c
    have h0 : qU (Xm *ᵥ c) = 0 := by
      apply Subtype.ext
      have hh : Lm *ᵥ (Xm *ᵥ c) = c := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      rw [hqU, hh, sub_self]
      rfl
    show b.equivFun (qU (Xm *ᵥ c)) = 0
    rw [h0]; simp
  have hsum : ∀ v, incl (proj v) + Xm *ᵥ (Lm *ᵥ v) = v := by
    intro v
    have : incl (proj v) = (qU v : Fin (d + n) → K) := by
      show ((b.equivFun.symm (b.equivFun (qU v)) : LinearMap.ker Lm.mulVecLin) : Fin (d + n) → K) = _
      simp
    rw [this, hqU]; abel
  have tm_mulVecLin : ∀ {a b : ℕ} (M : Matrix (Fin a) (Fin b) K), LinearMap.toMatrix' M.mulVecLin = M := by
    intro a b M
    simpa [Matrix.toLin'_apply'] using LinearMap.toMatrix'_toLin' M
  refine ⟨LinearMap.toMatrix' incl, LinearMap.toMatrix' proj, ?_, ?_, ?_, ?_⟩
  · have : Lm.mulVecLin ∘ₗ incl = 0 := by
      exact LinearMap.ext fun w => hLi w
    have h2 := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, tm_mulVecLin, map_zero] at h2
  · have : proj ∘ₗ incl = LinearMap.id := by
      exact LinearMap.ext fun w => hpi w
    have h2 := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h2
  · have : proj ∘ₗ Xm.mulVecLin = 0 := by
      exact LinearMap.ext fun w => hpX w
    have h2 := congrArg LinearMap.toMatrix' this
    rwa [LinearMap.toMatrix'_comp, tm_mulVecLin, map_zero] at h2
  · have : incl ∘ₗ proj + Xm.mulVecLin ∘ₗ Lm.mulVecLin = LinearMap.id := by
      exact LinearMap.ext fun v => hsum v
    have h2 := congrArg LinearMap.toMatrix' this
    rwa [map_add, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp,
      tm_mulVecLin, tm_mulVecLin, LinearMap.toMatrix'_id] at h2

/-- vector-level data for `split_three` -/
@[expose] def SpecT {n : ℕ} (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (c0 r0 : Fin (2 + n) → K) : Prop :=
  ∃ (Xm : Matrix (Fin (2 + n)) (Fin 2) K) (Lm : Matrix (Fin 2) (Fin (2 + n)) K),
    Lm * Xm = 1 ∧ Lm * (A - 1) * Xm = 0 ∧ (A - 1) * Xm ≠ 0 ∧ Lm * (A - 1) ≠ 0 ∧
    Lm *ᵥ c0 ≠ 0 ∧ r0 ᵥ* Xm ≠ 0 ∧ 4 ≤ (A - 1 + Xm * Lm).rank ∧ 4 ≤ (A + 1 - Xm * Lm).rank

theorem specT_splitData {n : ℕ} (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (c0 r0 : Fin (2 + n) → K)
    (h : SpecT A c0 r0) : SplitData 2 A c0 r0 Good3 := by
  obtain ⟨Xm, Lm, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨Y, Z, hY, hZ, hZX, hYZ⟩ := s3_exists_YZ 2 n Xm Lm h1
  have h4' : Lm * (A - 1) * Y ≠ 0 := by
    intro h0
    apply h4
    calc Lm * (A - 1) = Lm * (A - 1) * (Y * Z + Xm * Lm) := by rw [hYZ, Matrix.mul_one]
      _ = (Lm * (A - 1) * Y) * Z + (Lm * (A - 1) * Xm) * Lm := by
        rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, h2]; simp
  refine splitData_of_biorth 2 n A c0 r0 Good3 Xm Lm Y Z h1 h2 hY hZ hZX hYZ h3 h4' h5 h6 ?_
  right
  have e1 := rank_schur_sub_add 2 n A Xm Lm Y Z h1 h2 hY hZ hZX hYZ 1
  have e2 := rank_schur_sub_add 2 n A Xm Lm Y Z h1 h2 hY hZ hZX hYZ (-1)
  simp only [one_smul, neg_smul, sub_neg_eq_add] at e1 e2
  have e3 : A + 1 + -(Xm * Lm) = A + 1 - Xm * Lm := by abel
  rw [e3] at e2
  constructor <;> omega

theorem specT_conj {n : ℕ} {A : Matrix (Fin (2 + n)) (Fin (2 + n)) K} {c0 r0 : Fin (2 + n) → K}
    (T Ti : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (h1 : T * Ti = 1) (h2 : Ti * T = 1)
    (h : SpecT (T * A * Ti) (T *ᵥ c0) (r0 ᵥ* Ti)) : SpecT A c0 r0 := by
  obtain ⟨Xm, Lm, e1, e2, e3, e4, e5, e6, e7, e8⟩ := h
  set M' : Matrix (Fin (2 + n)) (Fin (2 + n)) K := T * A * Ti - 1 with hM'
  have hM : M' = T * (A - 1) * Ti := by
    rw [hM', Matrix.mul_sub, Matrix.sub_mul, mul_one, h1]
  have hM2 : (A - 1) = Ti * M' * T := by
    rw [hM]
    calc A - 1 = (Ti * T) * (A - 1) * (Ti * T) := by rw [h2]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hTi0 : ∀ {m : ℕ} (X : Matrix (Fin (2 + n)) (Fin m) K), Ti * X = 0 → X = 0 := by
    intro m X hX
    calc X = (T * Ti) * X := by rw [h1, Matrix.one_mul]
      _ = T * (Ti * X) := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hX]; simp
  have hT0 : ∀ {m : ℕ} (X : Matrix (Fin m) (Fin (2 + n)) K), X * T = 0 → X = 0 := by
    intro m X hX
    calc X = X * (T * Ti) := by rw [h1, Matrix.mul_one]
      _ = (X * T) * Ti := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hX]; simp
  have hrk : ∀ (X : Matrix (Fin (2 + n)) (Fin (2 + n)) K), (Ti * X * T).rank = X.rank := by
    intro X
    exact rank_conj_eq Ti T X h2 h1
  refine ⟨Ti * Xm, Lm * T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc Lm * T * (Ti * Xm) = Lm * (T * Ti) * Xm := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one]; exact e1
  · have : Lm * T * (A - 1) * (Ti * Xm) = Lm * M' * Xm := by
      rw [hM2]
      calc Lm * T * (Ti * M' * T) * (Ti * Xm) = Lm * (T * Ti) * M' * (T * Ti) * Xm := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp
    rw [this]; exact e2
  · intro h0
    apply e3
    apply hTi0
    have : (A - 1) * (Ti * Xm) = Ti * (M' * Xm) := by
      rw [hM2]
      calc Ti * M' * T * (Ti * Xm) = Ti * M' * (T * Ti) * Xm := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [this] at h0; exact h0
  · intro h0
    apply e4
    apply hT0
    have : Lm * T * (A - 1) = (Lm * M') * T := by
      rw [hM2]
      calc Lm * T * (Ti * M' * T) = Lm * (T * Ti) * M' * T := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1]; simp
    rw [this] at h0; exact h0
  · rwa [Matrix.mulVec_mulVec] at e5
  · rwa [Matrix.vecMul_vecMul] at e6
  · have : A - 1 + Ti * Xm * (Lm * T) = Ti * (M' + Xm * Lm) * T := by
      rw [hM2]
      calc Ti * M' * T + Ti * Xm * (Lm * T) = Ti * (M' + Xm * Lm) * T := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = _ := rfl
    rw [this, hrk]
    exact e7
  · have : A + 1 - Ti * Xm * (Lm * T) = Ti * (T * A * Ti + 1 - Xm * Lm) * T := by
      calc A + 1 - Ti * Xm * (Lm * T) = (Ti * T) * A * (Ti * T) + Ti * T - Ti * Xm * (Lm * T) := by
            rw [h2]; simp
        _ = _ := by simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
              Matrix.mul_assoc, Matrix.one_mul]
    rw [this, hrk]
    exact e8

end CFSG.LeanEval.Ore.GLCore
