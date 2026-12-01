module

public import LeanEval.Ore.Lie.GLCore.SplitGe4Aux
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# `split_ge4`, phase C: biorthogonal data from `(Lm, Xm)`
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem mat_ext_mulVec {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k] {M M' : Matrix m k K}
    (h : ∀ v, M *ᵥ v = M' *ᵥ v) : M = M' := by
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v)

/-- Complement data for `Lm Xm = 1`. -/
theorem exists_biorth (n : ℕ) (Lm : Matrix (Fin 2) (Fin (2 + n)) K)
    (Xm : Matrix (Fin (2 + n)) (Fin 2) K) (h1 : Lm * Xm = 1) :
    ∃ (Y : Matrix (Fin (2 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (2 + n)) K),
      Lm * Y = 0 ∧ Z * Y = 1 ∧ Z * Xm = 0 ∧ Y * Z + Xm * Lm = 1 := by
  classical
  set f : (Fin (2 + n) → K) →ₗ[K] (Fin 2 → K) := Matrix.toLin' Lm with hf
  have hsurj : Function.Surjective f := by
    intro w
    refine ⟨Xm *ᵥ w, ?_⟩
    simp [hf, Matrix.mulVec_mulVec, h1]
  have hdim : Module.finrank K (LinearMap.ker f) = n := by
    have := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 hsurj] at this
    simp at this
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker f) hdim
  let Y : Matrix (Fin (2 + n)) (Fin n) K := Matrix.of fun i j => (b j : Fin (2 + n) → K) i
  have hY : ∀ c, Y *ᵥ c = ((b.equivFun.symm c : LinearMap.ker f) : Fin (2 + n) → K) := by
    intro c
    ext i
    simp [Y, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, Finset.sum_apply, mul_comm]
  have e : ∀ w, Lm *ᵥ (Xm *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hker : ∀ u, u ∈ LinearMap.ker f ↔ Lm *ᵥ u = 0 := fun u => by
    rw [LinearMap.mem_ker, hf, Matrix.toLin'_apply]
  -- the projection
  let g : (Fin (2 + n) → K) →ₗ[K] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f) (LinearMap.id - Matrix.toLin' (Xm * Lm)) (by
      intro v
      rw [hker]
      simp [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, e])
  let Z : Matrix (Fin n) (Fin (2 + n)) K := LinearMap.toMatrix' (b.equivFun.toLinearMap ∘ₗ g)
  have hZ : ∀ v, Z *ᵥ v = b.equivFun (g v) := by
    intro v; simp [Z]
  have hgv : ∀ v, ((g v : LinearMap.ker f) : Fin (2 + n) → K) = v - Xm *ᵥ (Lm *ᵥ v) := by
    intro v; simp [g, Matrix.mulVec_mulVec]
  have hLY0 : ∀ c, Lm *ᵥ (Y *ᵥ c) = 0 := by
    intro c
    rw [hY, ← hker]; exact (b.equivFun.symm c).2
  have hLY : Lm * Y = 0 := by
    apply mat_ext_mulVec; intro c
    rw [← Matrix.mulVec_mulVec, hLY0]; simp
  refine ⟨Y, Z, hLY, ?_, ?_, ?_⟩
  · apply mat_ext_mulVec; intro c
    rw [← Matrix.mulVec_mulVec, hZ, Matrix.one_mulVec]
    have : g (Y *ᵥ c) = b.equivFun.symm c := by
      apply Subtype.ext
      rw [hgv, hLY0, Matrix.mulVec_zero, sub_zero, hY]
    rw [this]; exact b.equivFun.apply_symm_apply c
  · apply mat_ext_mulVec; intro c
    rw [← Matrix.mulVec_mulVec, hZ]
    have : g (Xm *ᵥ c) = 0 := by
      apply Subtype.ext
      rw [hgv, e, sub_self]; rfl
    rw [this]; simp
  · apply mat_ext_mulVec; intro v
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hZ, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, hY]
    simp [hgv]


theorem mem_span_pair_of_forall {N : ℕ} (l1 l2 m : Fin N → K)
    (h : ∀ u, l1 ⬝ᵥ u = 0 → l2 ⬝ᵥ u = 0 → m ⬝ᵥ u = 0) : m ∈ Submodule.span K {l1, l2} := by
  have key := mem_span_of_iInf_ker_le_ker (𝕜 := K) (E := Fin N → K) (ι := Fin 2)
    (L := ![dotProductEquiv K (Fin N) l1, dotProductEquiv K (Fin N) l2])
    (K := dotProductEquiv K (Fin N) m) (by
      intro u hu
      rw [Submodule.mem_iInf] at hu
      have h1 := hu 0
      have h2 := hu 1
      simp only [LinearMap.mem_ker, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
      simpa using h u (by simpa using h1) (by simpa using h2))
  have : dotProductEquiv K (Fin N) m ∈ Submodule.span K
      (Set.range (![dotProductEquiv K (Fin N) l1, dotProductEquiv K (Fin N) l2])) := key
  have hr : Set.range (![dotProductEquiv K (Fin N) l1, dotProductEquiv K (Fin N) l2]) =
      (dotProductEquiv K (Fin N)) '' {l1, l2} := by
    ext x; simp [Set.range, Fin.exists_fin_two]; aesop
  rw [hr] at this
  have h2 := Submodule.span_image (R := K) (dotProductEquiv K (Fin N)).toLinearMap (s := {l1, l2})
  simp only [LinearEquiv.coe_coe] at h2
  rw [h2] at this
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 this
  have : y = m := (dotProductEquiv K (Fin N)).injective hyx
  rwa [this] at hy


/-- The matrix with columns `x1`, `x2`. -/
@[expose] def colsMat {N : ℕ} (x1 x2 : Fin N → K) : Matrix (Fin N) (Fin 2) K :=
  Matrix.of fun i j => ![x1, x2] j i

theorem colsMat_mulVec {N : ℕ} (x1 x2 : Fin N → K) (w : Fin 2 → K) :
    colsMat x1 x2 *ᵥ w = w 0 • x1 + w 1 • x2 := by
  ext i
  simp [colsMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem two_le_rank_of_indep {m k : Type*} [Fintype m] [Fintype k] [DecidableEq k]
    (M : Matrix m k K) (v1 v2 : k → K) (h : LinearIndependent K ![M *ᵥ v1, M *ᵥ v2]) :
    2 ≤ M.rank := by
  rw [Matrix.rank]
  let q : Fin 2 → LinearMap.range M.mulVecLin := ![⟨M *ᵥ v1, v1, rfl⟩, ⟨M *ᵥ v2, v2, rfl⟩]
  have hq : LinearIndependent K q := by
    apply LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype
    convert h using 1
    ext i; fin_cases i <;> rfl
  simpa using hq.fintype_card_le_finrank

theorem rank_ge_two {n : ℕ} (Lm : Matrix (Fin 2) (Fin (2 + n)) K) (x1 x2 : Fin (2 + n) → K)
    (Y : Matrix (Fin (2 + n)) (Fin n) K) (Z : Matrix (Fin n) (Fin (2 + n)) K)
    (hZY : Z * Y = 1) (hYZ : Y * Z + colsMat x1 x2 * Lm = 1)
    (M : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (u1 u2 : Fin (2 + n) → K)
    (hu1 : Lm *ᵥ u1 = 0) (hu2 : Lm *ᵥ u2 = 0)
    (hind : ∀ a b e1 e2 : K, a • (M *ᵥ u1) + b • (M *ᵥ u2) = e1 • x1 + e2 • x2 → a = 0 ∧ b = 0) :
    2 ≤ (Z * M * Y).rank := by
  have hid : ∀ w, Y *ᵥ (Z *ᵥ w) + colsMat x1 x2 *ᵥ (Lm *ᵥ w) = w := fun w => by
    have := congrArg (fun T => T *ᵥ w) hYZ
    simpa [Matrix.add_mulVec, Matrix.mulVec_mulVec] using this
  have hYv : ∀ u, Lm *ᵥ u = 0 → Y *ᵥ (Z *ᵥ u) = u := fun u hu => by
    have := hid u; rw [hu, Matrix.mulVec_zero, add_zero] at this; exact this
  refine two_le_rank_of_indep (Z * M * Y) (Z *ᵥ u1) (Z *ᵥ u2) ?_
  have e : ∀ u, Lm *ᵥ u = 0 → (Z * M * Y) *ᵥ (Z *ᵥ u) = Z *ᵥ (M *ᵥ u) := fun u hu => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hYv u hu]
  rw [e u1 hu1, e u2 hu2, LinearIndependent.pair_iff]
  intro a b hab
  have hz : Z *ᵥ (a • (M *ᵥ u1) + b • (M *ᵥ u2)) = 0 := by
    simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using hab
  have := hid (a • (M *ᵥ u1) + b • (M *ᵥ u2))
  rw [hz, Matrix.mulVec_zero, zero_add] at this
  apply hind a b ((Lm *ᵥ (a • (M *ᵥ u1) + b • (M *ᵥ u2))) 0)
    ((Lm *ᵥ (a • (M *ᵥ u1) + b • (M *ᵥ u2))) 1)
  rw [← colsMat_mulVec] at *
  rw [colsMat_mulVec] at this ⊢
  simpa [colsMat_mulVec] using this.symm


/-- Phase C: the biorthogonal data and the goodness of the Schur complement. -/
theorem splitData_of_goodLW [Finite K] (n : ℕ) (hn : 4 ≤ n)
    (A : Matrix (Fin (2 + n)) (Fin (2 + n)) K) (hdet : A.det = 1)
    (hA : ∀ c : K, 2 ≤ (A - c • 1).rank) (h1 : A ≠ 1)
    (c0 r0 l1 l2 x1 x2 : Fin (2 + n) → K) (hL : GoodL A c0 r0 l1 l2) (hW : GoodW A r0 l1 l2 x1 x2) :
    SplitData 2 A c0 r0 GoodG := by
  classical
  obtain ⟨hli, hR1, hR2, hR3, hR4, hR5, hR6⟩ := hL
  obtain ⟨hdetW, ⟨hd11, hd21, hd12, hd22⟩, hDW, hrW, hindW⟩ := hW
  set Xm := colsMat x1 x2 with hXm
  set Lm0 : Matrix (Fin 2) (Fin (2 + n)) K := Matrix.of ![l1, l2] with hLm0
  set M0 : Matrix (Fin 2) (Fin 2) K :=
    Matrix.of ![![l1 ⬝ᵥ x1, l1 ⬝ᵥ x2], ![l2 ⬝ᵥ x1, l2 ⬝ᵥ x2]] with hM0
  have hLX : Lm0 * Xm = M0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hLm0, hXm, colsMat, hM0, Matrix.mul_apply, dotProduct]
  have hdM0 : M0.det ≠ 0 := by
    rw [hM0, Matrix.det_fin_two_of]; intro h; apply hdetW; linear_combination h
  have hM0u : IsUnit M0.det := isUnit_iff_ne_zero.2 hdM0
  have hMM : M0 * M0⁻¹ = 1 := Matrix.mul_nonsing_inv M0 hM0u
  have hMM' : M0⁻¹ * M0 = 1 := Matrix.nonsing_inv_mul M0 hM0u
  set Lm : Matrix (Fin 2) (Fin (2 + n)) K := M0⁻¹ * Lm0 with hLm
  have hLm0' : Lm0 = M0 * Lm := by rw [hLm, ← Matrix.mul_assoc, hMM, Matrix.one_mul]
  have hLX1 : Lm * Xm = 1 := by rw [hLm, Matrix.mul_assoc, hLX, hMM']
  obtain ⟨Y, Z, hLY, hZY, hZX, hYZ⟩ := exists_biorth n Lm Xm hLX1
  have hLmv : ∀ v, Lm0 *ᵥ v = ![l1 ⬝ᵥ v, l2 ⬝ᵥ v] := fun v => by
    ext i; fin_cases i <;> simp [hLm0, Matrix.mulVec, dotProduct]
  have hu : ∀ u, Lm *ᵥ u = 0 ↔ (l1 ⬝ᵥ u = 0 ∧ l2 ⬝ᵥ u = 0) := by
    intro u
    constructor
    · intro h
      have h' : Lm0 *ᵥ u = 0 := by rw [hLm0', ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
      rw [hLmv] at h'
      exact ⟨by simpa using congrFun h' 0, by simpa using congrFun h' 1⟩
    · rintro ⟨a, b⟩
      have h' : Lm0 *ᵥ u = 0 := by
        rw [hLmv]; ext i; fin_cases i <;> simp [a, b]
      rw [hLm, ← Matrix.mulVec_mulVec, h', Matrix.mulVec_zero]
  have hXmv : ∀ w, Xm *ᵥ w = w 0 • x1 + w 1 • x2 := colsMat_mulVec x1 x2
  -- h2
  have hDX : (A - 1) * Xm = 0 ∨ True := Or.inr trivial
  have hL0DX : Lm0 * (A - 1) * Xm = 0 := by
    apply mat_ext_mulVec; intro w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hXmv, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, hLmv, hLmv]
    ext i; fin_cases i <;> simp [dotProduct_add, dotProduct_smul, hd11, hd21, hd12, hd22]
  have h2 : Lm * (A - 1) * Xm = 0 := by
    have : Lm * (A - 1) * Xm = M0⁻¹ * (Lm0 * (A - 1) * Xm) := by
      rw [hLm]; simp only [Matrix.mul_assoc]
    rw [this, hL0DX, Matrix.mul_zero]
  have h3 : (A - 1) * Xm ≠ 0 := by
    intro h
    rcases hDW with hh | hh
    · apply hh
      have := congrArg (fun T => T *ᵥ (Pi.single 0 1 : Fin 2 → K)) h
      simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hXmv] at this
      simpa [Pi.single_apply, Matrix.mulVec_add, Matrix.mulVec_smul] using this
    · apply hh
      have := congrArg (fun T => T *ᵥ (Pi.single 1 1 : Fin 2 → K)) h
      simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hXmv] at this
      simpa [Pi.single_apply, Matrix.mulVec_add, Matrix.mulVec_smul] using this
  have h5 : Lm *ᵥ c0 ≠ 0 := by
    intro h
    rw [hu] at h
    rcases hR3 with h' | h'
    · exact h' h.1
    · exact h' h.2
  have h6 : r0 ᵥ* Xm ≠ 0 := by
    intro h
    rcases hrW with h' | h'
    · apply h'; simpa [hXm, colsMat, Matrix.vecMul, dotProduct, mul_comm] using congrFun h 0
    · apply h'; simpa [hXm, colsMat, Matrix.vecMul, dotProduct, mul_comm] using congrFun h 1
  -- h4
  have hYv : ∀ u, Lm *ᵥ u = 0 → Y *ᵥ (Z *ᵥ u) = u := fun u hu' => by
    have := congrArg (fun T => T *ᵥ u) hYZ
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hu', Matrix.mulVec_zero, add_zero,
      Matrix.one_mulVec] at this
    exact this
  have h4 : Lm * (A - 1) * Y ≠ 0 := by
    intro h
    have hL0 : Lm0 * (A - 1) * Y = 0 := by
      rw [hLm0']; simp only [Matrix.mul_assoc]
      have : Lm * ((A - 1) * Y) = 0 := by rw [← Matrix.mul_assoc]; exact h
      rw [this, Matrix.mul_zero]
    have hvan : ∀ u, l1 ⬝ᵥ u = 0 → l2 ⬝ᵥ u = 0 →
        l1 ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧ l2 ⬝ᵥ ((A - 1) *ᵥ u) = 0 := by
      intro u a b
      have hlu : Lm *ᵥ u = 0 := (hu u).2 ⟨a, b⟩
      have := congrArg (fun T => T *ᵥ (Z *ᵥ u)) hL0
      simp only [← Matrix.mulVec_mulVec, hYv u hlu, Matrix.zero_mulVec, hLmv] at this
      exact ⟨by simpa using congrFun this 0, by simpa using congrFun this 1⟩
    have hm1 : l1 ᵥ* (A - 1) ∈ Submodule.span K {l1, l2} :=
      mem_span_pair_of_forall l1 l2 _ (fun u a b => by
        rw [← Matrix.dotProduct_mulVec]; exact (hvan u a b).1)
    have hm2 : l2 ᵥ* (A - 1) ∈ Submodule.span K {l1, l2} :=
      mem_span_pair_of_forall l1 l2 _ (fun u a b => by
        rw [← Matrix.dotProduct_mulVec]; exact (hvan u a b).2)
    have e1 := hR1 1 0 (by simpa using hm1)
    have e2 := hR1 0 1 (by simpa using hm2)
    simp at e1 e2
    rcases hR2 with h' | h'
    · exact h' e1
    · exact h' e2
  -- Schur complement
  have hdu : IsUnit A.det := by rw [hdet]; exact isUnit_one
  have hAAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdu
  have hAiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdu
  have hG : GoodG (Z * A * Y - (Z * A * Xm) * (Lm * A * Y)) := by
    right
    intro c
    by_cases hc : c = 0
    · subst hc
      have hST := schur_inv_eq 2 n A A⁻¹ hAAi hAiA Xm Lm Y Z hLX1 h2 hLY hZY hZX hYZ
      have hTS := mul_eq_one_comm.mp hST
      have := rank_mul_left_inv (Z * A * Y - (Z * A * Xm) * (Lm * A * Y)) (Z * A⁻¹ * Y) (1 : Matrix (Fin n) (Fin n) K) hTS
      simp only [zero_smul, sub_zero, Matrix.mul_one, Matrix.rank_one, Fintype.card_fin] at this ⊢
      rw [this]; omega
    · rw [rank_schur_sub 2 n A A⁻¹ hAAi hAiA Xm Lm Y Z hLX1 h2 hLY hZY hZX hYZ c hc]
      obtain ⟨u1, u2, a1, b1, a2, b2, hind⟩ := hindW c⁻¹
      exact rank_ge_two Lm x1 x2 Y Z hZY hYZ _ u1 u2 ((hu u1).2 ⟨a1, b1⟩) ((hu u2).2 ⟨a2, b2⟩) hind
  exact splitData_of_biorth 2 n A c0 r0 GoodG Xm Lm Y Z hLX1 h2 hLY hZY hZX hYZ h3 h4 h5 h6 hG

end CFSG.LeanEval.Ore.GLCore
