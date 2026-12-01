module

public import LeanEval.Ore.Lie.POmegaPlus.ParityInvariant
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Replacing one column of `C` by the same column of `D` flips the parity of the rank

Pure linear algebra: for the blocks of an isometry, exactly one of `C e₀`, `D e₀` lies in the span `V`
of the other columns of `C`; hence `rank C` and the rank of `C` with column `i₀` replaced by that of `D`
differ by exactly one.
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- The span of the columns `j ≠ i₀` of `C`. -/
noncomputable def colsV (C : Matrix (Fin n) (Fin n) K) (i0 : Fin n) : Submodule K (Fin n → K) :=
  (LinearMap.ker (LinearMap.proj i0 : (Fin n → K) →ₗ[K] K)).map C.mulVecLin

theorem mem_colsV {C : Matrix (Fin n) (Fin n) K} {i0 : Fin n} {v : Fin n → K} :
    v ∈ colsV C i0 ↔ ∃ x : Fin n → K, x i0 = 0 ∧ C *ᵥ x = v := by
  simp [colsV, Submodule.mem_map]

theorem mulVec_updateCol (C : Matrix (Fin n) (Fin n) K) (i0 : Fin n) (w x : Fin n → K) :
    (C.updateCol i0 w) *ᵥ x = C *ᵥ (Function.update x i0 0) + x i0 • w := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, updateCol_apply]
  have : ∀ j, (if j = i0 then w i else C i j) * x j =
      C i j * Function.update x i0 0 j + (if j = i0 then x i0 * w i else 0) := by
    intro j; by_cases h : j = i0
    · subst h; simp [mul_comm]
    · simp [h]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
  simp [mul_comm]

theorem range_updateCol (C : Matrix (Fin n) (Fin n) K) (i0 : Fin n) (w : Fin n → K) :
    LinearMap.range (C.updateCol i0 w).mulVecLin = colsV C i0 ⊔ Submodule.span K {w} := by
  ext v
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨C *ᵥ Function.update x i0 0, mem_colsV.2 ⟨_, by simp, rfl⟩, x i0 • w,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w),
      (mulVec_updateCol C i0 w x).symm⟩
  · rintro ⟨u, hu, t, ht, rfl⟩
    obtain ⟨x, hx, rfl⟩ := mem_colsV.1 hu
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
    refine ⟨Function.update x i0 c, ?_⟩
    show (C.updateCol i0 w) *ᵥ _ = _
    have : Function.update x i0 0 = x := by rw [← hx]; exact Function.update_eq_self _ _
    rw [mulVec_updateCol]
    simp [Function.update_idem, this]

open Classical in
theorem rank_updateCol (C : Matrix (Fin n) (Fin n) K) (i0 : Fin n) (w : Fin n → K) :
    (C.updateCol i0 w).rank = finrank K (colsV C i0) + if w ∈ colsV C i0 then 0 else 1 := by
  rw [Matrix.rank, range_updateCol]
  split_ifs with h
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]; simp
  · have hw : w ≠ 0 := fun h0 => h (h0 ▸ Submodule.zero_mem _)
    have hd := (Submodule.disjoint_span_singleton' hw).2 h
    have := Submodule.finrank_sup_add_finrank_inf_eq (colsV C i0) (Submodule.span K {w})
    rw [disjoint_iff.1 hd, finrank_bot, finrank_span_singleton hw] at this
    omega

/-- Separation: `v ∉ V` gives `y ⊥ V` with `y · v ≠ 0`. -/
theorem colsV_sep {C : Matrix (Fin n) (Fin n) K} {i0 : Fin n} {v : Fin n → K}
    (h : v ∉ colsV C i0) :
    ∃ y : Fin n → K, (∀ x : Fin n → K, x i0 = 0 → y ⬝ᵥ (C *ᵥ x) = 0) ∧ y ⬝ᵥ v ≠ 0 := by
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hrep : ∀ u : Fin n → K, f u = (fun i => f (Pi.single i 1)) ⬝ᵥ u := by
    intro u
    rw [LinearMap.pi_apply_eq_sum_univ f u]
    simp only [dotProduct, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (fun j => if i = j then (1 : K) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [this, mul_comm]
  refine ⟨fun i => f (Pi.single i 1), ?_, by rw [← hrep]; exact hf⟩
  intro x hx
  rw [← hrep]
  have hmem : C *ᵥ x ∈ colsV C i0 := mem_colsV.2 ⟨x, hx, rfl⟩
  have := Submodule.mem_map_of_mem (f := f) hmem
  rw [hmap] at this
  simpa using this

theorem not_both_mem {A B C D : Matrix (Fin n) (Fin n) K} (hAC : Alt (Aᵀ * C))
    (hcross : Aᵀ * D + Cᵀ * B = 1) (i0 : Fin n)
    (h1 : (fun i => C i i0) ∈ colsV C i0) (h2 : (fun i => D i i0) ∈ colsV C i0) : False := by
  obtain ⟨l, hl, hl'⟩ := mem_colsV.1 h1
  obtain ⟨m, hm, hm'⟩ := mem_colsV.1 h2
  set e : Fin n → K := Pi.single i0 1 with he
  set x : Fin n → K := e - l with hx
  have hCe : C *ᵥ e = fun i => C i i0 := by funext i; simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hDe : D *ᵥ e = fun i => D i i0 := by funext i; simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hCx : C *ᵥ x = 0 := by rw [hx, Matrix.mulVec_sub, hCe, hl', sub_self]
  have hxi : x ⬝ᵥ e = 1 := by simp [hx, he, hl]
  have key : x ⬝ᵥ ((Aᵀ * D + Cᵀ * B) *ᵥ e) = 1 := by rw [hcross, Matrix.one_mulVec, hxi]
  rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    dot_mulVec_transpose, dot_mulVec_transpose, hCx, zero_dotProduct, add_zero, hDe, ← hm'] at key
  have := alt_polar hAC x m
  rw [hCx, dotProduct_zero] at this
  rw [this] at key
  simp at key

theorem mem_or_mem {C D : Matrix (Fin n) (Fin n) K} (hDC : Alt (D * Cᵀ)) (i0 : Fin n) :
    (fun i => C i i0) ∈ colsV C i0 ∨ (fun i => D i i0) ∈ colsV C i0 := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨y1, hy1, hy1'⟩ := colsV_sep hcon.1
  obtain ⟨y2, hy2, hy2'⟩ := colsV_sep hcon.2
  have prod : ∀ y : Fin n → K, (∀ x : Fin n → K, x i0 = 0 → y ⬝ᵥ (C *ᵥ x) = 0) →
      (y ⬝ᵥ (fun i => C i i0)) * (y ⬝ᵥ (fun i => D i i0)) = 0 := by
    intro y hy
    have hCt : Cᵀ *ᵥ y = Pi.single i0 (y ⬝ᵥ (fun i => C i i0)) := by
      funext j
      by_cases hj : j = i0
      · subst hj; simp [Matrix.mulVec, dotProduct, mul_comm]
      · have := hy (Pi.single j 1) (by simp [Pi.single_apply, Ne.symm hj])
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, hj, mul_comm] at this ⊢
        simpa [mul_comm] using this
    have h := hDC y
    rw [← Matrix.mulVec_mulVec, hCt] at h
    have hD : D *ᵥ Pi.single i0 (y ⬝ᵥ (fun i => C i i0)) =
        (y ⬝ᵥ (fun i => C i i0)) • (fun i => D i i0) := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    rw [hD, dotProduct_smul, smul_eq_mul] at h
    exact h
  have a1 : y1 ⬝ᵥ (fun i => D i i0) = 0 := by
    have := prod y1 hy1
    exact (mul_eq_zero.1 this).resolve_left hy1'
  have a2 : y2 ⬝ᵥ (fun i => C i i0) = 0 := by
    have := prod y2 hy2
    exact (mul_eq_zero.1 this).resolve_right hy2'
  have := prod (y1 + y2) (fun x hx => by rw [add_dotProduct, hy1 x hx, hy2 x hx, add_zero])
  rw [add_dotProduct, add_dotProduct, a1, a2, add_zero, zero_add] at this
  exact mul_ne_zero hy1' hy2' this

/-- The parity of the rank of `C` flips when column `i₀` is replaced by that of `D`. -/
theorem flip_rank {A B C D : Matrix (Fin n) (Fin n) K} (hAC : Alt (Aᵀ * C))
    (hcross : Aᵀ * D + Cᵀ * B = 1) (hDC : Alt (D * Cᵀ)) (i0 : Fin n) :
    ((C.updateCol i0 (fun i => D i i0)).rank : ZMod 2) = (C.rank : ZMod 2) + 1 := by
  classical
  have r1 := rank_updateCol C i0 (fun i => D i i0)
  have r2 := rank_updateCol C i0 (fun i => C i i0)
  rw [updateCol_eq_self] at r2
  rw [r1, r2]
  rcases mem_or_mem (C := C) hDC i0 with h | h
  · have h' : (fun i => D i i0) ∉ colsV C i0 := fun h' => not_both_mem hAC hcross i0 h h'
    simp [h, h']
  · have h' : (fun i => C i i0) ∉ colsV C i0 := fun h' => not_both_mem hAC hcross i0 h' h
    simp [h, h']
    ring_nf
    have : (2 : ZMod 2) = 0 := by decide
    rw [this]; ring

end CFSG.LeanEval.Ore
