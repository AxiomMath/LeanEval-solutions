module

public import LeanEval.Ore.Lie.GLCore.SplitGe4B
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# `split_ge4`, phase A: linear algebra API for the choice of the functionals
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix Module

variable {K : Type*} [Field K] {N : ℕ}

/-- `m ↦ m ᵥ* M`. -/
@[expose] def vm (M : Matrix (Fin N) (Fin N) K) : (Fin N → K) →ₗ[K] (Fin N → K) :=
  Matrix.vecMulLinear M

@[simp] theorem vm_apply (M : Matrix (Fin N) (Fin N) K) (m : Fin N → K) : vm M m = m ᵥ* M := rfl

/-- the row space of `M`. -/
@[expose] def rowSp (M : Matrix (Fin N) (Fin N) K) : Submodule K (Fin N → K) :=
  Submodule.span K (Set.range M.row)

theorem range_vm (M : Matrix (Fin N) (Fin N) K) : LinearMap.range (vm M) = rowSp M := by
  ext x
  constructor
  · rintro ⟨m, rfl⟩
    have : m ᵥ* M = ∑ i, m i • M.row i := by
      ext j; simp [Matrix.vecMul, dotProduct, Matrix.row, Finset.sum_apply]
    rw [vm_apply, this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, by simp [Matrix.row]⟩
    · exact ⟨0, by simp⟩
    · rintro x y - - ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, by simp [Matrix.add_vecMul]⟩
    · rintro c x - ⟨a, rfl⟩
      exact ⟨c • a, by simp [Matrix.smul_vecMul]⟩

theorem finrank_rowSp (M : Matrix (Fin N) (Fin N) K) : finrank K ↥(rowSp M) = M.rank := by
  rw [Matrix.rank_eq_finrank_span_row]; rfl

theorem finrank_ker_vm (M : Matrix (Fin N) (Fin N) K) :
    finrank K ↥(LinearMap.ker (vm M)) + M.rank = N := by
  have h := LinearMap.finrank_range_add_finrank_ker (vm M)
  rw [range_vm, finrank_rowSp] at h
  simp at h
  omega

/-- A preimage under `vm M` has dimension at most `dim ker + dim (W ⊓ range)`. -/
theorem finrank_comap_vm_le (M : Matrix (Fin N) (Fin N) K) (W : Submodule K (Fin N → K)) :
    finrank K ↥(Submodule.comap (vm M) W) ≤
      (N - M.rank) + finrank K ↥(W ⊓ rowSp M) := by
  have h1 := finrank_ker_vm M
  let f' : ↥(Submodule.comap (vm M) W) →ₗ[K] ↥(W ⊓ rowSp M) :=
    ((vm M).restrict (p := Submodule.comap (vm M) W) (q := W ⊓ rowSp M) (by
      intro x hx
      exact ⟨hx, by rw [← range_vm]; exact ⟨x, rfl⟩⟩))
  have h2 := LinearMap.finrank_range_add_finrank_ker f'
  have h3 : finrank K ↥(LinearMap.range f') ≤ finrank K ↥(W ⊓ rowSp M) := Submodule.finrank_le _
  have h4 : finrank K ↥(LinearMap.ker f') ≤ finrank K ↥(LinearMap.ker (vm M)) := by
    have : Submodule.map (Submodule.comap (vm M) W).subtype (LinearMap.ker f') ≤ LinearMap.ker (vm M) := by
      rintro _ ⟨x, hx, rfl⟩
      have h5 : f' x = 0 := LinearMap.mem_ker.1 hx
      have h6 : ((f' x : ↥(W ⊓ rowSp M)) : Fin N → K) = vm M (x : Fin N → K) := rfl
      rw [h5] at h6
      exact h6.symm
    calc finrank K ↥(LinearMap.ker f')
        = finrank K ↥(Submodule.map (Submodule.comap (vm M) W).subtype (LinearMap.ker f')) :=
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _))
      _ ≤ _ := Submodule.finrank_mono this
  omega


theorem mem_span_of_forall_dot {ι : Type*} [Finite ι] (f : ι → Fin N → K) (ℓ : Fin N → K)
    (h : ∀ k, (∀ i, f i ⬝ᵥ k = 0) → ℓ ⬝ᵥ k = 0) : ℓ ∈ Submodule.span K (Set.range f) := by
  have key := mem_span_of_iInf_ker_le_ker (𝕜 := K) (E := Fin N → K) (ι := ι)
    (L := fun i => dotProductEquiv K (Fin N) (f i)) (K := dotProductEquiv K (Fin N) ℓ) (by
      intro u hu
      rw [Submodule.mem_iInf] at hu
      have : ∀ i, f i ⬝ᵥ u = 0 := fun i => by simpa using hu i
      simpa using h u this)
  have hr : Set.range (fun i => dotProductEquiv K (Fin N) (f i)) =
      (dotProductEquiv K (Fin N)) '' Set.range f := by
    ext x; simp [Set.range]
  rw [hr] at key
  have h2 := Submodule.span_image (R := K) (dotProductEquiv K (Fin N)).toLinearMap (s := Set.range f)
  simp only [LinearEquiv.coe_coe] at h2
  rw [h2] at key
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.1 key
  have : y = ℓ := (dotProductEquiv K (Fin N)).injective hyx
  rwa [this] at hy

theorem mem_rowSp_of_forall_ker (M : Matrix (Fin N) (Fin N) K) (ℓ : Fin N → K)
    (h : ∀ k, M *ᵥ k = 0 → ℓ ⬝ᵥ k = 0) : ℓ ∈ rowSp M := by
  apply mem_span_of_forall_dot
  intro k hk
  apply h
  ext i
  simpa [Matrix.mulVec, Matrix.row] using hk i

theorem mem_rowSp_sup_of_forall_ker (M : Matrix (Fin N) (Fin N) K) (ℓ1 ℓ2 : Fin N → K)
    (h : ∀ k, M *ᵥ k = 0 → ℓ1 ⬝ᵥ k = 0 → ℓ2 ⬝ᵥ k = 0) :
    ℓ2 ∈ rowSp M ⊔ Submodule.span K {ℓ1} := by
  have := mem_span_of_forall_dot (Sum.elim M.row (fun _ : Unit => ℓ1)) ℓ2 (by
    intro k hk
    apply h
    · ext i
      have := hk (Sum.inl i)
      simp only [Sum.elim_inl] at this
      exact this
    · simpa using hk (Sum.inr ()))
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨i | i, rfl⟩
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  · exact Submodule.mem_sup_right (Submodule.subset_span rfl)


theorem exists_li_pair {V' : Type*} [AddCommGroup V'] [Module K V'] (R : Submodule K V')
    [Module.Finite K R] (h : 2 ≤ finrank K R) :
    ∃ v ∈ R, ∃ w ∈ R, LinearIndependent K ![v, w] := by
  have hne : R ≠ ⊥ := by
    intro hb; rw [hb] at h; simp at h
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnle : ¬ R ≤ Submodule.span K {v} := by
    intro hle
    have := Submodule.finrank_mono hle
    have h1 : finrank K ↥(Submodule.span K {v}) ≤ 1 := by
      have := finrank_range_le_card (R := K) (fun _ : Fin 1 => v)
      simp only [Set.range_const, Fintype.card_fin] at this
      exact this
    omega
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ R, w ∉ Submodule.span K {v} := by
    by_contra hcon; push Not at hcon; exact hnle hcon
  refine ⟨v, hv, w, hw, ?_⟩
  rw [LinearIndependent.pair_iff]
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hv0, rfl⟩
  · exfalso
    apply hwv
    have : w = (-(b⁻¹ * a)) • v := by
      have h2 : b • w = -(a • v) := eq_neg_of_add_eq_zero_right hab
      calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = _ := by rw [h2]; module
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)


theorem finrank_ker_mulVecLin (M : Matrix (Fin N) (Fin N) K) :
    finrank K ↥(LinearMap.ker M.mulVecLin) + M.rank = N := by
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Matrix.rank]
  simp at h
  omega

theorem finrank_hyp_lt {m : Fin N → K} (S : Submodule K (Fin N → K)) (k : Fin N → K) (hk : k ∈ S)
    (hm : m ⬝ᵥ k ≠ 0) : finrank K ↥(S ⊓ hyp m) < finrank K ↥S := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left ?_
  intro heq
  have : k ∈ S ⊓ hyp m := by rw [heq]; exact hk
  exact hm ((mem_hyp _ _).1 (Submodule.mem_inf.1 this).2)

/-- rank `≥ 2` of `M` on `U = ker l1 ∩ ker l2`. -/
theorem exists_indep_on_U (hN : 4 ≤ N) (M : Matrix (Fin N) (Fin N) K) (l1 l2 : Fin N → K)
    (hrk : 2 ≤ M.rank)
    (h6a : M.rank ≤ 3 → ∃ k, M *ᵥ k = 0 ∧ l1 ⬝ᵥ k ≠ 0)
    (h6b : M.rank ≤ 2 → ∃ k, M *ᵥ k = 0 ∧ l1 ⬝ᵥ k = 0 ∧ l2 ⬝ᵥ k ≠ 0) :
    ∃ u1 u2 : Fin N → K, l1 ⬝ᵥ u1 = 0 ∧ l2 ⬝ᵥ u1 = 0 ∧ l1 ⬝ᵥ u2 = 0 ∧ l2 ⬝ᵥ u2 = 0 ∧
      LinearIndependent K ![M *ᵥ u1, M *ᵥ u2] := by
  set Kr := LinearMap.ker M.mulVecLin with hKr
  have hKrd : finrank K ↥Kr + M.rank = N := finrank_ker_mulVecLin M
  set U : Submodule K (Fin N → K) := hyp l1 ⊓ hyp l2 with hUdef
  have hU : N ≤ finrank K ↥U + 2 := N_le_finrank_inf_hyp l1 l2
  have hKU : finrank K ↥(Kr ⊓ U) + 4 ≤ N := by
    by_cases h4 : 4 ≤ M.rank
    · have : finrank K ↥(Kr ⊓ U) ≤ finrank K ↥Kr := Submodule.finrank_mono inf_le_left
      omega
    · by_cases h3 : M.rank = 3
      · obtain ⟨k, hk, hk1⟩ := h6a (by omega)
        have hkK : k ∈ Kr := by simpa [hKr] using hk
        have h1 := finrank_hyp_lt Kr k hkK hk1
        have h2 : finrank K ↥(Kr ⊓ U) ≤ finrank K ↥(Kr ⊓ hyp l1) := by
          apply Submodule.finrank_mono
          intro x hx
          exact ⟨hx.1, (Submodule.mem_inf.1 hx.2).1⟩
        omega
      · have h2r : M.rank = 2 := by omega
        obtain ⟨k, hk, hk1⟩ := h6a (by omega)
        have hkK : k ∈ Kr := by simpa [hKr] using hk
        have h1 := finrank_hyp_lt Kr k hkK hk1
        obtain ⟨k', hk', hk'1, hk'2⟩ := h6b (by omega)
        have hk'K : k' ∈ Kr ⊓ hyp l1 :=
          ⟨by simpa [hKr] using hk', (mem_hyp _ _).2 hk'1⟩
        have h3 := finrank_hyp_lt (Kr ⊓ hyp l1) k' hk'K hk'2
        have h4' : finrank K ↥(Kr ⊓ U) ≤ finrank K ↥(Kr ⊓ hyp l1 ⊓ hyp l2) := by
          apply Submodule.finrank_mono
          intro x hx
          exact ⟨⟨hx.1, (Submodule.mem_inf.1 hx.2).1⟩, (Submodule.mem_inf.1 hx.2).2⟩
        omega
  let f : ↥U →ₗ[K] (Fin N → K) := M.mulVecLin.domRestrict U
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hker : finrank K ↥(LinearMap.ker f) ≤ finrank K ↥(Kr ⊓ U) := by
    have : Submodule.map U.subtype (LinearMap.ker f) ≤ Kr ⊓ U := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨?_, x.2⟩
      have := LinearMap.mem_ker.1 hx
      simpa [f, hKr] using this
    calc finrank K ↥(LinearMap.ker f)
        = finrank K ↥(Submodule.map U.subtype (LinearMap.ker f)) :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (Submodule.injective_subtype _) _)
      _ ≤ _ := Submodule.finrank_mono this
  have hR : 2 ≤ finrank K ↥(LinearMap.range f) := by omega
  obtain ⟨v, ⟨x, rfl⟩, w, ⟨y, rfl⟩, hli⟩ := exists_li_pair (LinearMap.range f) hR
  refine ⟨x.1, y.1, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 x.2).1
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 x.2).2
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 y.2).1
  · exact (mem_hyp _ _).1 (Submodule.mem_inf.1 y.2).2
  · simpa [f] using hli

end CFSG.LeanEval.Ore.GLCore
