module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiS2
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type*} [Field K]

theorem pair_li_of_not_eigen {V : Type*} [AddCommGroup V] [Module K V] {w u : V} (hw : w ≠ 0)
    (h : ∀ a : K, u ≠ a • w) : LinearIndependent K ![w, u] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  by_cases ht : t = 0
  · rw [ht, zero_smul, add_zero] at hst
    exact ⟨(smul_eq_zero.1 hst).resolve_right hw, ht⟩
  · exfalso
    apply h (-(t⁻¹ * s))
    have : u = t⁻¹ • (t • u) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    rw [this]
    have h2 : t • u = -(s • w) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
    rw [h2]; module

theorem quad_rel {N : ℕ} (T : Matrix (Fin N) (Fin N) K)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, T *ᵥ x, T *ᵥ (T *ᵥ x)])
    (w : Fin N → K) (hw : LinearIndependent K ![w, T *ᵥ w]) :
    T *ᵥ (T *ᵥ w) ∈ Submodule.span K {w, T *ᵥ w} := by
  by_contra hcon
  apply hnc w
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hg' : g 0 • w + g 1 • (T *ᵥ w) + g 2 • (T *ᵥ (T *ᵥ w)) = 0 := by
    simpa [Fin.sum_univ_three] using hg
  have h2 : g 2 = 0 := by
    by_contra hne
    apply hcon
    refine Submodule.mem_span_pair.2 ⟨-(g 2)⁻¹ * g 0, -(g 2)⁻¹ * g 1, ?_⟩
    have : g 2 • (T *ᵥ (T *ᵥ w)) = -(g 0 • w + g 1 • (T *ᵥ w)) := by
      rw [eq_neg_iff_add_eq_zero, ← hg']; abel
    calc (-(g 2)⁻¹ * g 0) • w + (-(g 2)⁻¹ * g 1) • (T *ᵥ w)
        = (g 2)⁻¹ • (-(g 0 • w + g 1 • (T *ᵥ w))) := by module
      _ = (g 2)⁻¹ • (g 2 • (T *ᵥ (T *ᵥ w))) := by rw [this]
      _ = _ := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [h2, zero_smul, add_zero] at hg'
  have := LinearIndependent.pair_iff.1 hw (g 0) (g 1) hg'
  intro i; fin_cases i
  · exact this.1
  · exact this.2
  · exact h2

theorem pair_finrank {V : Type*} [AddCommGroup V] [Module K V] {a b : V}
    (h : LinearIndependent K ![a, b]) : Module.finrank K (Submodule.span K {a, b}) = 2 := by
  have := finrank_span_eq_card h
  have hr : Set.range ![a, b] = {a, b} := by
    ext v
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact or_congr eq_comm eq_comm
  rw [hr, Fintype.card_fin] at this
  exact this

theorem finrank_pair_le {V : Type*} [AddCommGroup V] [Module K V] (a b : V) :
    Module.finrank K (Submodule.span K {a, b}) ≤ 2 := by
  classical
  have := finrank_span_finset_le_card (R := K) ({a, b} : Finset V)
  rw [Finset.coe_insert, Finset.coe_singleton] at this
  exact this.trans Finset.card_le_two

theorem mem_of_apply_mem {N : ℕ} (A T : Matrix (Fin N) (Fin N) K) (hAT : ∀ v, A *ᵥ v = v + T *ᵥ v)
    (hinj : Function.Injective A.mulVec) (Z : Submodule K (Fin N → K))
    (hZ : ∀ v ∈ Z, T *ᵥ v ∈ Z) (v : Fin N → K) (hv : A *ᵥ v ∈ Z) : v ∈ Z := by
  have hmap : ∀ u ∈ Z, A *ᵥ u ∈ Z := by
    intro u hu; rw [hAT]; exact Z.add_mem hu (hZ u hu)
  let f : Z →ₗ[K] Z := (A.mulVecLin).restrict hmap
  have hfi : Function.Injective f := by
    intro u u' h
    apply Subtype.ext
    apply hinj
    have := congrArg Subtype.val h
    exact this
  have hfs : Function.Surjective f := LinearMap.injective_iff_surjective.1 hfi
  obtain ⟨z, hz⟩ := hfs ⟨A *ᵥ v, hv⟩
  have : A *ᵥ (z : Fin N → K) = A *ᵥ v := by
    have := congrArg Subtype.val hz
    exact this
  have hzv : (z : Fin N → K) = v := hinj this
  rw [← hzv]; exact z.2

theorem quad_w1_ok {N : ℕ} (A T : Matrix (Fin N) (Fin N) K) (hAT : ∀ v, A *ᵥ v = v + T *ᵥ v)
    (hinj : Function.Injective A.mulVec)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, T *ᵥ x, T *ᵥ (T *ᵥ x)])
    (x w1 : Fin N → K) (hx : LinearIndependent K ![x, T *ᵥ x])
    (hw1 : LinearIndependent K ![w1, T *ᵥ w1])
    (hw1x : w1 ∉ Submodule.span K {x, T *ᵥ x}) :
    ∀ a b : K, T *ᵥ w1 ≠ a • w1 + b • (A *ᵥ x) := by
  intro a b hab
  set Zw : Submodule K (Fin N → K) := Submodule.span K {w1, T *ᵥ w1} with hZw
  have hinv : ∀ v ∈ Zw, T *ᵥ v ∈ Zw := by
    intro v hv
    obtain ⟨p, q, rfl⟩ := Submodule.mem_span_pair.1 hv
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact Zw.add_mem (Zw.smul_mem _ (Submodule.subset_span (by simp)))
      (Zw.smul_mem _ (quad_rel T hnc w1 hw1))
  by_cases hb : b = 0
  · rw [hb, zero_smul, add_zero] at hab
    have := LinearIndependent.pair_iff.1 hw1 (-a) 1 (by rw [hab]; module)
    exact one_ne_zero this.2
  · have hν : A *ᵥ x ∈ Zw := by
      have h1 : b • (A *ᵥ x) = T *ᵥ w1 - a • w1 := by rw [hab]; abel
      have h2 : A *ᵥ x = b⁻¹ • (T *ᵥ w1 - a • w1) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
      rw [h2]
      exact Zw.smul_mem _ (Zw.sub_mem (Submodule.subset_span (by simp))
        (Zw.smul_mem _ (Submodule.subset_span (by simp))))
    have hxZ : x ∈ Zw := mem_of_apply_mem A T hAT hinj Zw hinv x hν
    have hTx : T *ᵥ x ∈ Zw := hinv x hxZ
    have hle : Submodule.span K {x, T *ᵥ x} ≤ Zw := by
      rw [Submodule.span_le]
      intro v hv
      rcases hv with rfl | hv
      · exact hxZ
      · rw [Set.mem_singleton_iff.1 hv]; exact hTx
    have heq : Submodule.span K {x, T *ᵥ x} = Zw :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [pair_finrank hx]; exact finrank_pair_le _ _)
    apply hw1x
    rw [heq]
    exact Submodule.subset_span (by simp)

theorem three_eigen_false {N : ℕ} (T : Matrix (Fin N) (Fin N) K)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, T *ᵥ x, T *ᵥ (T *ᵥ x)])
    (l : Fin 3 → K) (hl : Function.Injective l) (u : Fin 3 → (Fin N → K))
    (hu : ∀ i, u i ≠ 0 ∧ T *ᵥ u i = l i • u i) : False := by
  have hLI : LinearIndependent K u := by
    refine Module.End.eigenvectors_linearIndependent' (T.mulVecLin) l hl u (fun i => ?_)
    refine ⟨?_, (hu i).1⟩
    rw [Module.End.mem_eigenspace_iff]
    simpa using (hu i).2
  apply hnc (u 0 + u 1 + u 2)
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have e1 : T *ᵥ (u 0 + u 1 + u 2) = l 0 • u 0 + l 1 • u 1 + l 2 • u 2 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_add, (hu 0).2, (hu 1).2, (hu 2).2]
  have e2 : T *ᵥ (T *ᵥ (u 0 + u 1 + u 2)) = (l 0 * l 0) • u 0 + (l 1 * l 1) • u 1 + (l 2 * l 2) • u 2 := by
    rw [e1, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, (hu 0).2, (hu 1).2, (hu 2).2]
    simp only [smul_smul]
  have hsum : ∀ i : Fin 3, g 0 + g 1 * l i + g 2 * (l i * l i) = 0 := by
    have h0 : (g 0 + g 1 * l 0 + g 2 * (l 0 * l 0)) • u 0 + (g 0 + g 1 * l 1 + g 2 * (l 1 * l 1)) • u 1
        + (g 0 + g 1 * l 2 + g 2 * (l 2 * l 2)) • u 2 = 0 := by
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] at hg
      rw [e2, e1] at hg
      rw [← hg]; module
    have := Fintype.linearIndependent_iff.1 hLI ![g 0 + g 1 * l 0 + g 2 * (l 0 * l 0),
      g 0 + g 1 * l 1 + g 2 * (l 1 * l 1), g 0 + g 1 * l 2 + g 2 * (l 2 * l 2)]
      (by simpa [Fin.sum_univ_three] using h0)
    intro i; fin_cases i
    · exact this 0
    · exact this 1
    · exact this 2
  have d01 : l 0 - l 1 ≠ 0 := sub_ne_zero.2 fun h => by have := hl h; simp at this
  have d02 : l 0 - l 2 ≠ 0 := sub_ne_zero.2 fun h => by have := hl h; simp at this
  have d12 : l 1 - l 2 ≠ 0 := sub_ne_zero.2 fun h => by have := hl h; simp at this
  have a1 : g 1 + g 2 * (l 0 + l 1) = 0 := by
    have : (l 0 - l 1) * (g 1 + g 2 * (l 0 + l 1)) = 0 := by
      linear_combination hsum 0 - hsum 1
    exact (mul_eq_zero.1 this).resolve_left d01
  have a2 : g 1 + g 2 * (l 0 + l 2) = 0 := by
    have : (l 0 - l 2) * (g 1 + g 2 * (l 0 + l 2)) = 0 := by
      linear_combination hsum 0 - hsum 2
    exact (mul_eq_zero.1 this).resolve_left d02
  have b2 : g 2 = 0 := by
    have : (l 1 - l 2) * g 2 = 0 := by linear_combination a1 - a2
    exact (mul_eq_zero.1 this).resolve_left d12
  have b1 : g 1 = 0 := by rw [b2] at a1; simpa using a1
  have b0 : g 0 = 0 := by have := hsum 0; rw [b1, b2] at this; simpa using this
  intro i; fin_cases i
  · exact b0
  · exact b1
  · exact b2

theorem quad_finish (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 4 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (hinj : Function.Injective A.mulVec)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (ρ κ x w1 : Fin N → K)
    (hx : LinearIndependent K ![x, (A - 1) *ᵥ x]) (hρ : ρ ⬝ᵥ x ≠ 0)
    (hκ : ∀ a : K, κ ≠ a • ((A - 1) *ᵥ x))
    (hw : LinearIndependent K ![w1, (A - 1) *ᵥ w1])
    (hw1x : w1 ∉ Submodule.span K {x, (A - 1) *ᵥ x})
    (hw1κ : w1 ∉ Submodule.span K {κ, (A - 1) *ᵥ x})
    (h3 : ¬ LinearMap.range ((A - 1).mulVecLin) ≤ Submodule.span K {(A - 1) *ᵥ w1, A *ᵥ x})
    (h5 : ¬ LinearMap.range ((A - 1).mulVecLin) ≤ Submodule.span K {(A - 1) *ᵥ x, w1}) :
    XPhiData A ρ κ := by
  have hAT : ∀ v, A *ᵥ v = v + (A - 1) *ᵥ v := by
    intro v; rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have key := quad_w1_ok A (A - 1) hAT hinj hnc x w1 hx hw hw1x
  set c : Fin N → K := (A - 1) *ᵥ x with hcdef
  refine xphi_of_xw K h4 hN A hA ρ κ x w1 hx hρ hκ key ?_ ?_ h3 h5
  · intro h
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 h
    by_cases hq : q = 0
    · rw [hq, zero_smul, add_zero] at hpq
      have := LinearIndependent.pair_iff.1 hx 1 (-p) (by rw [← hpq]; module)
      exact one_ne_zero this.1
    · apply hw1x
      refine Submodule.mem_span_pair.2 ⟨q⁻¹, -(q⁻¹ * p), ?_⟩
      have h1 : q • w1 = x - p • c := by rw [← hpq]; abel
      calc q⁻¹ • x + (-(q⁻¹ * p)) • c = q⁻¹ • (x - p • c) := by module
        _ = w1 := by rw [← h1, smul_smul, inv_mul_cancel₀ hq, one_smul]
  · intro h
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 h
    by_cases hq : q = 0
    · rw [hq, zero_smul, add_zero] at hpq
      exact hκ p hpq.symm
    · apply hw1κ
      refine Submodule.mem_span_pair.2 ⟨q⁻¹, -(q⁻¹ * p), ?_⟩
      have h1 : q • w1 = κ - p • c := by rw [← hpq]; abel
      calc q⁻¹ • κ + (-(q⁻¹ * p)) • c = q⁻¹ • (κ - p • c) := by module
        _ = w1 := by rw [← h1, smul_smul, inv_mul_cancel₀ hq, one_smul]

/-- the functional `v ↦ ρ ⬝ᵥ v` -/
@[expose] def rhoLin {N : ℕ} (ρ : Fin N → K) : (Fin N → K) →ₗ[K] K where
  toFun v := ρ ⬝ᵥ v
  map_add' := by intro a b; simp [dotProduct_add]
  map_smul' := by intro a b; simp [dotProduct_smul]

theorem rhoLin_apply {N : ℕ} (ρ v : Fin N → K) : rhoLin ρ v = ρ ⬝ᵥ v := rfl

theorem rhoKer_ne_top {N : ℕ} (ρ : Fin N → K) (hρ : ρ ≠ 0) : LinearMap.ker (rhoLin ρ) ≠ ⊤ := by
  intro h
  apply hρ
  funext i
  have : (Pi.single i (1 : K) : Fin N → K) ∈ LinearMap.ker (rhoLin ρ) := by rw [h]; trivial
  rw [LinearMap.mem_ker, rhoLin_apply] at this
  simpa using this

theorem not_le_span_single {N : ℕ} (T : Matrix (Fin N) (Fin N) K)
    (h2 : 2 ≤ Module.finrank K (LinearMap.range T.mulVecLin)) (v : Fin N → K) :
    ¬ LinearMap.range T.mulVecLin ≤ Submodule.span K {v} := by
  classical
  intro h
  have := Submodule.finrank_mono h
  have h1 : Module.finrank K (Submodule.span K {v}) ≤ 1 := by
    have := finrank_span_finset_le_card (R := K) ({v} : Finset (Fin N → K))
    rw [Set.finrank, Finset.coe_singleton, Finset.card_singleton] at this
    exact this
  omega

theorem quad_singular (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 4 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (hinj : Function.Injective A.mulVec)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (hR : LinearMap.range ((A - 1).mulVecLin) ≠ ⊤)
    (ρ κ : Fin N → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  classical
  set T : Matrix (Fin N) (Fin N) K := A - 1 with hT
  have hrk : 2 ≤ Module.finrank K (LinearMap.range T.mulVecLin) := hA.2
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  set R : Submodule K (Fin N → K) := LinearMap.range T.mulVecLin with hRdef
  have hmemR : ∀ v, T *ᵥ v ∈ R := fun v => ⟨v, rfl⟩
  have hTne : T.mulVecLin ≠ 0 ∨ True := Or.inr trivial
  -- x
  let H2 : Submodule K (Fin N → K) := (Submodule.span K {κ}).comap T.mulVecLin
  have hH2 : H2 ≠ ⊤ := by
    intro h
    apply not_le_span_single T hrk κ
    intro v hv
    obtain ⟨u, rfl⟩ := hv
    have : u ∈ H2 := by rw [h]; trivial
    exact this
  obtain ⟨x, hx⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 3)
    (by simp; omega) ![LinearMap.ker (rhoLin ρ), H2, R] (by
      intro i; fin_cases i
      · exact rhoKer_ne_top ρ hρ
      · exact hH2
      · exact hR)
  have hx0 : x ∉ LinearMap.ker (rhoLin ρ) := hx 0
  have hx1 : x ∉ H2 := hx 1
  have hx2 : x ∉ R := hx 2
  have hρx : ρ ⬝ᵥ x ≠ 0 := by
    intro h; apply hx0; rw [LinearMap.mem_ker, rhoLin_apply]; exact h
  have hTxκ : T *ᵥ x ∉ Submodule.span K {κ} := hx1
  have hxne : x ≠ 0 := fun h => hx2 (h ▸ Submodule.zero_mem _)
  have hxli : LinearIndependent K ![x, T *ᵥ x] := by
    refine pair_li_of_not_eigen hxne fun a ha => ?_
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      apply hTxκ; rw [ha]; exact Submodule.zero_mem _
    · apply hx2
      have : x = a⁻¹ • (T *ᵥ x) := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]; exact R.smul_mem _ (hmemR x)
  have hκx : ∀ a : K, κ ≠ a • (T *ᵥ x) := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hκ; rw [ha, zero_smul]
    apply hTxκ
    have : T *ᵥ x = a⁻¹ • κ := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  -- w1
  set c : Fin N → K := T *ᵥ x with hc
  obtain ⟨w1, hw1⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 4)
    (by simpa using h4) ![Submodule.span K {x, c}, Submodule.span K {κ, c}, LinearMap.ker T.mulVecLin, R] (by
      intro i; fin_cases i
      · exact finrank_span_pair_lt (by omega) x c
      · exact finrank_span_pair_lt (by omega) κ c
      · intro h
        have hrk0 : Module.finrank K R ≤ 0 := by
          have h2 : Module.finrank K R + Module.finrank K (LinearMap.ker T.mulVecLin) =
              Module.finrank K (Fin N → K) := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
          have h' : Module.finrank K (LinearMap.ker T.mulVecLin) = N := by
            have : LinearMap.ker T.mulVecLin = ⊤ := h
            rw [this, finrank_top]; simp
          rw [Module.finrank_fin_fun, h'] at h2
          omega
        omega
      · exact hR)
  have hw1a : w1 ∉ Submodule.span K {x, c} := hw1 0
  have hw1b : w1 ∉ Submodule.span K {κ, c} := hw1 1
  have hw1c : w1 ∉ LinearMap.ker T.mulVecLin := hw1 2
  have hw1d : w1 ∉ R := hw1 3
  have hw1ne : w1 ≠ 0 := fun h => hw1d (h ▸ Submodule.zero_mem _)
  have hw1li : LinearIndependent K ![w1, T *ᵥ w1] := by
    refine pair_li_of_not_eigen hw1ne fun a ha => ?_
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      exact hw1c ha
    · apply hw1d
      have : w1 = a⁻¹ • (T *ᵥ w1) := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
      rw [this]; exact R.smul_mem _ (hmemR w1)
  refine quad_finish K h4 hN A hA hinj hnc ρ κ x w1 hxli hρx hκx hw1li hw1a hw1b ?_ ?_
  · intro h
    apply not_le_span_single T hrk (T *ᵥ w1)
    intro r hr
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 (h hr)
    by_cases hq : q = 0
    · rw [hq, zero_smul, add_zero] at hpq
      rw [← hpq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exfalso
      apply hx2
      have hν : A *ᵥ x = x + c := by rw [hc, hT, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
      have h1 : q • (A *ᵥ x) ∈ R := by
        have : q • (A *ᵥ x) = r - p • (T *ᵥ w1) := by rw [← hpq]; abel
        rw [this]; exact R.sub_mem hr (R.smul_mem _ (hmemR w1))
      have h2 : A *ᵥ x ∈ R := by
        have := R.smul_mem q⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this
      have : x = A *ᵥ x - c := by rw [hν]; abel
      rw [this]; exact R.sub_mem h2 (hmemR x)
  · intro h
    apply not_le_span_single T hrk c
    intro r hr
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.1 (h hr)
    by_cases hq : q = 0
    · rw [hq, zero_smul, add_zero] at hpq
      rw [← hpq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · exfalso
      apply hw1d
      have h1 : q • w1 ∈ R := by
        have : q • w1 = r - p • c := by rw [← hpq]; abel
        rw [this]; exact R.sub_mem hr (R.smul_mem _ (hmemR x))
      have := R.smul_mem q⁻¹ h1
      rwa [smul_smul, inv_mul_cancel₀ hq, one_smul] at this

/-- eigenspace of `T` -/
@[expose] def eigSp {N : ℕ} (T : Matrix (Fin N) (Fin N) K) (l : K) : Submodule K (Fin N → K) :=
  LinearMap.ker (T.mulVecLin - l • LinearMap.id)

theorem mem_eigSp {N : ℕ} (T : Matrix (Fin N) (Fin N) K) (l : K) (v : Fin N → K) :
    v ∈ eigSp T l ↔ T *ᵥ v = l • v := by
  simp [eigSp, LinearMap.mem_ker, sub_eq_zero]

theorem eigSp_ne_top {N : ℕ} (T : Matrix (Fin N) (Fin N) K) (hT : ∀ c : K, T ≠ c • 1) (l : K) :
    eigSp T l ≠ ⊤ := by
  intro h
  apply hT l
  ext i j
  have : (Pi.single j (1 : K) : Fin N → K) ∈ eigSp T l := by rw [h]; trivial
  rw [mem_eigSp] at this
  have := congrFun this i
  simpa [Matrix.mulVec_single_one, Pi.single_apply, Matrix.one_apply, eq_comm] using this

theorem eigen_card_le_two {N : ℕ} [Finite K] (T : Matrix (Fin N) (Fin N) K)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, T *ᵥ x, T *ᵥ (T *ᵥ x)]) :
    Nat.card {l : K // ∃ u : Fin N → K, u ≠ 0 ∧ T *ᵥ u = l • u} ≤ 2 := by
  classical
  by_contra hcon
  push Not at hcon
  haveI : Finite {l : K // ∃ u : Fin N → K, u ≠ 0 ∧ T *ᵥ u = l • u} := inferInstance
  haveI := Fintype.ofFinite {l : K // ∃ u : Fin N → K, u ≠ 0 ∧ T *ᵥ u = l • u}
  rw [Nat.card_eq_fintype_card, Fintype.two_lt_card_iff] at hcon
  obtain ⟨a, b, c, hab, hac, hbc⟩ := hcon
  obtain ⟨ua, hua0, hua⟩ := a.2
  obtain ⟨ub, hub0, hub⟩ := b.2
  obtain ⟨uc, huc0, huc⟩ := c.2
  refine three_eigen_false T hnc ![a.1, b.1, c.1] ?_ ![ua, ub, uc] ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
      first
      | rfl
      | exact absurd (Subtype.ext hij) ‹_›
      | exact absurd (Subtype.ext hij.symm) ‹_›
  · intro i; fin_cases i
    · exact ⟨hua0, hua⟩
    · exact ⟨hub0, hub⟩
    · exact ⟨huc0, huc⟩

theorem quad_invertible (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 4 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (hinj : Function.Injective A.mulVec)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (hR : LinearMap.range ((A - 1).mulVecLin) = ⊤)
    (ρ κ : Fin N → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  classical
  set T : Matrix (Fin N) (Fin N) K := A - 1 with hT
  have hrk : 2 ≤ Module.finrank K (LinearMap.range T.mulVecLin) := hA.2
  have hTns : ∀ c : K, T ≠ c • 1 := by
    intro c hc
    apply hA.1 (1 + c)
    have : A = T + 1 := by rw [hT]; abel
    rw [this, hc, add_smul, one_smul, add_comm]
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let Λ := {l : K // ∃ u : Fin N → K, u ≠ 0 ∧ T *ᵥ u = l • u}
  haveI : Finite Λ := inferInstance
  haveI := Fintype.ofFinite Λ
  have hΛ : Fintype.card Λ ≤ 2 := by
    rw [← Nat.card_eq_fintype_card]; exact eigen_card_le_two T hnc
  have hcard : Fintype.card (Fin 2 ⊕ Λ) ≤ Nat.card K := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  let H2 : Submodule K (Fin N → K) := (Submodule.span K {κ}).comap T.mulVecLin
  have hH2 : H2 ≠ ⊤ := by
    intro h
    apply not_le_span_single T hrk κ
    intro v hv
    obtain ⟨u, rfl⟩ := hv
    have : u ∈ H2 := by rw [h]; trivial
    exact this
  obtain ⟨x, hx⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 2 ⊕ Λ) hcard
    (Sum.elim ![LinearMap.ker (rhoLin ρ), H2] (fun l => eigSp T l.1)) (by
      rintro (i | l)
      · fin_cases i
        · exact rhoKer_ne_top ρ hρ
        · exact hH2
      · exact eigSp_ne_top T hTns l.1)
  have hx0 : x ∉ LinearMap.ker (rhoLin ρ) := hx (Sum.inl 0)
  have hx1 : x ∉ H2 := hx (Sum.inl 1)
  have hxE : ∀ l : Λ, x ∉ eigSp T l.1 := fun l => hx (Sum.inr l)
  have hρx : ρ ⬝ᵥ x ≠ 0 := by
    intro h; apply hx0; rw [LinearMap.mem_ker, rhoLin_apply]; exact h
  have hTxκ : T *ᵥ x ∉ Submodule.span K {κ} := hx1
  have hxne : x ≠ 0 := by
    intro h; apply hρx; rw [h]; simp
  have hxli : LinearIndependent K ![x, T *ᵥ x] := by
    refine pair_li_of_not_eigen hxne fun a ha => ?_
    exact hxE ⟨a, x, hxne, ha⟩ ((mem_eigSp T a x).2 ha)
  have hκx : ∀ a : K, κ ≠ a • (T *ᵥ x) := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl; apply hκ; rw [ha, zero_smul]
    apply hTxκ
    have : T *ᵥ x = a⁻¹ • κ := by rw [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  set c : Fin N → K := T *ᵥ x with hc
  obtain ⟨w1, hw1⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 2 ⊕ Λ) hcard
    (Sum.elim ![Submodule.span K {x, c}, Submodule.span K {κ, c}] (fun l => eigSp T l.1)) (by
      rintro (i | l)
      · fin_cases i
        · exact finrank_span_pair_lt (by omega) x c
        · exact finrank_span_pair_lt (by omega) κ c
      · exact eigSp_ne_top T hTns l.1)
  have hw1a : w1 ∉ Submodule.span K {x, c} := hw1 (Sum.inl 0)
  have hw1b : w1 ∉ Submodule.span K {κ, c} := hw1 (Sum.inl 1)
  have hw1E : ∀ l : Λ, w1 ∉ eigSp T l.1 := fun l => hw1 (Sum.inr l)
  have hw1ne : w1 ≠ 0 := fun h => hw1a (h ▸ Submodule.zero_mem _)
  have hw1li : LinearIndependent K ![w1, T *ᵥ w1] := by
    refine pair_li_of_not_eigen hw1ne fun a ha => ?_
    exact hw1E ⟨a, w1, hw1ne, ha⟩ ((mem_eigSp T a w1).2 ha)
  have hnt : ∀ a b : Fin N → K, ¬ LinearMap.range T.mulVecLin ≤ Submodule.span K {a, b} := by
    intro a b h
    apply finrank_span_pair_lt (by omega) a b
    rw [hR] at h
    exact top_le_iff.1 h
  exact quad_finish K h4 hN A hA hinj hnc ρ κ x w1 hxli hρx hκx hw1li hw1a hw1b (hnt _ _) (hnt _ _)

theorem xphi_quadratic_ge_four' (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ}
    (hN : 4 ≤ N) (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (hdet : A.det = 1)
    (hnc : ∀ x : Fin N → K, ¬ LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (ρ κ : Fin N → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  have hinj : Function.Injective A.mulVec :=
    (Matrix.mulVec_injective_iff_isUnit (A := A)).2
      ((Matrix.isUnit_iff_isUnit_det A).2 (by rw [hdet]; exact isUnit_one))
  by_cases hR : LinearMap.range ((A - 1).mulVecLin) = ⊤
  · exact quad_invertible K h4 hN A hA hinj hnc hR ρ κ hρ hκ
  · exact quad_singular K h4 hN A hA hinj hnc hR ρ κ hρ hκ

end CFSG.LeanEval.Ore
