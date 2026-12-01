module

public import LeanEval.Ore.Lie.GLCore.Split2ExcX1

/-!
# split_two, exceptional class X2 (`(A-1)² = 0`, `rank (A-1) = 3`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem sup_span_ne_top (Kr : Submodule K (Fin 6 → K)) (hKr : Module.finrank K Kr = 3)
    (l : List (Fin 6 → K)) (hl : l.length ≤ 2) :
    Kr ⊔ Submodule.span K {v | v ∈ l} ≠ ⊤ := by
  classical
  intro htop
  have h1 : {v | v ∈ l} = (↑l.toFinset : Set (Fin 6 → K)) := by ext v; simp
  have h2 := finrank_span_finset_le_card (R := K) l.toFinset
  have h3 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  have h4 := Submodule.finrank_add_le_finrank_add_finrank Kr (Submodule.span K {v | v ∈ l})
  rw [htop, finrank_top, hKr] at h4
  rw [h1] at h4
  have : Module.finrank K (Fin 6 → K) = 6 := by simp
  have h5 : Set.finrank K (↑l.toFinset : Set (Fin 6 → K)) ≤ l.toFinset.card := h2
  unfold Set.finrank at h5
  omega


theorem sup_span_ne_top_set (Kr : Submodule K (Fin 6 → K)) (hKr : Module.finrank K Kr = 3)
    (S : Set (Fin 6 → K)) (l : List (Fin 6 → K)) (hl : l.length ≤ 2) (hS : ∀ v, v ∈ S ↔ v ∈ l) :
    Kr ⊔ Submodule.span K S ≠ ⊤ := by
  have : S = {v | v ∈ l} := Set.ext hS
  rw [this]; exact sup_span_ne_top Kr hKr l hl

theorem x2_select (T : Matrix (Fin 6) (Fin 6) K) (hT2 : T * T = 0)
    (hker : Module.finrank K (LinearMap.ker (Matrix.mulVecLin T)) = 3)
    (hran : Module.finrank K (LinearMap.range (Matrix.mulVecLin T)) = 3)
    (c0 r0 : Fin 6 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ p : Fin 3 → (Fin 6 → K),
      LinearIndependent K ![p 0, T *ᵥ p 1, T *ᵥ p 2] ∧
      LinearIndependent K ![T *ᵥ p 0, p 1, p 2] ∧
      Disjoint (Submodule.span K (Set.range ![p 0, T *ᵥ p 1, T *ᵥ p 2]))
        (Submodule.span K (Set.range ![T *ᵥ p 0, p 1, p 2])) ∧
      c0 ∉ Submodule.span K (Set.range ![T *ᵥ p 0, p 1, p 2]) ∧ r0 ⬝ᵥ p 0 ≠ 0 ∧
      T *ᵥ p 0 ≠ 0 ∧ T *ᵥ p 1 ≠ 0 := by
  classical
  set Kr := LinearMap.ker (Matrix.mulVecLin T) with hKr
  have memKr : ∀ v, v ∈ Kr ↔ T *ᵥ v = 0 := fun v => by simp [hKr]
  have hTT : ∀ v, T *ᵥ (T *ᵥ v) = 0 := fun v => by rw [Matrix.mulVec_mulVec, hT2, Matrix.zero_mulVec]
  have hcomap : (Submodule.span K ({c0} : Set (Fin 6 → K))).comap (Matrix.mulVecLin T) ≠ ⊤ := by
    intro htop
    have hle : LinearMap.range (Matrix.mulVecLin T) ≤ Submodule.span K ({c0} : Set (Fin 6 → K)) := by
      rintro _ ⟨v, rfl⟩
      have : v ∈ (Submodule.span K ({c0} : Set (Fin 6 → K))).comap (Matrix.mulVecLin T) := by
        rw [htop]; trivial
      exact this
    have h1 := Submodule.finrank_mono hle
    have h2 : Module.finrank K (Submodule.span K ({c0} : Set (Fin 6 → K))) ≤ 1 := by
      exact (finrank_span_singleton hc).le
    omega
  obtain ⟨p1, hp1a, hp1b⟩ := exists_not_mem_two (LinearMap.ker (dotF r0))
    ((Submodule.span K ({c0} : Set (Fin 6 → K))).comap (Matrix.mulVecLin T))
    (ker_dotF_ne_top r0 hr) hcomap
  have hp1r : r0 ⬝ᵥ p1 ≠ 0 := fun h => hp1a (by simpa using h)
  have hp1T : T *ᵥ p1 ∉ Submodule.span K ({c0} : Set (Fin 6 → K)) := fun h => hp1b (by simpa using h)
  obtain ⟨p2, hp2a, hp2b⟩ := exists_not_mem_two (Kr ⊔ Submodule.span K ({p1} : Set (Fin 6 → K)))
    (Submodule.span K ({T *ᵥ p1, c0} : Set (Fin 6 → K)))
    (sup_span_ne_top_set Kr hker _ [p1] (by simp) (by intro v; simp))
    (span_ne_top_set _ [T *ᵥ p1, c0] (by simp) (by intro v; simp))
  obtain ⟨p3, hp3a, hp3b⟩ := exists_not_mem_two (Kr ⊔ Submodule.span K ({p1, p2} : Set (Fin 6 → K)))
    (Submodule.span K ({T *ᵥ p1, p2, c0} : Set (Fin 6 → K)))
    (sup_span_ne_top_set Kr hker _ [p1, p2] (by simp) (by intro v; simp))
    (span_ne_top_set _ [T *ᵥ p1, p2, c0] (by simp) (by intro v; simp))
  have hp1m : p1 ∈ Submodule.span K ({p1} : Set (Fin 6 → K)) := Submodule.subset_span (by simp)
  have hI2 : ∀ a : Fin 3 → K, a 0 • (T *ᵥ p1) + a 1 • (T *ᵥ p2) + a 2 • (T *ᵥ p3) = 0 → a = 0 := by
    intro a h
    have hv : a 0 • p1 + a 1 • p2 + a 2 • p3 ∈ Kr := by
      rw [memKr]; simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using h
    have hs12 : a 0 • p1 + a 1 • p2 ∈ Submodule.span K ({p1, p2} : Set (Fin 6 → K)) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    have ha2 : a 2 = 0 := by
      by_contra h2
      apply hp3a
      have : p3 = (a 2)⁻¹ • ((a 0 • p1 + a 1 • p2 + a 2 • p3) - (a 0 • p1 + a 1 • p2)) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hv)
        (Submodule.mem_sup_right hs12))
    rw [ha2, zero_smul, add_zero] at hv
    have ha1 : a 1 = 0 := by
      by_contra h1
      apply hp2a
      have : p2 = (a 1)⁻¹ • ((a 0 • p1 + a 1 • p2) - a 0 • p1) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ h1, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left hv)
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ hp1m)))
    rw [ha1, zero_smul, add_zero] at hv
    have ha0 : a 0 = 0 := by
      by_contra h0
      apply hp1T
      have : T *ᵥ p1 = 0 := by
        have := (memKr _).1 hv
        rw [Matrix.mulVec_smul] at this
        exact (smul_eq_zero.1 this).resolve_left h0
      rw [this]; exact Submodule.zero_mem _
    funext i; fin_cases i <;> simp [ha0, ha1, ha2]
  have hmaster : ∀ a b : Fin 3 → K,
      (∑ j, a j • (![p1, T *ᵥ p2, T *ᵥ p3] j)) = ∑ j, b j • (![T *ᵥ p1, p2, p3] j) →
      a = 0 ∧ b = 0 := by
    intro a b h
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    have h1 := congrArg (fun v => T *ᵥ v) h
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hTT, smul_zero, add_zero] at h1
    have h2 := hI2 ![a 0, -b 1, -b 2] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination (norm := module) h1)
    have hb1 : b 1 = 0 := by simpa using congrFun h2 1
    have hb2 : b 2 = 0 := by simpa using congrFun h2 2
    have ha0 : a 0 = 0 := by simpa using congrFun h2 0
    rw [ha0, hb1, hb2] at h
    have h3 := hI2 ![-b 0, a 1, a 2] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      linear_combination (norm := module) h)
    have hb0 : b 0 = 0 := by simpa using congrFun h3 0
    have ha1 : a 1 = 0 := by simpa using congrFun h3 1
    have ha2 : a 2 = 0 := by simpa using congrFun h3 2
    constructor
    · funext i; fin_cases i <;> simp [ha0, ha1, ha2]
    · funext i; fin_cases i <;> simp [hb0, hb1, hb2]
  refine ⟨![p1, p2, p3], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := (hmaster g 0 (by simpa using hg)).1
    exact fun i => congrFun this i
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := (hmaster 0 g (by simpa using hg.symm)).2
    exact fun i => congrFun this i
  · rw [Submodule.disjoint_def]
    intro w hw1 hw2
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw1
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw2
    have := (hmaster a b (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at ha hb ⊢; rw [ha, hb])).1
    rw [← ha, this]; simp
  · intro hmem
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    have mT : T *ᵥ p1 ∈ Submodule.span K ({T *ᵥ p1, p2, c0} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mp2 : p2 ∈ Submodule.span K ({T *ᵥ p1, p2, c0} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mc : c0 ∈ Submodule.span K ({T *ᵥ p1, p2, c0} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mT' : T *ᵥ p1 ∈ Submodule.span K ({T *ᵥ p1, c0} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mc' : c0 ∈ Submodule.span K ({T *ᵥ p1, c0} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    by_cases h2 : b 2 = 0
    · by_cases h1 : b 1 = 0
      · by_cases h0 : b 0 = 0
        · apply hc; rw [← hb, h0, h1, h2]; simp
        · apply hp1T
          have : T *ᵥ p1 = (b 0)⁻¹ • c0 := by
            rw [← hb, h1, h2]; simp [smul_smul, inv_mul_cancel₀ h0]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · apply hp2b
        have : p2 = (b 1)⁻¹ • (c0 - b 0 • T *ᵥ p1) := by
          rw [← hb, h2]; simp [smul_smul, inv_mul_cancel₀ h1]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ mc' (Submodule.smul_mem _ _ mT'))
    · apply hp3b
      have : p3 = (b 2)⁻¹ • (c0 - b 0 • T *ᵥ p1 - b 1 • p2) := by
        rw [← hb, show b 0 • T *ᵥ p1 + b 1 • p2 + b 2 • p3 - b 0 • T *ᵥ p1 - b 1 • p2 =
          b 2 • p3 by abel, smul_smul, inv_mul_cancel₀ h2, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ mc
        (Submodule.smul_mem _ _ mT)) (Submodule.smul_mem _ _ mp2))
  · simpa using hp1r
  · intro h
    apply hp1T
    simp only [Matrix.cons_val_zero] at h
    rw [h]; exact Submodule.zero_mem _
  · intro h
    simp only [Matrix.cons_val_one, Matrix.head_cons] at h
    have := hI2 (Pi.single 1 1) (by simpa [Fin.sum_univ_three] using h)
    have := congrFun this 1
    simp at this


theorem mul_col_apply {m p : Type*} [Fintype m] [Fintype p] (M : Matrix m p K)
    (Y : Matrix p (Fin 3) K) (i : m) (k : Fin 3) : (M * Y) i k = (M *ᵥ (fun r => Y r k)) i := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem exc_X2_S (A : Matrix (Fin 6) (Fin 6) K) (x : Fin 3 → (Fin 6 → K))
    (L : (Fin 6 → K) →ₗ[K] (Fin 3 → K)) (Y : Matrix (Fin 6) (Fin 3) K)
    (Z : Matrix (Fin 3) (Fin 6) K) (hLx : ∀ j, L (x j) = Pi.single j 1)
    (hLY : LinearMap.toMatrix' L * Y = 0) (hZY : Z * Y = 1) (hZX : Z * colMat x = 0)
    (hYZ : Y * Z + colMat x * LinearMap.toMatrix' L = 1)
    (hx0 : ∀ j : Fin 3, j ≠ 0 → (A - 1) *ᵥ x j = 0)
    (hEimg : ∀ y, L y = 0 → ∃ α γ : K, (A - 1) *ᵥ y = α • x 1 + γ • x 2)
    (hy : ∃ y, L y = 0 ∧ (A - 1) *ᵥ y = x 1) :
    Z * A * Y - (Z * A * colMat x) * (LinearMap.toMatrix' L * A * Y) = 1 ∧
      LinearMap.toMatrix' L * (A - 1) * Y ≠ 0 := by
  have hLm : ∀ v, LinearMap.toMatrix' L *ᵥ v = L v := fun v => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hZx : ∀ j, Z *ᵥ x j = 0 := by
    intro j; funext i
    have := congrFun (congrFun hZX i) j
    rw [mul_colMat_apply] at this
    simpa using this
  have hLYc : ∀ k, L (fun r => Y r k) = 0 := by
    intro k; funext i
    have := congrFun (congrFun hLY i) k
    rw [mul_col_apply, hLm] at this
    simpa using this
  have hD : Z * (A - 1) * Y = 0 := by
    ext i k
    rw [mul_col_apply, ← Matrix.mulVec_mulVec]
    obtain ⟨α, γ, h⟩ := hEimg _ (hLYc k)
    rw [h, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hZx, hZx]
    simp
  have hb0 : ∀ k : Fin 3, ((LinearMap.toMatrix' L * (A - 1) * Y : Matrix (Fin 3) (Fin 3) K) 0 k) = 0 := by
    intro k
    rw [mul_col_apply, ← Matrix.mulVec_mulVec, hLm]
    obtain ⟨α, γ, h⟩ := hEimg _ (hLYc k)
    rw [h, map_add, map_smul, map_smul, hLx, hLx]
    simp [Pi.single_apply]
  have hc : ∀ i j : Fin 3, j ≠ 0 → ((Z * (A - 1) * colMat x : Matrix (Fin 3) (Fin 3) K) i j) = 0 := by
    intro i j hj
    rw [mul_colMat_apply, ← Matrix.mulVec_mulVec, hx0 j hj]
    simp
  have hcb : (Z * (A - 1) * colMat x) * (LinearMap.toMatrix' L * (A - 1) * Y) = 0 := by
    ext i k
    rw [Matrix.mul_apply, Fin.sum_univ_three, hb0 k, hc i 1 (by decide), hc i 2 (by decide)]
    simp
  refine ⟨?_, ?_⟩
  · rw [exc_S_formula A _ _ _ _ hLY hZY hZX, hD, hcb]
    simp
  · intro hb
    obtain ⟨y, hy1, hy2⟩ := hy
    have hyY : y = Y *ᵥ (Z *ᵥ y) := by
      have := congrArg (fun M => M *ᵥ y) hYZ
      simp only [Matrix.add_mulVec, Matrix.one_mulVec] at this
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hLm, hy1, Matrix.mulVec_zero,
        add_zero] at this
      exact this.symm
    have h1 := congrArg (fun M => M *ᵥ (Z *ᵥ y)) hb
    simp only [Matrix.zero_mulVec] at h1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hyY, hy2, hLm, hLx] at h1
    have := congrFun h1 1
    simp at this


theorem split2_exc_X2 (A : Matrix (Fin 6) (Fin 6) K) (hA2 : (A - 1) * (A - 1) = 0)
    (hrk : (A - 1).rank = 3) (c0 r0 : Fin 6 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ExcConcl A c0 r0 := by
  set T := A - 1 with hTdef
  have hTT : ∀ v, T *ᵥ (T *ᵥ v) = 0 := fun v => by
    rw [Matrix.mulVec_mulVec, hA2, Matrix.zero_mulVec]
  have hran : Module.finrank K (LinearMap.range (Matrix.mulVecLin T)) = 3 := hrk
  have hker : Module.finrank K (LinearMap.ker (Matrix.mulVecLin T)) = 3 := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin T)
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  obtain ⟨p, hx, he, hd, hc0, hr0, h3, hp1T⟩ := x2_select T hA2 hker hran c0 r0 hc hr
  set x : Fin 3 → (Fin 6 → K) := ![p 0, T *ᵥ p 1, T *ᵥ p 2] with hxdef
  set e : Fin 3 → (Fin 6 → K) := ![T *ᵥ p 0, p 1, p 2] with hedef
  obtain ⟨L, Y, Z, hLx, hLe, hLc, hLker, hLY, hZY, hZX, hYZ⟩ := exc_core x e hx he hd c0 hc0
  have hT : ∀ j, L (T *ᵥ x j) = 0 := by
    intro j
    fin_cases j
    · simpa [hxdef, hedef] using hLe 0
    · simp [hxdef, hTT, map_zero]
    · simp [hxdef, hTT, map_zero]
  have hx0 : ∀ j : Fin 3, j ≠ 0 → T *ᵥ x j = 0 := by
    intro j hj
    fin_cases j
    · exact absurd rfl hj
    · simp [hxdef, hTT]
    · simp [hxdef, hTT]
  have hEimg : ∀ y, L y = 0 → ∃ α γ : K, T *ᵥ y = α • x 1 + γ • x 2 := by
    intro y hy
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hLker y hy)
    simp only [Fin.sum_univ_three, hedef, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    refine ⟨b 1, b 2, ?_⟩
    rw [← hb]
    simp [hxdef, Matrix.mulVec_add, Matrix.mulVec_smul, hTT]
  have hy : ∃ y, L y = 0 ∧ T *ᵥ y = x 1 := by
    refine ⟨p 1, ?_, by simp [hxdef]⟩
    simpa [hedef] using hLe 1
  have hLX := exc_LX L x hLx
  obtain ⟨hS, h4⟩ := exc_X2_S A x L Y Z hLx hLY hZY hZX hYZ hx0 hEimg hy
  have h3' : ∃ j, T *ᵥ x j ≠ 0 := ⟨0, by simpa [hxdef] using h3⟩
  have hr0' : ∃ j, r0 ⬝ᵥ x j ≠ 0 := ⟨0, by simpa [hxdef] using hr0⟩
  exact exc_assemble A c0 r0 x L Y Z hLx hT hLc hLY hZY hZX hYZ h3' hr0' hS h4

end CFSG.LeanEval.Ore.GLCore
