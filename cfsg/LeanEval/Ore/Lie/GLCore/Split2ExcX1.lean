module

public import LeanEval.Ore.Lie.GLCore.Split2ExcCore
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# split_two, exceptional class X1 (`A² + A + 1 = 0`)
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Matrix

variable {K : Type*} [Field K]

theorem exc_K01 [Finite K] (hK : Nat.card K = 2) (a : K) : a = 0 ∨ a = 1 := by
  classical
  haveI := Fintype.ofFinite K
  have h : Fintype.card K = 2 := by rwa [Nat.card_eq_fintype_card] at hK
  by_contra hne
  push Not at hne
  have : ({0, 1, a} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
  have hc := Finset.card_le_card this
  rw [Finset.card_univ, h] at hc
  have h01 : (0 : K) ≠ 1 := zero_ne_one
  have : ({0, 1, a} : Finset K).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne.2.symm
    · simp [h01, hne.1.symm]
  omega

theorem exc_one_add_one [Finite K] (hK : Nat.card K = 2) : (1 : K) + 1 = 0 := by
  rcases exc_K01 hK ((1 : K) + 1) with h | h
  · exact h
  · exfalso
    have : (1 : K) = 0 := by
      have := congrArg (fun t => t - 1) h
      simpa using this
    exact one_ne_zero this

theorem span_ne_top_of_list (l : List (Fin 6 → K)) (hl : l.length < 6) :
    Submodule.span K {v | v ∈ l} ≠ ⊤ := by
  classical
  intro htop
  have h1 : {v | v ∈ l} = (↑l.toFinset : Set (Fin 6 → K)) := by ext v; simp
  rw [h1] at htop
  have h2 := finrank_span_finset_le_card (R := K) l.toFinset
  have h3 : Set.finrank K (↑l.toFinset : Set (Fin 6 → K)) = 6 := by
    unfold Set.finrank; rw [htop, finrank_top]; simp
  have h4 : l.toFinset.card ≤ l.length := List.toFinset_card_le l
  omega

theorem span_ne_top_set (S : Set (Fin 6 → K)) (l : List (Fin 6 → K)) (hl : l.length < 6)
    (hS : ∀ v, v ∈ S ↔ v ∈ l) : Submodule.span K S ≠ ⊤ := by
  have : S = {v | v ∈ l} := Set.ext hS
  rw [this]; exact span_ne_top_of_list l hl

theorem ker_dotF_ne_top (w : Fin 6 → K) (hw : w ≠ 0) : LinearMap.ker (dotF w) ≠ ⊤ := by
  intro h
  apply hw
  funext i
  have : (dotF w) (Pi.single i 1) = 0 := by
    have : (Pi.single i 1 : Fin 6 → K) ∈ LinearMap.ker (dotF w) := by rw [h]; trivial
    exact this
  simpa using this


theorem exc_add_self [Finite K] (hK : Nat.card K = 2) {V : Type*} [AddCommGroup V] [Module K V]
    (v : V) : v + v = 0 := by
  have : v + v = ((1 : K) + 1) • v := by rw [add_smul, one_smul]
  rw [this, exc_one_add_one hK, zero_smul]

theorem span_invariant (T : Matrix (Fin 6) (Fin 6) K) (S : Set (Fin 6 → K))
    (h : ∀ s ∈ S, T *ᵥ s ∈ Submodule.span K S) :
    ∀ v ∈ Submodule.span K S, T *ᵥ v ∈ Submodule.span K S := by
  intro v hv
  have : Submodule.span K S ≤ (Submodule.span K S).comap (Matrix.mulVecLin T) :=
    Submodule.span_le.2 fun s hs => h s hs
  exact this hv

theorem x1_pair_step [Finite K] (hK : Nat.card K = 2) (T : Matrix (Fin 6) (Fin 6) K)
    (hT2 : T * T = T + 1) (E : Submodule K (Fin 6 → K)) (hinv : ∀ v ∈ E, T *ᵥ v ∈ E)
    (x : Fin 6 → K) (hx : x ∉ E) (a b : K) (h : a • x + b • (T *ᵥ x) ∈ E) : a = 0 ∧ b = 0 := by
  have hTT : T *ᵥ (T *ᵥ x) = T *ᵥ x + x := by
    rw [Matrix.mulVec_mulVec, hT2, Matrix.add_mulVec, Matrix.one_mulVec]
  rcases exc_K01 hK a with rfl | rfl <;> rcases exc_K01 hK b with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exfalso
    simp only [zero_smul, zero_add, one_smul] at h
    apply hx
    have : x = T *ᵥ (T *ᵥ x) - T *ᵥ x := by rw [hTT]; abel
    rw [this]
    exact E.sub_mem (hinv _ h) h
  · exfalso
    simp only [zero_smul, add_zero, one_smul] at h
    exact hx h
  · exfalso
    simp only [one_smul] at h
    apply hx
    have h2 : T *ᵥ (x + T *ᵥ x) = x := by
      rw [Matrix.mulVec_add, hTT]
      have := exc_add_self hK (T *ᵥ x)
      calc T *ᵥ x + (T *ᵥ x + x) = (T *ᵥ x + T *ᵥ x) + x := by abel
        _ = x := by rw [this, zero_add]
    rw [← h2]
    exact hinv _ h


theorem x1_indep [Finite K] (hK : Nat.card K = 2) (T : Matrix (Fin 6) (Fin 6) K)
    (hT2 : T * T = T + 1) (x1 x2 x3 : Fin 6 → K) (h1 : x1 ≠ 0)
    (h2 : x2 ∉ Submodule.span K {x1, T *ᵥ x1})
    (h3 : x3 ∉ Submodule.span K {x1, T *ᵥ x1, x2, T *ᵥ x2}) (a b : Fin 3 → K)
    (h : (∑ j, a j • (![x1, x2, x3] j)) = ∑ j, b j • (T *ᵥ (![x1, x2, x3] j))) :
    a = 0 ∧ b = 0 := by
  have hTT : ∀ x : Fin 6 → K, T *ᵥ (T *ᵥ x) = T *ᵥ x + x := fun x => by
    rw [Matrix.mulVec_mulVec, hT2, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  set E1 := Submodule.span K ({x1, T *ᵥ x1} : Set (Fin 6 → K)) with hE1
  set E2 := Submodule.span K ({x1, T *ᵥ x1, x2, T *ᵥ x2} : Set (Fin 6 → K)) with hE2
  have hx1E1 : x1 ∈ E1 := Submodule.subset_span (by simp)
  have hTx1E1 : T *ᵥ x1 ∈ E1 := Submodule.subset_span (by simp)
  have hx1E2 : x1 ∈ E2 := Submodule.subset_span (by simp)
  have hTx1E2 : T *ᵥ x1 ∈ E2 := Submodule.subset_span (by simp)
  have hx2E2 : x2 ∈ E2 := Submodule.subset_span (by simp)
  have hTx2E2 : T *ᵥ x2 ∈ E2 := Submodule.subset_span (by simp)
  have inv1 : ∀ v ∈ E1, T *ᵥ v ∈ E1 := by
    refine span_invariant T _ ?_
    intro s hs
    rcases hs with rfl | rfl
    · exact hTx1E1
    · rw [hTT]; exact E1.add_mem hTx1E1 hx1E1
  have inv2 : ∀ v ∈ E2, T *ᵥ v ∈ E2 := by
    refine span_invariant T _ ?_
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hTx1E2
    · rw [hTT]; exact E2.add_mem hTx1E2 hx1E2
    · exact hTx2E2
    · rw [hTT]; exact E2.add_mem hTx2E2 hx2E2
  have hE1E2 : E1 ≤ E2 := Submodule.span_mono (by intro v hv; simp at hv ⊢; tauto)
  -- peel off `x3`
  have hmem3 : a 2 • x3 + (-b 2) • (T *ᵥ x3) ∈ E2 := by
    have : a 2 • x3 + (-b 2) • (T *ᵥ x3) =
        (b 0 • (T *ᵥ x1) - a 0 • x1) + (b 1 • (T *ᵥ x2) - a 1 • x2) := by
      rw [neg_smul]
      have := h
      -- h : a0 x1 + a1 x2 + a2 x3 = b0 Tx1 + b1 Tx2 + b2 Tx3
      linear_combination (norm := module) this
    rw [this]
    exact E2.add_mem (E2.sub_mem (E2.smul_mem _ hTx1E2) (E2.smul_mem _ hx1E2))
      (E2.sub_mem (E2.smul_mem _ hTx2E2) (E2.smul_mem _ hx2E2))
  obtain ⟨ha2, hb2⟩ := x1_pair_step hK T hT2 E2 inv2 x3 h3 _ _ hmem3
  have hb2' : b 2 = 0 := neg_eq_zero.1 hb2
  rw [ha2, hb2'] at h
  simp only [zero_smul, add_zero] at h
  have hmem2 : a 1 • x2 + (-b 1) • (T *ᵥ x2) ∈ E1 := by
    have : a 1 • x2 + (-b 1) • (T *ᵥ x2) = b 0 • (T *ᵥ x1) - a 0 • x1 := by
      rw [neg_smul]
      linear_combination (norm := module) h
    rw [this]
    exact E1.sub_mem (E1.smul_mem _ hTx1E1) (E1.smul_mem _ hx1E1)
  obtain ⟨ha1, hb1⟩ := x1_pair_step hK T hT2 E1 inv1 x2 h2 _ _ hmem2
  have hb1' : b 1 = 0 := neg_eq_zero.1 hb1
  rw [ha1, hb1'] at h
  simp only [zero_smul, add_zero] at h
  have hmem1 : a 0 • x1 + (-b 0) • (T *ᵥ x1) ∈ (⊥ : Submodule K (Fin 6 → K)) := by
    rw [neg_smul]
    have : a 0 • x1 + -(b 0 • (T *ᵥ x1)) = 0 := by
      linear_combination (norm := module) h
    rw [this]; exact Submodule.zero_mem _
  obtain ⟨ha0, hb0⟩ := x1_pair_step hK T hT2 ⊥ (by intro v hv; rw [Submodule.mem_bot] at hv ⊢; subst hv; simp)
    x1 (by rw [Submodule.mem_bot]; exact h1) _ _ hmem1
  have hb0' : b 0 = 0 := neg_eq_zero.1 hb0
  constructor
  · ext i; fin_cases i <;> simp [ha0, ha1, ha2]
  · ext i; fin_cases i <;> simp [hb0', hb1', hb2']


theorem x1_select [Finite K] (hK : Nat.card K = 2) (T : Matrix (Fin 6) (Fin 6) K)
    (hT2 : T * T = T + 1) (c0 r0 : Fin 6 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ x : Fin 3 → (Fin 6 → K), LinearIndependent K x ∧ LinearIndependent K (fun j => T *ᵥ x j) ∧
      Disjoint (Submodule.span K (Set.range x)) (Submodule.span K (Set.range fun j => T *ᵥ x j)) ∧
      c0 ∉ Submodule.span K (Set.range fun j => T *ᵥ x j) ∧ (∃ j, r0 ⬝ᵥ x j ≠ 0) ∧
      ∃ j, T *ᵥ x j ≠ 0 := by
  classical
  have hTT : ∀ x : Fin 6 → K, T *ᵥ (T *ᵥ x) = T *ᵥ x + x := fun x => by
    rw [Matrix.mulVec_mulVec, hT2, Matrix.add_mulVec, Matrix.one_mulVec]
  -- `c' = T⁻¹ c0`
  set c' : Fin 6 → K := (T + 1) *ᵥ c0 with hc'
  have hTc' : T *ᵥ c' = c0 := by
    rw [hc', Matrix.mulVec_mulVec]
    have : T * (T + 1) = 1 := by
      rw [Matrix.mul_add, hT2, Matrix.mul_one]
      have := exc_add_self hK T
      calc T + 1 + T = (T + T) + 1 := by abel
        _ = 1 := by rw [this, zero_add]
    rw [this, Matrix.one_mulVec]
  have hc'0 : c' ≠ 0 := by
    intro h; apply hc; rw [← hTc', h, Matrix.mulVec_zero]
  have hAT : ∀ x : Fin 6 → K, (T + 1) *ᵥ (T *ᵥ x) = x := fun x => by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, hTT]
    have := exc_add_self hK (T *ᵥ x)
    calc T *ᵥ x + x + T *ᵥ x = (T *ᵥ x + T *ᵥ x) + x := by abel
      _ = x := by rw [this, zero_add]
  -- choose `x1`
  obtain ⟨x1, hx1a, hx1b⟩ := exists_not_mem_two (LinearMap.ker (dotF r0))
    (Submodule.span K ({c'} : Set (Fin 6 → K))) (ker_dotF_ne_top r0 hr)
    (span_ne_top_set _ [c'] (by simp) (by intro v; simp))
  have hx1r : r0 ⬝ᵥ x1 ≠ 0 := fun h => hx1a (by simpa using h)
  have hx10 : x1 ≠ 0 := fun h => hx1r (by rw [h, dotProduct_zero])
  obtain ⟨x2, hx2a, hx2b⟩ := exists_not_mem_two
    (Submodule.span K ({x1, T *ᵥ x1} : Set (Fin 6 → K)))
    (Submodule.span K ({x1, c'} : Set (Fin 6 → K)))
    (span_ne_top_set _ [x1, T *ᵥ x1] (by simp) (by intro v; simp))
    (span_ne_top_set _ [x1, c'] (by simp) (by intro v; simp))
  obtain ⟨x3, hx3a, hx3b⟩ := exists_not_mem_two
    (Submodule.span K ({x1, T *ᵥ x1, x2, T *ᵥ x2} : Set (Fin 6 → K)))
    (Submodule.span K ({x1, x2, c'} : Set (Fin 6 → K)))
    (span_ne_top_set _ [x1, T *ᵥ x1, x2, T *ᵥ x2] (by simp) (by intro v; simp))
    (span_ne_top_set _ [x1, x2, c'] (by simp) (by intro v; simp))
  have hind := x1_indep hK T hT2 x1 x2 x3 hx10 hx2a hx3a
  refine ⟨![x1, x2, x3], ?_, ?_, ?_, ?_, ⟨0, by simpa using hx1r⟩, ⟨0, ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := (hind g 0 (by simpa using hg)).1
    exact fun i => congrFun this i
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have := (hind 0 g (by simpa using hg.symm)).2
    exact fun i => congrFun this i
  · rw [Submodule.disjoint_def]
    intro w hw1 hw2
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw1
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hw2
    have := (hind a b (by rw [ha, hb])).1
    rw [← ha, this]; simp
  · intro hmem
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
    have hceq : c' = b 0 • x1 + b 1 • x2 + b 2 • x3 := by
      rw [hc', ← hb]
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, hAT]
    have mx1 : x1 ∈ Submodule.span K ({x1, x2, c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mx2 : x2 ∈ Submodule.span K ({x1, x2, c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mc : c' ∈ Submodule.span K ({x1, x2, c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mx1' : x1 ∈ Submodule.span K ({x1, c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mc' : c' ∈ Submodule.span K ({x1, c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    have mc'' : c' ∈ Submodule.span K ({c'} : Set (Fin 6 → K)) :=
      Submodule.subset_span (by simp)
    rcases exc_K01 hK (b 2) with h2 | h2
    · rcases exc_K01 hK (b 1) with h1 | h1
      · rcases exc_K01 hK (b 0) with h0 | h0
        · apply hc'0; rw [hceq, h0, h1, h2]; simp
        · apply hx1b
          have : x1 = c' := by rw [hceq, h0, h1, h2]; simp
          rw [this]; exact mc''
      · apply hx2b
        have : x2 = c' - b 0 • x1 := by rw [hceq, h1, h2]; simp
        rw [this]
        exact (Submodule.span K ({x1, c'} : Set (Fin 6 → K))).sub_mem mc'
          (Submodule.smul_mem _ _ mx1')
    · apply hx3b
      have : x3 = c' - b 0 • x1 - b 1 • x2 := by
        rw [hceq, h2, one_smul]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ mc (Submodule.smul_mem _ _ mx1))
        (Submodule.smul_mem _ _ mx2)
  · intro h
    have := (hind 0 (Pi.single 0 1) (by simpa [Fin.sum_univ_three] using h.symm)).2
    have := congrFun this 0
    simp at this


theorem split2_exc_X1 [Finite K] (hK : Nat.card K = 2) (A : Matrix (Fin 6) (Fin 6) K)
    (hA : A * A + A + 1 = 0) (c0 r0 : Fin 6 → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ExcConcl A c0 r0 := by
  have hT2 : (A - 1) * (A - 1) = (A - 1) + 1 := by
    have h1 : A * A = -A - 1 := by
      have h0 : A * A + (A + 1) = 0 := by rw [← add_assoc]; exact hA
      have := eq_neg_of_add_eq_zero_left h0
      rw [this]; abel
    have h2 := exc_add_self hK A
    calc (A - 1) * (A - 1) = A * A - (A + A) + 1 := by noncomm_ring
      _ = (A - 1) + 1 := by
          rw [h1, h2]
          have : -A = A := neg_eq_of_add_eq_zero_left h2
          rw [sub_zero]
          calc -A - 1 + 1 = -A := by abel
            _ = A := this
            _ = A - 1 + 1 := by abel
  obtain ⟨x, hx, he, hd, hc0, hr0, h3⟩ := x1_select hK (A - 1) hT2 c0 r0 hc hr
  obtain ⟨L, Y, Z, hLx, hLe, hLc, -, hLY, hZY, hZX, hYZ⟩ :=
    exc_core x (fun j => (A - 1) *ᵥ x j) hx he hd c0 hc0
  have hLX := exc_LX L x hLx
  have hLTX := exc_LTX A L x hLe
  obtain ⟨hD, hbc⟩ := exc_X1_algebra (A - 1) (colMat x) (LinearMap.toMatrix' L) Y Z hT2 hLX hLTX
    hLY hZY hZX hYZ
  have hS : Z * A * Y - (Z * A * colMat x) * (LinearMap.toMatrix' L * A * Y) = 1 := by
    rw [exc_S_formula A _ _ _ _ hLY hZY hZX, hD]
    abel
  have h4 : LinearMap.toMatrix' L * (A - 1) * Y ≠ 0 := by
    intro h; rw [h, Matrix.zero_mul] at hbc; exact zero_ne_one hbc
  exact exc_assemble A c0 r0 x L Y Z hLx hLe hLc hLY hZY hZX hYZ h3 hr0 hS h4

end CFSG.LeanEval.Ore.GLCore
