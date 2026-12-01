module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitSmallDef
public import LeanEval.Ore.Lie.PSL.SmallField.SplitExt
public import LeanEval.Ore.Lie.PSL.SmallField.SplitRank2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem conj_of_family {n : ℕ} (M Mm : Matrix (Fin n) (Fin n) K) (f : Fin n → Fin n → K)
    (hli : LinearIndependent K f) (hcol : ∀ j, M *ᵥ f j = ∑ i, Mm i j • f i) :
    ∃ T Ti : Matrix (Fin n) (Fin n) K, T * Ti = 1 ∧ Ti * T = 1 ∧ T * M * Ti = Mm := by
  classical
  set Ti : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => f j i with hTi
  have hunit : IsUnit Ti := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    exact hli
  have hdet : IsUnit Ti.det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hMT : M * Ti = Ti * Mm := by
    ext i j
    have := congrFun (hcol j) i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [hTi, Matrix.mul_apply, Matrix.of_apply]
    rw [this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  refine ⟨Ti⁻¹, Ti, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet, ?_⟩
  rw [Matrix.mul_assoc, hMT, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]


/-- the family `(c0, c1, t_0, …, t_{m-1})` -/
@[expose] def fam {m : ℕ} {V : Type*} (c0 c1 : V) (t : Fin m → V) : Fin (m + 2) → V :=
  Fin.cons c0 (Fin.cons c1 t)

theorem fam_li {m n : ℕ} (M : Matrix (Fin n) (Fin n) K) (c0 c1 : Fin n → K)
    (t : Fin m → Fin n → K) (ht : LinearIndependent K t) (hMt : ∀ j, M *ᵥ t j = 0)
    (hp : LinearIndependent K ![M *ᵥ c0, M *ᵥ c1]) : LinearIndependent K (fam c0 c1 t) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [fam, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one] at hg
  have hM := congrArg (fun z => M *ᵥ z) hg
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero, Matrix.mulVec_sum, hMt,
    smul_zero, Finset.sum_const_zero, add_zero, Fin.succ_zero_eq_one] at hM
  have h01 := (LinearIndependent.pair_iff.1 hp) (g 0) (g 1) (by simpa [add_assoc] using hM)
  rw [h01.1, h01.2] at hg
  simp only [zero_smul, zero_add] at hg
  have htail := Fintype.linearIndependent_iff.1 ht (fun j => g j.succ.succ) hg
  intro i
  refine Fin.cases h01.1 (fun i => ?_) i
  refine Fin.cases h01.2 (fun j => ?_) i
  exact htail j


theorem pair_li (hK : Fintype.card K = 2) {V : Type*} [AddCommGroup V] [Module K V] (x y : V)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) : LinearIndependent K ![x, y] := by
  have h11 := h11_of_card hK
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rcases hK2_of_card hK s with rfl | rfl <;> rcases hK2_of_card hK t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · simp at hst; exact absurd hst hy
  · simp at hst; exact absurd hst hx
  · simp at hst
    exfalso; apply hxy
    have h2 : y + y = 0 := by
      calc y + y = (1 + 1 : K) • y := by rw [add_smul, one_smul]
        _ = 0 := by rw [h11, zero_smul]
    have : x = -y := by rw [eq_neg_iff_add_eq_zero]; exact hst
    rw [this]; exact neg_eq_of_add_eq_zero_right h2


theorem finrank_ker_eq {m : ℕ} (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K)
    (hI : finrank K (LinearMap.range M.mulVecLin) = 2) :
    finrank K (LinearMap.ker M.mulVecLin) = m := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp only [finrank_fin_fun] at this
  omega

theorem struct2 (hK : Fintype.card K = 2) {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K)
    (hI : finrank K (LinearMap.range M.mulVecLin) = 2)
    (hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin) :
    ∃ (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K), LinearIndependent K t ∧
      (∀ j, M *ᵥ t j = 0) ∧ LinearIndependent K ![M *ᵥ c0, M *ᵥ c1] ∧
      M *ᵥ c0 = t ⟨0, by omega⟩ ∧ M *ᵥ c1 = t ⟨1, by omega⟩ := by
  have hKd := finrank_ker_eq M hI
  have hne : LinearMap.range M.mulVecLin ≠ ⊥ := by
    intro h; rw [h] at hI; simp at hI
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨b, hbI, hb0, hba, -⟩ := rank2_basis hK _ hI a haI ha0
  obtain ⟨y1, hy1⟩ := haI
  obtain ⟨y2, hy2⟩ := hbI
  have hli : LinearIndependent K ![a, b] := pair_li hK a b ha0 hb0 (Ne.symm hba)
  have hs : ∀ i, (![a, b] : Fin 2 → Fin (m + 2) → K) i ∈ LinearMap.ker M.mulVecLin := by
    intro i
    fin_cases i
    · exact hle ⟨y1, hy1⟩
    · exact hle ⟨y2, hy2⟩
  obtain ⟨w, hwK, hwli, hw⟩ := exists_ext (LinearMap.ker M.mulVecLin) m (by omega) (m - 2) 2
    (by omega) ![a, b] hs hli
  have hw0 := hw 0
  have hw1 := hw 1
  refine ⟨y1, y2, w, hwli, fun j => ?_, ?_, ?_, ?_⟩
  · simpa using hwK j
  · have e1 : M *ᵥ y1 = a := hy1
    have e2 : M *ᵥ y2 = b := hy2
    rw [e1, e2]; exact hli
  · have : M *ᵥ y1 = a := hy1
    rw [this]
    exact hw0.symm
  · have : M *ᵥ y2 = b := hy2
    rw [this]
    exact hw1.symm


theorem vec_add_self (hK : Fintype.card K = 2) {V : Type*} [AddCommGroup V] [Module K V] (x : V) :
    x + x = 0 := by
  calc x + x = (1 + 1 : K) • x := by rw [add_smul, one_smul]
    _ = 0 := by rw [h11_of_card hK, zero_smul]

theorem vec_eq_of_add_eq_zero' (hK : Fintype.card K = 2) {V : Type*} [AddCommGroup V]
    [Module K V] {x y : V} (h : x + y = 0) : x = y := by
  have h2 := vec_add_self hK y
  have : x = -y := by rw [eq_neg_iff_add_eq_zero]; exact h
  rw [this]; exact neg_eq_of_add_eq_zero_right h2

theorem struct0 (hK : Fintype.card K = 2) {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hinj : ∀ x, M *ᵥ x = x → x = 0)
    (hI : finrank K (LinearMap.range M.mulVecLin) = 2)
    (hd : Disjoint (LinearMap.range M.mulVecLin) (LinearMap.ker M.mulVecLin)) :
    ∃ (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K), LinearIndependent K t ∧
      (∀ j, M *ᵥ t j = 0) ∧ LinearIndependent K ![M *ᵥ c0, M *ᵥ c1] ∧
      M *ᵥ c0 = c1 ∧ M *ᵥ c1 = c0 + c1 := by
  have hKd := finrank_ker_eq M hI
  have hne : LinearMap.range M.mulVecLin ≠ ⊥ := by
    intro h; rw [h] at hI; simp at hI
  obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- elements of the range that are killed by `M` vanish
  have hker0 : ∀ z ∈ LinearMap.range M.mulVecLin, M *ᵥ z = 0 → z = 0 := by
    intro z hz hMz
    exact Submodule.disjoint_def.1 hd z hz hMz
  have hMxI : M *ᵥ x ∈ LinearMap.range M.mulVecLin := ⟨x, rfl⟩
  have hMx0 : M *ᵥ x ≠ 0 := fun h => hx0 (hker0 x hxI h)
  have hMxx : M *ᵥ x ≠ x := fun h => hx0 (hinj x h)
  obtain ⟨b, hbI, hb0, hbx, hI4⟩ := rank2_basis hK _ hI x hxI hx0
  have hxx := vec_add_self hK x
  have hI4' : ∀ i ∈ LinearMap.range M.mulVecLin, i = 0 ∨ i = x ∨ i = M *ᵥ x ∨ i = x + M *ᵥ x := by
    intro i hi
    have hMb := hI4 _ hMxI
    rcases hMb with h | h | h | h
    · exact absurd h hMx0
    · exact absurd h hMxx
    · rcases hI4 i hi with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (h'.trans h.symm)))
      · exact Or.inr (Or.inr (Or.inr (by rw [h', h])))
    · have hb : b = x + M *ᵥ x := by rw [h, ← add_assoc, hxx, zero_add]
      rcases hI4 i hi with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (h'.trans hb)))
      · exact Or.inr (Or.inr (Or.inl (h'.trans h.symm)))
  have hy : M *ᵥ (M *ᵥ x) = x + M *ᵥ x := by
    have hyI : M *ᵥ (M *ᵥ x) ∈ LinearMap.range M.mulVecLin := ⟨M *ᵥ x, rfl⟩
    rcases hI4' _ hyI with h | h | h | h
    · exact absurd (hker0 _ hMxI h) hMx0
    · exfalso
      have hz : M *ᵥ (x + M *ᵥ x) = x + M *ᵥ x := by
        rw [Matrix.mulVec_add, h]; exact add_comm _ _
      have := hinj _ hz
      exact hMxx (vec_eq_of_add_eq_zero' hK this).symm
    · exact absurd (hinj _ h) hMx0
    · exact h
  have hxM : x + M *ᵥ x ≠ 0 := fun h => hMxx (vec_eq_of_add_eq_zero' hK h).symm
  have hp : LinearIndependent K ![M *ᵥ x, M *ᵥ (M *ᵥ x)] := by
    rw [hy]
    refine pair_li hK _ _ hMx0 hxM ?_
    intro h
    apply hx0
    have : x + M *ᵥ x = M *ᵥ x + 0 := by rw [← h, add_zero]
    simpa using this
  obtain ⟨w, hwK, hwli, -⟩ := exists_ext (LinearMap.ker M.mulVecLin) m (by omega) m 0
    (by omega) (fun i : Fin 0 => (0 : Fin (m + 2) → K)) (fun i => i.elim0)
    (linearIndependent_empty_type)
  exact ⟨x, M *ᵥ x, w, hwli, fun j => by simpa using hwK j, hp, rfl, hy⟩


theorem struct1 (hK : Fintype.card K = 2) {m : ℕ} (hm : 2 ≤ m)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hinj : ∀ x, M *ᵥ x = x → x = 0)
    (hI : finrank K (LinearMap.range M.mulVecLin) = 2)
    (hn1 : ¬ LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin)
    (hn2 : ¬ Disjoint (LinearMap.range M.mulVecLin) (LinearMap.ker M.mulVecLin)) :
    ∃ (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K), LinearIndependent K t ∧
      (∀ j, M *ᵥ t j = 0) ∧ LinearIndependent K ![M *ᵥ c0, M *ᵥ c1] ∧
      M *ᵥ c0 = c1 ∧ M *ᵥ c1 = t ⟨0, by omega⟩ := by
  have hKd := finrank_ker_eq M hI
  -- an element of the range not killed by `M`
  obtain ⟨i0, hi0I, hi0K⟩ : ∃ i0 ∈ LinearMap.range M.mulVecLin, M *ᵥ i0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hn1 (fun z hz => h z hz)
  obtain ⟨v, hv⟩ := hi0I
  have hv' : M *ᵥ v = i0 := hv
  -- a nonzero element of range ∩ ker
  obtain ⟨e0, he0I, he0K, he00⟩ : ∃ e0 ∈ LinearMap.range M.mulVecLin, M *ᵥ e0 = 0 ∧ e0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hn2 (Submodule.disjoint_def.2 (fun z hz hzK => h z hz hzK))
  have hc1I : M *ᵥ v ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
  have hMc1 : M *ᵥ (M *ᵥ v) ≠ 0 := by rw [hv']; exact hi0K
  have hc10 : M *ᵥ v ≠ 0 := fun h => hMc1 (by rw [h, Matrix.mulVec_zero])
  have hc1e : M *ᵥ v ≠ e0 := fun h => hMc1 (by rw [h, he0K])
  obtain ⟨b, hbI, hb0, hbe, hI4⟩ := rank2_basis hK _ hI e0 he0I he00
  have hee := vec_add_self hK e0
  have hI4' : ∀ i ∈ LinearMap.range M.mulVecLin,
      i = 0 ∨ i = e0 ∨ i = M *ᵥ v ∨ i = M *ᵥ v + e0 := by
    intro i hi
    rcases hI4 _ hc1I with h | h | h | h
    · exact absurd h hc10
    · exact absurd h hc1e
    · rcases hI4 i hi with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (h'.trans h.symm)))
      · exact Or.inr (Or.inr (Or.inr (h'.trans (by rw [← h]; exact add_comm _ _))))
    · have hb : b = M *ᵥ v + e0 := by rw [h, add_comm e0 b, add_assoc, hee, add_zero]
      rcases hI4 i hi with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (h'.trans hb)))
      · exact Or.inr (Or.inr (Or.inl (h'.trans h.symm)))
  have hjI : M *ᵥ (M *ᵥ v) ∈ LinearMap.range M.mulVecLin := ⟨M *ᵥ v, rfl⟩
  have hj : M *ᵥ (M *ᵥ v) = e0 := by
    rcases hI4' _ hjI with h | h | h | h
    · exact absurd h hMc1
    · exact h
    · exact absurd (hinj _ h) hc10
    · exfalso
      have hz : M *ᵥ (M *ᵥ v + e0) = M *ᵥ v + e0 := by
        rw [Matrix.mulVec_add, he0K, add_zero]; exact h
      have := hinj _ hz
      exact hc1e (vec_eq_of_add_eq_zero' hK this)
  have hs : ∀ i, (fun _ : Fin 1 => e0) i ∈ LinearMap.ker M.mulVecLin := by
    intro i; simpa using he0K
  have hli : LinearIndependent K (fun _ : Fin 1 => e0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Finset.univ_unique, Finset.sum_singleton] at hg
    intro i
    rw [Subsingleton.elim i 0]
    rcases smul_eq_zero.1 hg with h | h
    · exact h
    · exact absurd h he00
  obtain ⟨w, hwK, hwli, hw⟩ := exists_ext (LinearMap.ker M.mulVecLin) m (by omega) (m - 1) 1
    (by omega) (fun _ : Fin 1 => e0) hs hli
  have hw0 := hw 0
  refine ⟨v, M *ᵥ v, w, hwli, fun j => by simpa using hwK j, ?_, rfl, ?_⟩
  · rw [hj]
    exact pair_li hK _ _ hc10 he00 hc1e
  · rw [hj]
    exact hw0.symm


theorem hcol0 (hK : Fintype.card K = 2) {m : ℕ} (hm : m = 2 ∨ m = 3)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K)
    (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K)
    (h0 : M *ᵥ c0 = c1) (h1 : M *ᵥ c1 = c0 + c1) (ht : ∀ j, M *ᵥ t j = 0) :
    ∀ j, M *ᵥ fam c0 c1 t j = ∑ i, modK K (m + 2) 0 i j • fam c0 c1 t i := by
  rcases hm with rfl | rfl <;>
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    all_goals simp [fam, Fin.sum_univ_succ, modK, h0, h1, ht]

theorem hcol1 (hK : Fintype.card K = 2) {m : ℕ} (hm : m = 2 ∨ m = 3)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K)
    (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K)
    (h0 : M *ᵥ c0 = c1) (h1 : M *ᵥ c1 = t ⟨0, by omega⟩) (ht : ∀ j, M *ᵥ t j = 0) :
    ∀ j, M *ᵥ fam c0 c1 t j = ∑ i, modK K (m + 2) 1 i j • fam c0 c1 t i := by
  rcases hm with rfl | rfl <;>
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    all_goals simp [fam, Fin.sum_univ_succ, modK, h0, h1, ht]

theorem hcol2 (hK : Fintype.card K = 2) {m : ℕ} (hm : m = 2 ∨ m = 3)
    (M : Matrix (Fin (m + 2)) (Fin (m + 2)) K)
    (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K)
    (h0 : M *ᵥ c0 = t ⟨0, by omega⟩) (h1 : M *ᵥ c1 = t ⟨1, by omega⟩)
    (ht : ∀ j, M *ᵥ t j = 0) :
    ∀ j, M *ᵥ fam c0 c1 t j = ∑ i, modK K (m + 2) 2 i j • fam c0 c1 t i := by
  rcases hm with rfl | rfl <;>
  · intro j
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) j
    all_goals simp [fam, Fin.sum_univ_succ, modK, h0, h1, ht]

theorem classify (hK : Fintype.card K = 2) {m : ℕ} (hm : m = 2 ∨ m = 3)
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) K) (hdet : IsUnit A.det)
    (hrk : (A - 1).rank = 2) :
    ∃ d : ℕ, d < 3 ∧ ∃ T Ti : Matrix (Fin (m + 2)) (Fin (m + 2)) K, T * Ti = 1 ∧ Ti * T = 1 ∧
      T * A * Ti = modK K (m + 2) d + 1 := by
  have hm2 : 2 ≤ m := by omega
  set M := A - 1 with hMdef
  have hAM : A = M + 1 := by rw [hMdef]; abel
  have hI : finrank K (LinearMap.range M.mulVecLin) = 2 := hrk
  have hinj : ∀ x, M *ᵥ x = x → x = 0 := by
    intro x hx
    have hinjA := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet)
    apply hinjA
    rw [Matrix.mulVec_zero, hAM, Matrix.add_mulVec, Matrix.one_mulVec, hx]
    exact vec_add_self hK x
  have fin : ∀ d : ℕ, d < 3 → ∀ (c0 c1 : Fin (m + 2) → K) (t : Fin m → Fin (m + 2) → K),
      LinearIndependent K t → (∀ j, M *ᵥ t j = 0) → LinearIndependent K ![M *ᵥ c0, M *ᵥ c1] →
      (∀ j, M *ᵥ fam c0 c1 t j = ∑ i, modK K (m + 2) d i j • fam c0 c1 t i) →
      ∃ d : ℕ, d < 3 ∧ ∃ T Ti : Matrix (Fin (m + 2)) (Fin (m + 2)) K, T * Ti = 1 ∧ Ti * T = 1 ∧
        T * A * Ti = modK K (m + 2) d + 1 := by
    intro d hd c0 c1 t ht hMt hp hcol
    obtain ⟨T, Ti, h1, h2, h3⟩ := conj_of_family M (modK K (m + 2) d) (fam c0 c1 t)
      (fam_li M c0 c1 t ht hMt hp) hcol
    refine ⟨d, hd, T, Ti, h1, h2, ?_⟩
    rw [hAM, Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_one, h1]
  by_cases h2 : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin
  · obtain ⟨c0, c1, t, ht, hMt, hp, e0, e1⟩ := struct2 hK hm2 M hI h2
    exact fin 2 (by omega) c0 c1 t ht hMt hp (hcol2 hK hm M c0 c1 t e0 e1 hMt)
  · by_cases hd : Disjoint (LinearMap.range M.mulVecLin) (LinearMap.ker M.mulVecLin)
    · obtain ⟨c0, c1, t, ht, hMt, hp, e0, e1⟩ := struct0 hK hm2 M hinj hI hd
      exact fin 0 (by omega) c0 c1 t ht hMt hp (hcol0 hK hm M c0 c1 t e0 e1 hMt)
    · obtain ⟨c0, c1, t, ht, hMt, hp, e0, e1⟩ := struct1 hK hm2 M hinj hI h2 hd
      exact fin 1 (by omega) c0 c1 t ht hMt hp (hcol1 hK hm M c0 c1 t e0 e1 hMt)

end CFSG.LeanEval.Ore.F2
