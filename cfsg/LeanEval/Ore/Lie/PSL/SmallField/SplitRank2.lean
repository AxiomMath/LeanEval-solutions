module

public import LeanEval.Ore.Lie.PSL.SmallField.SplitAux
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Matrix.Rank
public import LeanEval.Ore.Lie.PSL.SmallField.SplitVec

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K]

theorem natCard_pow [Fintype K] (hK : Fintype.card K = 2) {n : ℕ} (X : Submodule K (Fin n → K)) :
    Nat.card X = 2 ^ finrank K X := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, hK]

theorem choose_u [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 3 ≤ k)
    (ML : (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K)) (hI : finrank K (LinearMap.range ML) = 2)
    (c0 r0 : Fin (k + 2) → K) (hr : r0 ≠ 0) :
    ∃ u, r0 ⬝ᵥ u = 1 ∧ ML u ∉ Submodule.span K {c0} ∧
      u ∉ LinearMap.range ML ⊔ Submodule.span K {c0} := by
  set X0 : Submodule K (Fin (k + 2) → K) := Submodule.comap ML (Submodule.span K {c0}) with hX0
  set W : Submodule K (Fin (k + 2) → K) := LinearMap.range ML ⊔ Submodule.span K {c0} with hW
  have hspan1 : finrank K (Submodule.span K {c0}) ≤ 1 := by
    have := finrank_span_finset_le_card (R := K) ({c0} : Finset (Fin (k + 2) → K))
    rw [Finset.coe_singleton, Finset.card_singleton] at this
    exact this
  have hX0ne : X0 ≠ ⊤ := by
    intro h
    have hle : LinearMap.range ML ≤ Submodule.span K {c0} := by
      rintro _ ⟨x, rfl⟩
      have : x ∈ X0 := by rw [h]; trivial
      exact this
    have := Submodule.finrank_mono hle
    omega
  have hX0dim : finrank K X0 ≤ k + 1 := by
    have := Submodule.finrank_lt hX0ne
    simp at this
    omega
  have hWdim : finrank K W ≤ 3 := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range ML) (Submodule.span K {c0})
    rw [hW]; omega
  have hcard : Nat.card X0 + Nat.card W < Nat.card (Fin (k + 2) → K) := by
    rw [natCard_pow hK X0, natCard_pow hK W]
    have hV : Nat.card (Fin (k + 2) → K) = 2 ^ (k + 2) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, hK, Fintype.card_fin]
    rw [hV]
    have h1 : 2 ^ finrank K X0 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) hX0dim
    have h2 : 2 ^ finrank K W ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hWdim
    have h3 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have h4 : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨z, hz1, hzX, hzW⟩ := exists_avoid hK r0 hr X0 W hcard
  exact ⟨z, hz1, hzX, hzW⟩

theorem rank2_basis [Fintype K] (hK : Fintype.card K = 2) {V : Type u} [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (I : Submodule K V) (hI : finrank K I = 2) (a : V) (haI : a ∈ I) (ha : a ≠ 0) :
    ∃ b ∈ I, b ≠ 0 ∧ b ≠ a ∧ ∀ i ∈ I, i = 0 ∨ i = a ∨ i = b ∨ i = a + b := by
  have h11 := h11_of_card hK
  have hspan1 : finrank K (Submodule.span K {a}) ≤ 1 := by
    have := finrank_span_finset_le_card (R := K) ({a} : Finset V)
    rw [Finset.coe_singleton, Finset.card_singleton] at this
    exact this
  obtain ⟨b, hbI, hbS⟩ : ∃ b ∈ I, b ∉ Submodule.span K {a} := by
    by_contra h
    push Not at h
    have hle : I ≤ Submodule.span K {a} := h
    have := Submodule.finrank_mono hle
    omega
  have hb0 : b ≠ 0 := fun h => hbS (by rw [h]; exact Submodule.zero_mem _)
  have hba : b ≠ a := fun h => hbS (by rw [h]; exact Submodule.mem_span_singleton_self a)
  have hli : LinearIndependent K ![a, b] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    rcases hK2_of_card hK s with rfl | rfl <;> rcases hK2_of_card hK t with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp at hst; exact absurd hst hb0
    · simp at hst; exact absurd hst ha
    · simp at hst
      exfalso; apply hba
      have : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
      rw [this]
      have : a + a = 0 := by
        calc a + a = (1 + 1 : K) • a := by rw [add_smul, one_smul]
          _ = 0 := by rw [h11, zero_smul]
      exact neg_eq_of_add_eq_zero_right this
  have hfr : finrank K (Submodule.span K (Set.range ![a, b])) = 2 := by
    rw [finrank_span_eq_card hli]; simp
  have hle : Submodule.span K (Set.range ![a, b]) ≤ I := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact haI
    · exact hbI
  have heq : Submodule.span K (Set.range ![a, b]) = I :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [hfr, hI])
  refine ⟨b, hbI, hb0, hba, fun i hi => ?_⟩
  rw [← heq] at hi
  have hrange : Set.range ![a, b] = {a, b} := by
    ext x; simp [Fin.exists_fin_two]; tauto
  rw [hrange, Submodule.mem_span_pair] at hi
  obtain ⟨α, β, rfl⟩ := hi
  rcases hK2_of_card hK α with rfl | rfl <;> rcases hK2_of_card hK β with rfl | rfl <;> simp

theorem exists_k0 {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (I Kr : Submodule K V) (hI : finrank K I = 2) (hKr : 4 ≤ finrank K Kr) (u c0 : V)
    (hu : u ∉ Kr) : ∃ k0 ∈ Kr, k0 ∉ I ⊔ Submodule.span K {u, c0} := by
  classical
  by_contra h
  push Not at h
  have hle : Kr ≤ I ⊔ Submodule.span K {u, c0} := h
  have huY : u ∈ I ⊔ Submodule.span K {u, c0} :=
    Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hlt : Kr < I ⊔ Submodule.span K {u, c0} :=
    lt_of_le_of_ne hle (fun h' => hu (by rw [h']; exact huY))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Submodule.finrank_add_le_finrank_add_finrank I (Submodule.span K {u, c0})
  have h3 : finrank K (Submodule.span K {u, c0}) ≤ 2 := by
    have := finrank_span_finset_le_card (R := K) ({u, c0} : Finset V)
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  omega

theorem exists_func [Fintype K] (hK : Fintype.card K = 2) {V : Type u} [AddCommGroup V]
    [Module K V] (I : Submodule K V) (a b u k0 c0 : V)
    (haI : a ∈ I) (hbI : b ∈ I) (ha : a ≠ 0) (hb : b ≠ 0) (hba : b ≠ a)
    (hIp : ∀ i ∈ I, i = 0 ∨ i = a ∨ i = b ∨ i = a + b)
    (hc0 : c0 ≠ 0) (hca : c0 ≠ a)
    (hu : u ∉ I) (huc : u + c0 ∉ I) (hk : k0 ∉ I) (huk : u + k0 ∉ I) (hck : c0 + k0 ∉ I)
    (hcuk : u + c0 + k0 ∉ I) :
    ∃ φ : V →ₗ[K] K, φ a = 0 ∧ φ b = 1 ∧ φ u = 1 ∧ φ k0 = 1 ∧ φ c0 = 1 := by
  have h11 := h11_of_card hK
  have hrel : ∀ (g0 g1 : K) (y : V), g0 • a + g1 • b + y = 0 → y ∈ I := by
    intro g0 g1 y h
    have : y = -(g0 • a + g1 • b) := eq_neg_of_add_eq_zero_right h
    rw [this]
    exact I.neg_mem (I.add_mem (I.smul_mem g0 haI) (I.smul_mem g1 hbI))
  have hpair : ∀ g0 g1 : K, g0 • a + g1 • b = 0 → g0 = 0 ∧ g1 = 0 := by
    intro g0 g1 h
    rcases hK2_of_card hK g0 with rfl | rfl <;> rcases hK2_of_card hK g1 with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp at h; exact absurd h hb
    · simp at h; exact absurd h ha
    · simp at h
      exfalso; apply hba
      have h2 : a + a = 0 := by
        calc a + a = (1 + 1 : K) • a := by rw [add_smul, one_smul]
          _ = 0 := by rw [h11, zero_smul]
      have : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
      rw [this]; exact neg_eq_of_add_eq_zero_right h2
  by_cases hcI : c0 ∈ I
  · -- c0 ∈ I, so c0 = b or c0 = a + b
    have hc : c0 = b ∨ c0 = a + b := by
      rcases hIp c0 hcI with h | h | h | h
      · exact absurd h hc0
      · exact absurd h hca
      · exact Or.inl h
      · exact Or.inr h
    have hli : LinearIndependent K ![a, b, u, k0] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue] at hg
      have h23 : g 2 = 0 ∧ g 3 = 0 := by
        rcases hK2_of_card hK (g 2) with h2 | h2 <;> rcases hK2_of_card hK (g 3) with h3 | h3
        · exact ⟨h2, h3⟩
        · rw [h2, h3] at hg; simp at hg; exact absurd (hrel _ _ _ hg) hk
        · rw [h2, h3] at hg; simp at hg; exact absurd (hrel _ _ _ hg) hu
        · rw [h2, h3] at hg; simp at hg
          exact absurd (hrel _ _ (u + k0) (by rw [← add_assoc]; exact hg)) huk
      rw [h23.1, h23.2] at hg
      simp at hg
      have h01 := hpair _ _ hg
      intro i
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h23.1
      · exact h23.2
    obtain ⟨φ, hφ⟩ := exists_dual_prescribed hli ![0, 1, 1, 1]
    have e0 := hφ 0; have e1 := hφ 1; have e2 := hφ 2; have e3 := hφ 3
    simp at e0 e1 e2 e3
    refine ⟨φ, e0, e1, e2, e3, ?_⟩
    rcases hc with h | h
    · rw [h]; exact e1
    · rw [h, map_add, e0, e1, zero_add]
  · have hli : LinearIndependent K ![a, b, u, k0, c0] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.isValue] at hg
      have h234 : g 2 = 0 ∧ g 3 = 0 ∧ g 4 = 0 := by
        rcases hK2_of_card hK (g 2) with h2 | h2 <;> rcases hK2_of_card hK (g 3) with h3 | h3 <;>
          rcases hK2_of_card hK (g 4) with h4 | h4
        · exact ⟨h2, h3, h4⟩
        · rw [h2, h3, h4] at hg; simp at hg; exact absurd (hrel _ _ _ hg) hcI
        · rw [h2, h3, h4] at hg; simp at hg; exact absurd (hrel _ _ _ hg) hk
        · rw [h2, h3, h4] at hg; simp at hg
          exact absurd (hrel _ _ (k0 + c0) (by rw [← add_assoc]; exact hg))
            (by rwa [add_comm])
        · rw [h2, h3, h4] at hg; simp at hg; exact absurd (hrel _ _ _ hg) hu
        · rw [h2, h3, h4] at hg; simp at hg
          exact absurd (hrel _ _ (u + c0) (by rw [← add_assoc]; exact hg)) huc
        · rw [h2, h3, h4] at hg; simp at hg
          exact absurd (hrel _ _ (u + k0) (by rw [← add_assoc]; exact hg)) huk
        · rw [h2, h3, h4] at hg; simp at hg
          exact absurd (hrel _ _ (u + k0 + c0) (by rw [← add_assoc, ← add_assoc]; exact hg))
            (by rwa [add_right_comm])
      rw [h234.1, h234.2.1, h234.2.2] at hg
      simp at hg
      have h01 := hpair _ _ hg
      intro i
      fin_cases i
      · exact h01.1
      · exact h01.2
      · exact h234.1
      · exact h234.2.1
      · exact h234.2.2
    obtain ⟨φ, hφ⟩ := exists_dual_prescribed hli ![0, 1, 1, 1, 1]
    have e0 := hφ 0; have e1 := hφ 1; have e2 := hφ 2; have e3 := hφ 3; have e4 := hφ 4
    simp at e0 e1 e2 e3 e4
    exact ⟨φ, e0, e1, e2, e3, e4⟩

theorem split_vec_rank2 [Fintype K] (hK : Fintype.card K = 2) (k : ℕ) (hk : 4 ≤ k)
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) K) (hrk : Matrix.rank (A - 1) = 2)
    (c0 r0 : Fin (k + 2) → K) (hc : c0 ≠ 0) (hr : r0 ≠ 0) :
    ∃ u l : Fin (k + 2) → K, l ⬝ᵥ u = 1 ∧ r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ c0 = 1 ∧
      (A - 1) *ᵥ u ≠ 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ u) = 0 ∧
      (∃ x, l ⬝ᵥ x = 0 ∧ l ⬝ᵥ ((A - 1) *ᵥ x) ≠ 0) ∧
      ((∃ x1 x2, l ⬝ᵥ x1 = 0 ∧ l ⬝ᵥ x2 = 0 ∧ dlt A u l x1 ≠ 0 ∧ dlt A u l x2 ≠ 0 ∧
        dlt A u l x1 ≠ dlt A u l x2) ∨ (k = 2 ∧ ∀ x, l ⬝ᵥ x = 0 → dlt A u l x = 0)) := by
  have h11 := h11_of_card hK
  set ML : (Fin (k + 2) → K) →ₗ[K] (Fin (k + 2) → K) := Matrix.mulVecLin (A - 1) with hML
  have hMLx : ∀ x, ML x = (A - 1) *ᵥ x := fun x => rfl
  set I := LinearMap.range ML with hIdef
  have hI : finrank K I = 2 := hrk
  have hKr : finrank K (LinearMap.ker ML) = k := by
    have := LinearMap.finrank_range_add_finrank_ker ML
    rw [Module.finrank_fin_fun] at this
    have hI' : finrank K (LinearMap.range ML) = 2 := hI
    omega
  obtain ⟨u, hu1, huX, huW⟩ := choose_u hK k (by omega) ML hI c0 r0 hr
  have haI : ML u ∈ I := ⟨u, rfl⟩
  have ha0 : ML u ≠ 0 := fun h => huX (by rw [h]; exact Submodule.zero_mem _)
  have hca : c0 ≠ ML u := fun h => huX (by rw [← h]; exact Submodule.mem_span_singleton_self c0)
  have huI : u ∉ I := fun h => huW (Submodule.mem_sup_left h)
  have hcmem : c0 ∈ I ⊔ Submodule.span K {c0} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self c0)
  have huc : u + c0 ∉ I := by
    intro h
    apply huW
    have : u = (u + c0) + (-1 : K) • c0 := by simp
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.smul_mem _ _ hcmem)
  obtain ⟨b, hbI, hb0, hba, hIp⟩ := rank2_basis hK I hI (ML u) haI ha0
  have huK : u ∉ LinearMap.ker ML := fun h => ha0 (LinearMap.mem_ker.1 h)
  obtain ⟨k0, hk0K, hk0Y⟩ := exists_k0 I (LinearMap.ker ML) hI (by omega) u c0 huK
  have hMk0 : ML k0 = 0 := LinearMap.mem_ker.1 hk0K
  have huY : u ∈ Submodule.span K ({u, c0} : Set (Fin (k + 2) → K)) :=
    Submodule.subset_span (by simp)
  have hcY : c0 ∈ Submodule.span K ({u, c0} : Set (Fin (k + 2) → K)) :=
    Submodule.subset_span (by simp)
  have hk : k0 ∉ I := fun h => hk0Y (Submodule.mem_sup_left h)
  have huk : u + k0 ∉ I := by
    intro h
    apply hk0Y
    have : k0 = (u + k0) + (-1 : K) • u := by simp
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ huY))
  have hck : c0 + k0 ∉ I := by
    intro h
    apply hk0Y
    have : k0 = (c0 + k0) + (-1 : K) • c0 := by simp
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hcY))
  have hcuk : u + c0 + k0 ∉ I := by
    intro h
    apply hk0Y
    have : k0 = (u + c0 + k0) + (-1 : K) • u + (-1 : K) • c0 := by simp; abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.mem_sup_left h)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ huY)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hcY))
  obtain ⟨φ, hφa, hφb, hφu, hφk, hφc⟩ := exists_func hK I (ML u) b u k0 c0 haI hbI ha0 hb0 hba hIp
    hc hca huI huc hk huk hck hcuk
  obtain ⟨l, hl⟩ := dual_eq_dot φ
  have hbI' := hbI
  obtain ⟨w, hw⟩ := hbI
  have hdbl : ∀ x : K, x + x = 0 := fun x => by
    calc x + x = x * (1 + 1) := by ring
      _ = 0 := by rw [h11, mul_zero]
  have hlu : l ⬝ᵥ u = 1 := by rw [← hl]; exact hφu
  have hlk : l ⬝ᵥ k0 = 1 := by rw [← hl]; exact hφk
  have hla' : l ⬝ᵥ ML u = 0 := by rw [← hl]; exact hφa
  have hlb : l ⬝ᵥ b = 1 := by rw [← hl]; exact hφb
  set x2 : Fin (k + 2) → K := w + (l ⬝ᵥ w) • k0 with hx2
  have hlx2 : l ⬝ᵥ x2 = 0 := by
    rw [hx2, dotProduct_add, dotProduct_smul, hlk, smul_eq_mul, mul_one, hdbl]
  have hMx2 : ML x2 = b := by
    rw [hx2, map_add, map_smul, hMk0, smul_zero, add_zero, hw]
  have hlx1 : l ⬝ᵥ (u + k0) = 0 := by rw [dotProduct_add, hlu, hlk, h11]
  have hMx1 : ML (u + k0) = ML u := by rw [map_add, hMk0, add_zero]
  have hd1 : dlt A u l (u + k0) = ML u := by
    rw [dlt]
    change ML (u + k0) - (l ⬝ᵥ ML (u + k0)) • (u + ML u) = ML u
    rw [hMx1, hla', zero_smul, sub_zero]
  have hd2 : dlt A u l x2 = b - (u + ML u) := by
    rw [dlt]
    change ML x2 - (l ⬝ᵥ ML x2) • (u + ML u) = b - (u + ML u)
    rw [hMx2, hlb, one_smul]
  refine ⟨u, l, hlu, hu1, ?_, ha0, hla', ⟨x2, hlx2, ?_⟩, Or.inl ⟨u + k0, x2, hlx1, hlx2, ?_, ?_, ?_⟩⟩
  · rw [← hl]; exact hφc
  · change l ⬝ᵥ ML x2 ≠ 0
    rw [hMx2, hlb]; exact one_ne_zero
  · rw [hd1]; exact ha0
  · rw [hd2]
    intro h
    apply huI
    have : u = b - ML u - (b - (u + ML u)) := by abel
    rw [this, h, sub_zero]
    exact I.sub_mem hbI' haI
  · rw [hd1, hd2]
    intro h
    apply huI
    have : u = b - ML u - ML u - (b - (u + ML u) - ML u) := by abel
    rw [this, ← h, sub_self, sub_zero]
    exact I.sub_mem (I.sub_mem hbI' haI) haI

end CFSG.LeanEval.Ore.F2
