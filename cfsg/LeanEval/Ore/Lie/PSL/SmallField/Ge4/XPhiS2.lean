module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiS1

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type*} [Field K]

theorem finrank_span_triple_lt {N : ℕ} (hN : 4 ≤ N) (a b c : Fin N → K) :
    Submodule.span K {a, b, c} ≠ ⊤ := by
  classical
  intro h
  have h1 : Module.finrank K (Submodule.span K ({a, b, c} : Set (Fin N → K))) ≤ 3 := by
    have := finrank_span_finset_le_card (R := K) ({a, b, c} : Finset (Fin N → K))
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans (Finset.card_le_three)
  rw [h, finrank_top] at h1
  simp at h1
  omega

theorem mem_span_triple_iff {V : Type*} [AddCommGroup V] [Module K V] (a b c v : V) :
    v ∈ Submodule.span K {a, b, c} ↔ ∃ p q r : K, p • a + q • b + r • c = v := by
  constructor
  · intro h
    obtain ⟨p, z, hz, rfl⟩ := Submodule.mem_span_insert.1 h
    obtain ⟨q, r, rfl⟩ := Submodule.mem_span_pair.1 hz
    exact ⟨p, q, r, by rw [add_assoc]⟩
  · rintro ⟨p, q, r, rfl⟩
    exact Submodule.mem_span_insert.2 ⟨p, q • b + r • c, Submodule.mem_span_pair.2 ⟨q, r, rfl⟩, by rw [add_assoc]⟩

theorem xphi_of_xw (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 4 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (ρ κ x w1 : Fin N → K)
    (hxc : LinearIndependent K ![x, (A - 1) *ᵥ x])
    (hρ : ρ ⬝ᵥ x ≠ 0) (hκ : ∀ a : K, κ ≠ a • ((A - 1) *ᵥ x))
    (hw1 : ∀ a b : K, (A - 1) *ᵥ w1 ≠ a • w1 + b • (A *ᵥ x))
    (hxw : x ∉ Submodule.span K {(A - 1) *ᵥ x, w1})
    (hκw : κ ∉ Submodule.span K {(A - 1) *ᵥ x, w1})
    (h3 : ¬ LinearMap.range ((A - 1).mulVecLin) ≤ Submodule.span K {(A - 1) *ᵥ w1, A *ᵥ x})
    (h5 : ¬ LinearMap.range ((A - 1).mulVecLin) ≤ Submodule.span K {(A - 1) *ᵥ x, w1}) :
    XPhiData A ρ κ := by
  classical
  set T : Matrix (Fin N) (Fin N) K := A - 1 with hT
  have hAT : ∀ v, A *ᵥ v = v + T *ᵥ v := by
    intro v; rw [hT, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  set c : Fin N → K := T *ᵥ x with hc
  set ν : Fin N → K := A *ᵥ x with hν
  have hνx : ν = x + c := hAT x
  have hind2 : ∀ a b : K, a • x + b • c = 0 → a = 0 ∧ b = 0 := fun a b h =>
    LinearIndependent.pair_iff.1 hxc a b h
  let Tl : (Fin N → K) →ₗ[K] (Fin N → K) := T.mulVecLin
  let P1 : Submodule K (Fin N → K) := Submodule.span K {T *ᵥ w1, ν}
  let Rg : Submodule K (Fin N → K) := LinearMap.range Tl
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let B4 : Submodule K (Fin N → K) :=
    if Rg ⊔ Submodule.span K {w1} = ⊤ then (if Rg = ⊤ then ⊥ else Rg) else Rg ⊔ Submodule.span K {w1}
  let B : Fin 4 → Submodule K (Fin N → K) :=
    ![P1.comap Tl, Submodule.span K {x, c, w1}, Submodule.span K {κ, c, w1}, B4]
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i
    fin_cases i
    · intro h
      have h' : P1.comap Tl = ⊤ := h
      apply h3
      intro v hv
      obtain ⟨u, rfl⟩ := hv
      have : u ∈ P1.comap Tl := by rw [h']; trivial
      exact this
    · exact finrank_span_triple_lt hN x c w1
    · exact finrank_span_triple_lt hN κ c w1
    · show B4 ≠ ⊤
      simp only [B4]
      split_ifs with h h'
      · exact bot_ne_top
      · exact h'
      · exact h
  obtain ⟨w2, hw2⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 4)
    (by simpa using h4) B hB
  have hw2a : T *ᵥ w2 ∉ P1 := hw2 0
  have hw2b : w2 ∉ Submodule.span K {x, c, w1} := hw2 1
  have hw2c : w2 ∉ Submodule.span K {κ, c, w1} := hw2 2
  have hw2d : w2 ∉ B4 := hw2 3
  set U : Submodule K (Fin N → K) := Submodule.span K {c, w1, w2} with hU
  have hcU : c ∈ U := Submodule.subset_span (by simp)
  have hw1U : w1 ∈ U := Submodule.subset_span (by simp)
  have hw2U : w2 ∈ U := Submodule.subset_span (by simp)
  have hxU : x ∉ U := by
    intro h
    obtain ⟨p, q, e, hpqe⟩ := (mem_span_triple_iff c w1 w2 x).1 h
    by_cases he : e = 0
    · apply hxw
      exact Submodule.mem_span_pair.2 ⟨p, q, by rw [he, zero_smul, add_zero] at hpqe; exact hpqe⟩
    · apply hw2b
      rw [mem_span_triple_iff]
      refine ⟨e⁻¹, -(e⁻¹ * p), -(e⁻¹ * q), ?_⟩
      have h1 : e • w2 = x - p • c - q • w1 := by rw [← hpqe]; module
      calc e⁻¹ • x + (-(e⁻¹ * p)) • c + (-(e⁻¹ * q)) • w1
          = e⁻¹ • (x - p • c - q • w1) := by module
        _ = w2 := by rw [← h1, smul_smul, inv_mul_cancel₀ he, one_smul]
  have hκU : κ ∉ U := by
    intro h
    obtain ⟨p, q, e, hpqe⟩ := (mem_span_triple_iff c w1 w2 κ).1 h
    by_cases he : e = 0
    · apply hκw
      exact Submodule.mem_span_pair.2 ⟨p, q, by rw [he, zero_smul, add_zero] at hpqe; exact hpqe⟩
    · apply hw2c
      rw [mem_span_triple_iff]
      refine ⟨e⁻¹, -(e⁻¹ * p), -(e⁻¹ * q), ?_⟩
      have h1 : e • w2 = κ - p • c - q • w1 := by rw [← hpqe]; module
      calc e⁻¹ • κ + (-(e⁻¹ * p)) • c + (-(e⁻¹ * q)) • w1
          = e⁻¹ • (κ - p • c - q • w1) := by module
        _ = w2 := by rw [← h1, smul_smul, inv_mul_cancel₀ he, one_smul]
  have hcR : c ∈ Rg := ⟨x, rfl⟩
  obtain ⟨r, hrR, hrU⟩ : ∃ r ∈ Rg, r ∉ U := by
    by_contra hcon
    push Not at hcon
    have hRU : Rg ≤ U := hcon
    by_cases hR : Rg = ⊤
    · exact finrank_span_triple_lt hN c w1 w2 (top_le_iff.1 (hR ▸ hRU))
    by_cases hRw : Rg ⊔ Submodule.span K {w1} = ⊤
    · -- finrank argument
      have hw2Rg : w2 ∉ Rg := by
        have := hw2d
        simp only [B4, if_pos hRw, if_neg hR] at this
        exact this
      have hfU : Module.finrank K U ≤ 3 := by
        have := finrank_span_finset_le_card (R := K) ({c, w1, w2} : Finset (Fin N → K))
        rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at this
        exact this.trans Finset.card_le_three
      have hf1 : Module.finrank K ↥(Rg ⊔ Submodule.span K {w1}) ≤ Module.finrank K Rg + 1 := by
        have h1 := Submodule.finrank_add_le_finrank_add_finrank Rg (Submodule.span K {w1})
        have h2 : Module.finrank K (Submodule.span K {w1}) ≤ 1 := by
          have := finrank_span_finset_le_card (R := K) ({w1} : Finset (Fin N → K))
          rw [Set.finrank, Finset.coe_singleton, Finset.card_singleton] at this
          exact this
        omega
      rw [hRw, finrank_top] at hf1
      simp at hf1
      have hfR : Module.finrank K Rg ≤ Module.finrank K U := Submodule.finrank_mono hRU
      have heq : Rg = U := Submodule.eq_of_le_of_finrank_le hRU (by omega)
      exact hw2Rg (heq ▸ hw2U)
    · have hw2Rg : w2 ∉ Rg ⊔ Submodule.span K {w1} := by
        have := hw2d
        simp only [B4, if_neg hRw] at this
        exact this
      apply h5
      intro r hr
      obtain ⟨p, q, e, hpqe⟩ := (mem_span_triple_iff c w1 w2 r).1 (hRU hr)
      by_cases he : e = 0
      · rw [he, zero_smul, add_zero] at hpqe
        exact Submodule.mem_span_pair.2 ⟨p, q, hpqe⟩
      · exfalso
        apply hw2Rg
        have h1 : w2 = e⁻¹ • r - (e⁻¹ * p) • c - (e⁻¹ * q) • w1 := by
          have : e • w2 = r - p • c - q • w1 := by rw [← hpqe]; module
          calc w2 = e⁻¹ • (e • w2) := by rw [smul_smul, inv_mul_cancel₀ he, one_smul]
            _ = _ := by rw [this]; module
        rw [h1]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
        · exact Submodule.mem_sup_left (Rg.smul_mem _ hr)
        · exact Submodule.mem_sup_left (Rg.smul_mem _ hcR)
        · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w1))
  obtain ⟨φ, hφU, hφx, hφκ, hφr⟩ := exists_functional U x κ r hxU hκU hrU (by omega)
  have hφc : φ c = 0 := hφU c hcU
  have hφw1 : φ w1 = 0 := hφU w1 hw1U
  have hφw2 : φ w2 = 0 := hφU w2 hw2U
  have hφν : φ ν = 1 := by rw [hνx, map_add, hφx, hφc]; simp
  have hνne : ν ≠ 0 := by
    intro h; rw [hνx] at h
    have := hind2 1 1 (by rw [one_smul, one_smul]; exact h)
    exact one_ne_zero this.1
  have hTw1ν : ∀ a e : K, a • (T *ᵥ w1) + e • ν = 0 → a = 0 ∧ e = 0 := by
    intro a e h
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at h
      exact ⟨ha, (smul_eq_zero.1 h).resolve_right hνne⟩
    · exfalso
      apply hw1 0 (-(a⁻¹ * e))
      have : T *ᵥ w1 = -(a⁻¹ • e • ν) := by
        have h' : a • (T *ᵥ w1) = -(e • ν) := by rw [eq_neg_iff_add_eq_zero]; exact h
        calc T *ᵥ w1 = a⁻¹ • (a • (T *ᵥ w1)) := by rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
          _ = _ := by rw [h']; module
      rw [this]; module
  refine ⟨x, φ, w1, w2, w1, hφx, hφν, ?_, ?_, hρ, hφκ, hφw1, hφw2, hφw1, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have := hind2 (s + t) t (by
      have h : s • x + t • ν = 0 := hst
      rw [hνx] at h; rw [← h]; module)
    obtain ⟨h1, h2⟩ := this
    exact ⟨by rw [h2, add_zero] at h1; exact h1, h2⟩
  · obtain ⟨v, hv⟩ := hrR
    refine ⟨v - φ v • x, ?_, ?_⟩
    · rw [map_sub, map_smul, hφx]; simp
    · have h1 : T *ᵥ (v - φ v • x) = r - φ v • c := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
        exact congrArg₂ _ hv rfl
      rw [hAT, map_add, h1]
      simp only [map_sub, map_smul, hφx, hφc, smul_eq_mul]
      simpa using hφr
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hg' : g 0 • (A *ᵥ w1 - w1) + g 1 • (A *ᵥ w2 - w2) + g 2 • ν = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have e1 : A *ᵥ w1 - w1 = T *ᵥ w1 := by rw [hAT]; abel
    have e2 : A *ᵥ w2 - w2 = T *ᵥ w2 := by rw [hAT]; abel
    rw [e1, e2] at hg'
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hw2a
      refine Submodule.mem_span_pair.2 ⟨-(g 1)⁻¹ * g 0, -(g 1)⁻¹ * g 2, ?_⟩
      have h3 : g 1 • (T *ᵥ w2) = -(g 0 • (T *ᵥ w1) + g 2 • ν) := by
        rw [eq_neg_iff_add_eq_zero]; rw [← hg']; abel
      calc (-(g 1)⁻¹ * g 0) • (T *ᵥ w1) + (-(g 1)⁻¹ * g 2) • ν
          = (g 1)⁻¹ • (-(g 0 • (T *ᵥ w1) + g 2 • ν)) := by module
        _ = (g 1)⁻¹ • (g 1 • (T *ᵥ w2)) := by rw [h3]
        _ = T *ᵥ w2 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hg1, zero_smul, add_zero] at hg'
    have := hTw1ν (g 0) (g 2) hg'
    intro i; fin_cases i
    · exact this.1
    · exact hg1
    · exact this.2
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨p, hp⟩ : ∃ p, p = φ (A *ᵥ w1) := ⟨_, rfl⟩
    have hst' : s • w1 + t • (A *ᵥ w1 - p • ν) = 0 := by rw [hp]; exact hst
    rw [hAT w1] at hst'
    by_cases ht : t = 0
    · rw [ht, zero_smul, add_zero] at hst'
      have hw1ne : w1 ≠ 0 := by
        intro h0
        apply hw1 0 0
        rw [h0]; simp
      exact ⟨(smul_eq_zero.1 hst').resolve_right hw1ne, ht⟩
    · exfalso
      apply hw1 (-(t⁻¹ * (s + t))) p
      have h1 : t • (T *ᵥ w1) = -((s + t) • w1) + (t * p) • ν := by
        have : s • w1 + t • (w1 + T *ᵥ w1 - p • ν) = 0 := hst'
        calc t • (T *ᵥ w1) = (s • w1 + t • (w1 + T *ᵥ w1 - p • ν)) - (s + t) • w1 + (t * p) • ν := by module
          _ = _ := by rw [this]; module
      calc T *ᵥ w1 = t⁻¹ • (t • (T *ᵥ w1)) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = _ := by rw [h1]; match_scalars <;> field_simp

end CFSG.LeanEval.Ore
