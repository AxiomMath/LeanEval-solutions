module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Union
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Span.Basic

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type*} [Field K]

theorem finrank_span_pair_lt {N : ℕ} (hN : 3 ≤ N) (a b : Fin N → K) :
    Submodule.span K {a, b} ≠ ⊤ := by
  classical
  intro h
  have h1 : Module.finrank K (Submodule.span K ({a, b} : Set (Fin N → K))) ≤ 2 := by
    have := finrank_span_finset_le_card (R := K) ({a, b} : Finset (Fin N → K))
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    exact this.trans Finset.card_le_two
  rw [h, finrank_top] at h1
  simp at h1
  omega

theorem xphi_of_x3 (K : Type) [Field K] [Finite K] (h4 : 4 ≤ Nat.card K) {N : ℕ} (hN : 3 ≤ N)
    (A : Matrix (Fin N) (Fin N) K) (hA : GoodMat A) (ρ κ : Fin N → K) (x : Fin N → K)
    (hx : LinearIndependent K ![x, (A - 1) *ᵥ x, (A - 1) *ᵥ ((A - 1) *ᵥ x)])
    (hρ : ρ ⬝ᵥ x ≠ 0) (hκ : ∀ a : K, κ ≠ a • ((A - 1) *ᵥ x)) : XPhiData A ρ κ := by
  classical
  set T : Matrix (Fin N) (Fin N) K := A - 1 with hT
  have hAT : ∀ v, A *ᵥ v = v + T *ᵥ v := by
    intro v; rw [hT, Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  set c : Fin N → K := T *ᵥ x with hc
  set Tc : Fin N → K := T *ᵥ c with hTc
  have hind3 : ∀ a b e : K, a • x + b • c + e • Tc = 0 → a = 0 ∧ b = 0 ∧ e = 0 := by
    intro a b e h
    have := Fintype.linearIndependent_iff.1 hx ![a, b, e] (by
      simpa [Fin.sum_univ_three] using h)
    exact ⟨this 0, this 1, this 2⟩
  set ν : Fin N → K := A *ᵥ x with hν
  have hνx : ν = x + c := hAT x
  let Tl : (Fin N → K) →ₗ[K] (Fin N → K) := T.mulVecLin
  let P : Submodule K (Fin N → K) := Submodule.span K {Tc, ν}
  let R : Submodule K (Fin N → K) := LinearMap.range Tl
  haveI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let B : Fin 4 → Submodule K (Fin N → K) :=
    ![P.comap Tl, Submodule.span K {x, c}, Submodule.span K {κ, c}, if R = ⊤ then ⊥ else R]
  have hB : ∀ i, B i ≠ ⊤ := by
    intro i
    fin_cases i
    · intro h
      have h' : P.comap Tl = ⊤ := h
      have hxm : x ∈ P.comap Tl := by rw [h']; trivial
      rw [Submodule.mem_comap] at hxm
      have hcP : c ∈ P := hxm
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hcP
      have := hind3 b (b - 1) a (by rw [hνx] at hab; rw [← sub_eq_zero] at hab; rw [← hab]; module)
      have h1 : b - 1 = 0 := this.2.1
      have h0 : b = 0 := this.1
      rw [h0] at h1; simp at h1
    · exact finrank_span_pair_lt hN x c
    · exact finrank_span_pair_lt hN κ c
    · show (if R = ⊤ then ⊥ else R) ≠ ⊤
      split_ifs with h
      · exact bot_ne_top
      · exact h
  obtain ⟨w2, hw2⟩ := exists_not_mem_iUnion (K := K) (V := Fin N → K) (ι := Fin 4) (by simpa using h4) B hB
  have hw2a : w2 ∉ P.comap Tl := hw2 0
  have hw2b : w2 ∉ Submodule.span K {x, c} := hw2 1
  have hw2c : w2 ∉ Submodule.span K {κ, c} := hw2 2
  have hw2d : w2 ∉ (if R = ⊤ then ⊥ else R) := hw2 3
  have hTw2 : T *ᵥ w2 ∉ P := hw2a
  set U : Submodule K (Fin N → K) := Submodule.span K {c, w2} with hU
  have hcU : c ∈ U := Submodule.subset_span (by simp)
  have hw2U : w2 ∈ U := Submodule.subset_span (by simp)
  have hxU : x ∉ U := by
    intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab
      have := hind3 1 (-a) 0 (by rw [← hab]; simp)
      exact one_ne_zero this.1
    · apply hw2b
      refine Submodule.mem_span_pair.2 ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
      rw [← hab]
      simp only [smul_add, smul_smul, neg_smul, mul_comm b⁻¹ a]
      rw [inv_mul_cancel₀ hb]; module
  have hκU : κ ∉ U := by
    intro h
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h
    by_cases hb : b = 0
    · rw [hb, zero_smul, add_zero] at hab
      exact hκ a hab.symm
    · apply hw2c
      refine Submodule.mem_span_pair.2 ⟨b⁻¹, -(b⁻¹ * a), ?_⟩
      rw [← hab]
      simp only [smul_add, smul_smul, neg_smul, mul_comm b⁻¹ a]
      rw [inv_mul_cancel₀ hb]; module
  have hr2 : 2 ≤ Module.finrank K R := by
    have := hA.2
    simpa [Matrix.rank, R, Tl, hT] using this
  have hcR : c ∈ R := ⟨x, rfl⟩
  obtain ⟨r, hrR, hrU⟩ : ∃ r ∈ R, r ∉ U := by
    by_cases hR : R = ⊤
    · have hU' : U ≠ ⊤ := finrank_span_pair_lt hN c w2
      have : ∃ r, r ∉ U := by
        by_contra h; push Not at h; exact hU' (Submodule.eq_top_iff'.2 h)
      obtain ⟨r, hr⟩ := this
      exact ⟨r, by rw [hR]; trivial, hr⟩
    · have hw2R : w2 ∉ R := by
        have := hw2d; rwa [if_neg hR] at this
      by_contra hcon
      push Not at hcon
      have hsub : R ≤ Submodule.span K {c} := by
        intro r hr
        obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hcon r hr)
        by_cases hb : b = 0
        · rw [hb, zero_smul, add_zero] at hab
          exact Submodule.mem_span_singleton.2 ⟨a, hab⟩
        · exfalso
          apply hw2R
          have h1 : b • w2 = r - a • c := by rw [← hab]; abel
          have h2 : w2 = b⁻¹ • (r - a • c) := by rw [← h1, smul_smul, inv_mul_cancel₀ hb, one_smul]
          rw [h2]
          exact R.smul_mem _ (R.sub_mem hr (R.smul_mem _ hcR))
      have := Submodule.finrank_mono hsub
      have h1 : Module.finrank K (Submodule.span K {c}) ≤ 1 := by
        have := finrank_span_finset_le_card (R := K) ({c} : Finset (Fin N → K))
        rw [Set.finrank, Finset.coe_singleton, Finset.card_singleton] at this
        exact this
      omega
  obtain ⟨φ, hφU, hφx, hφκ, hφr⟩ := exists_functional U x κ r hxU hκU hrU (by omega)
  have hφc : φ c = 0 := hφU c hcU
  have hφw2 : φ w2 = 0 := hφU w2 hw2U
  have hφν : φ ν = 1 := by rw [hνx, map_add, hφx, hφc]; simp
  refine ⟨x, φ, c, w2, c, hφx, hφν, ?_, ?_, hρ, hφκ, hφc, hφw2, hφc, ?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have := hind3 (s + t) t 0 (by
      have h : s • x + t • ν = 0 := hst
      rw [hνx] at h; rw [← h]; module)
    obtain ⟨h1, h2, -⟩ := this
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
    have hg' : g 0 • (A *ᵥ c - c) + g 1 • (A *ᵥ w2 - w2) + g 2 • ν = 0 := by
      simpa [Fin.sum_univ_three] using hg
    have e1 : A *ᵥ c - c = Tc := by rw [hAT]; abel
    have e2 : A *ᵥ w2 - w2 = T *ᵥ w2 := by rw [hAT]; abel
    rw [e1, e2] at hg'
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hTw2
      refine Submodule.mem_span_pair.2 ⟨-(g 1)⁻¹ * g 0, -(g 1)⁻¹ * g 2, ?_⟩
      have h3 : g 1 • (T *ᵥ w2) = -(g 0 • Tc + g 2 • ν) := by
        rw [eq_neg_iff_add_eq_zero]; rw [← hg']; abel
      calc (-(g 1)⁻¹ * g 0) • Tc + (-(g 1)⁻¹ * g 2) • ν
          = (g 1)⁻¹ • (-(g 0 • Tc + g 2 • ν)) := by module
        _ = (g 1)⁻¹ • (g 1 • (T *ᵥ w2)) := by rw [h3]
        _ = T *ᵥ w2 := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hg1, zero_smul, add_zero, hνx] at hg'
    have := hind3 (g 2) (g 2) (g 0) (by rw [← hg']; module)
    intro i; fin_cases i
    · exact this.2.2
    · exact hg1
    · exact this.1
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have e : A *ᵥ c = c + Tc := hAT c
    have hAx : A *ᵥ x = x + c := hνx
    obtain ⟨p, hp⟩ : ∃ p, p = φ (A *ᵥ c) := ⟨_, rfl⟩
    have hst' : s • c + t • (A *ᵥ c - p • (A *ᵥ x)) = 0 := by rw [hp]; exact hst
    rw [e, hAx] at hst'
    have := hind3 (-(t * p)) (s + t - t * p) t (by rw [← hst']; module)
    obtain ⟨-, h2, h3⟩ := this
    refine ⟨?_, h3⟩
    rw [h3] at h2; simpa using h2

end CFSG.LeanEval.Ore
