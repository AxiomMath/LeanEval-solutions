module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.Cases2

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- `A = c • 1` with `A = L U` unitriangular forces `c = 1` -/
lemma scalar_LU_eq_one (hn : 0 < n) {L U : Matrix (Fin n) (Fin n) K} (c : K)
    (hLt : L.BlockTriangular OrderDual.toDual) (hLd : ∀ i, L i i = 1)
    (hUt : U.BlockTriangular id) (hUd : ∀ i, U i i = 1) (h : L * U = c • 1) : c = 1 := by
  have h0 := congrFun₂ h ⟨0, hn⟩ ⟨0, hn⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (⟨0, hn⟩ : Fin n)] at h0
  · simpa [hLd, hUd] using h0.symm
  · intro k _ hk
    have hk' : (0 : ℕ) < k.val := by
      rcases Nat.eq_zero_or_pos k.val with h | h
      · exact absurd (Fin.ext h) hk
      · exact h
    have : L ⟨0, hn⟩ k = 0 := hLt (show OrderDual.toDual k < OrderDual.toDual (⟨0, hn⟩ : Fin n) from by
      simp only [OrderDual.toDual_lt_toDual, Fin.lt_def]; exact hk')
    rw [this, zero_mul]
  · simp

/-- Case `B = C = 0`: `g` is the Levi element `Lev(A)`, `A = L·U` bad (`A = 1` impossible as `g` non-central); needs a combined move. -/
theorem repair_BC0 (hn : 3 ≤ n) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h2 : Nat.card K = 2 → ¬ ∃ u v : Fin n ⊕ Fin n → K,
      vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K) (hD : SiegelData g C B A)
    (hbad : ¬ SiegelServable n K (A : Matrix (Fin n) (Fin n) K)) (hC : C = 0) (hB : B = 0): SiegelCell n K g := by
  obtain ⟨-, -, hdet, ⟨L, U, hLt, hLd, hUt, hUd, hA⟩, k0, hk⟩ := hD
  subst hC hB
  have hk0 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
      ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = levM (A : Matrix (Fin n) (Fin n) K) := by
    rw [hk, coe_spLev_eq]
    simp [spLow, spUp, Matrix.fromBlocks_one]
  by_cases hsc : ∃ c : K, (A : Matrix (Fin n) (Fin n) K) = c • 1
  · exfalso
    obtain ⟨c, hc⟩ := hsc
    have hc1 : c = 1 := scalar_LU_eq_one (by omega) c hLt hLd hUt hUd (by rw [← hA, hc])
    have h1 : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K)) = 1 := by
      apply Units.ext
      rw [hk0, hc, hc1, one_smul, levM_one]; rfl
    have hg1 : g = 1 := by
      have := mul_inv_eq_one.1 h1
      simpa using this
    exact hgZ (hg1 ▸ one_mem _)
  · have key : (∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) - 1) ∨
        (Nat.card K = 3 ∧ ∃ u v : Fin n → K, vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1) := by
      by_contra hno
      push Not at hno
      exact hbad ⟨fun c hc => hsc ⟨c, hc⟩, fun _ ⟨u, v, h⟩ => hno.1 u v h,
        fun h3 ⟨u, v, h⟩ => hno.2 h3 u v h⟩
    rcases key with ⟨u, v, h⟩ | ⟨h3, u, v, h⟩
    · have hA1 : (A : Matrix (Fin n) (Fin n) K) = (1 : K) • 1 + vecMulVec u v := by
        rw [one_smul, h]; abel
      have hu : u ≠ 0 := by
        rintro rfl; apply hsc; refine ⟨1, ?_⟩; rw [hA1]; simp
      have hv : v ≠ 0 := by
        rintro rfl; apply hsc; refine ⟨1, ?_⟩; rw [hA1]; simp
      have hc : v ⬝ᵥ u = 0 := by
        have := det_one_add_vecMulVec' u v
        rw [← one_smul K (1 : Matrix (Fin n) (Fin n) K), ← hA1, hdet] at this
        linear_combination -this
      exact case_n1 hn (s := 1) (by simp) hu hv hc hA1 hdet g k0 hk0
    · have hA2 : (A : Matrix (Fin n) (Fin n) K) = (-1 : K) • 1 + vecMulVec u v := by
        rw [neg_one_smul, h]; abel
      have hu : u ≠ 0 := by
        rintro rfl; apply hsc; refine ⟨-1, ?_⟩; rw [hA2]; simp
      have hv : v ≠ 0 := by
        rintro rfl; apply hsc; refine ⟨-1, ?_⟩; rw [hA2]; simp
      by_cases hc0 : v ⬝ᵥ u = 0
      · exact case_n1 hn (s := -1) (by simp) hu hv hc0 hA2 hdet g k0 hk0
      · have hc1 : v ⬝ᵥ u ≠ 1 := by
          intro hc1
          have hAu : (A : Matrix (Fin n) (Fin n) K) *ᵥ u = 0 := by
            rw [hA2, add_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, hc1]
            simp
          have := (Matrix.exists_mulVec_eq_zero_iff (M := (A : Matrix (Fin n) (Fin n) K))).1
            ⟨u, hu, hAu⟩
          rw [hdet] at this
          exact one_ne_zero this
        have hc2 : v ⬝ᵥ u = 2 := by
          have : Fintype K := Fintype.ofFinite K
          have hp := FiniteField.pow_card (v ⬝ᵥ u)
          rw [← Nat.card_eq_fintype_card, h3] at hp
          have h3z := three_eq_zero_psp (K := K) h3
          have hm : (v ⬝ᵥ u) * ((v ⬝ᵥ u - 1) * (v ⬝ᵥ u + 1)) = 0 := by linear_combination hp
          rcases mul_eq_zero.1 hm with h0 | hm
          · exact absurd h0 hc0
          · rcases mul_eq_zero.1 hm with h1 | h1
            · exact absurd (sub_eq_zero.1 h1) hc1
            · linear_combination h1 - h3z
        exact case_n2 hn h3 hu hv hc2 hA2 hdet g k0 hk0

end CFSG.LeanEval.Ore
