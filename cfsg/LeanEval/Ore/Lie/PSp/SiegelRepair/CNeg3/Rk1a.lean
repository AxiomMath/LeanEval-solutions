module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Main

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- (ii) C = l c cᵀ with c ∦ v: single up(B₀) move works. -/
theorem neg3_Rk1a (hn : n = 3) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedSp n K) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K)
    (h3 : Nat.card K = 3 → n = 3 →
      (¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) - 1) ∧
      ¬ ∃ u v : Fin n ⊕ Fin n → K, vecMulVec u v = (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) + 1)
    (k0 : StatedSp n K) (C B : Matrix (Fin n) (Fin n) K) (A : GL (Fin n) K)
    (hform : ((((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K) * g *
        ((k0 : StatedSp n K) : GL (Fin n ⊕ Fin n) K)⁻¹ : GL (Fin n ⊕ Fin n) K) :
        Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = spLow C * spLev A * spUp B)
    (hCs : Cᵀ = C) (hBs : Bᵀ = B) (hdet : (A : Matrix (Fin n) (Fin n) K).det = 1) (hC : C ≠ 0)
    (hq : Nat.card K = 3) (hA : ∀ c : K, (A : Matrix (Fin n) (Fin n) K) ≠ c • 1)
    (u v : Fin n → K) (huv : vecMulVec u v = (A : Matrix (Fin n) (Fin n) K) + 1)
    (c : Fin n → K) (l : K) (hl : l ≠ 0) (hc : c ≠ 0) (hCc : C = l • vecMulVec c c) (hcv : ∀ α : K, c ≠ α • v) : SiegelCell n K g := by
  subst hn
  refine CNeg3.front g hg k0 C B A hform hCs hdet hq hA u v huv ?_
  intro i R hR hRe hvR
  by_contra hno
  push_neg at hno
  obtain ⟨h3, h2⟩ := three_zero_two_ne (K := K) hq
  have hC1 : Rᵀ * C * R = l • vecMulVec (Rᵀ *ᵥ c) (Rᵀ *ᵥ c) := by
    rw [hCc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
      Matrix.mulVec_transpose]
  have hz : ∀ r, r ≠ i → (Rᵀ *ᵥ c) r = 0 := by
    intro r hr
    have := hno r r (Or.inl hr)
    rw [hC1] at this
    simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at this
    have h' : l * ((Rᵀ *ᵥ c) r * (Rᵀ *ᵥ c) r) = 0 := by linear_combination this
    rcases mul_eq_zero.1 h' with h | h
    · exact absurd h hl
    · exact mul_self_eq_zero.1 h
  have hvv : Rᵀ *ᵥ v = (2 : K) • Pi.single i 1 := by rw [Matrix.mulVec_transpose]; exact hvR
  have hcc : Rᵀ *ᵥ c = (Rᵀ *ᵥ c) i • Pi.single i 1 := by
    ext r
    by_cases hr : r = i
    · subst hr; simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · simp [hz r hr, Pi.single_apply, hr]
  apply hcv ((Rᵀ *ᵥ c) i / 2)
  refine CNeg3.mulVec_injective_of_isUnit_det (CNeg3.isUnit_transpose hR) ?_
  rw [Matrix.mulVec_smul, hvv, smul_smul, div_mul_cancel₀ _ h2]
  exact hcc

end CFSG.LeanEval.Ore
