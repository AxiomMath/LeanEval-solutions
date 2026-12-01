module

public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNegAux
public import LeanEval.Ore.Lie.PSp.SiegelRepair.CNeg3.Main

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix PSpTorus

variable {n : ℕ} {K : Type} [Field K]

/-- (i) C is not of the form l c cᵀ (so rank C ≥ 2): single up(B₀) move works. -/
theorem neg3_Rk2 (hn : n = 3) [Finite K] (g : GL (Fin n ⊕ Fin n) K)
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
    (hrk : ∀ (c : Fin n → K) (l : K), C ≠ l • vecMulVec c c) : SiegelCell n K g := by
  subst hn
  refine CNeg3.front g hg k0 C B A hform hCs hdet hq hA u v huv ?_
  intro i R hR hRe hvR
  by_contra hno
  push_neg at hno
  obtain ⟨c, l, hcl⟩ := CNeg3.rank1_of_zero hR i hno
  exact hrk c l hcl

end CFSG.LeanEval.Ore
