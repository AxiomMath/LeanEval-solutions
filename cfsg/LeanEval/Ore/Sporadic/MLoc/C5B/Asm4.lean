module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm3
public import CFSG.LocalAnalysis.ZStar

/-!
# C(5B), assembly IV: the abstract upper bound `|G| ≤ 5^6·|C_G(w)|`
-/

public section

namespace CFSG.LeanEval.Ore.M.C5B

variable {G : Type*} [Group G]

/-- If `w`-fixed points of `N` lie in `Zs` and `|C(x)| ≤ 25 · |C(w) ∩ C(x)|`, then `|N ∩ C(x)| ≤ 25 · |Zs|`. -/
theorem card_NC_le [Finite G] (N Zs : Subgroup G) (w x : G)
    (hZs : ∀ n ∈ N, w * n = n * w → n ∈ Zs)
    (hD : Nat.card (Subgroup.centralizer ({x} : Set G)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓ Subgroup.centralizer ({x} : Set G))) :
    Nat.card ↥(N ⊓ Subgroup.centralizer ({x} : Set G)) ≤ 25 * Nat.card Zs := by
  have h := card_mul_le_of_inf_le (N ⊓ Subgroup.centralizer ({x} : Set G))
    (Subgroup.centralizer ({w} : Set G) ⊓ Subgroup.centralizer ({x} : Set G))
    (Subgroup.centralizer ({x} : Set G)) Zs inf_le_right inf_le_right (by
      intro z hz
      exact hZs z hz.1.1 (Subgroup.mem_centralizer_singleton_iff.1 (show z ∈ Subgroup.centralizer ({w} : Set G) from hz.2.1)).symm)
  have hpos : 0 < Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓
      Subgroup.centralizer ({x} : Set G)) := Nat.card_pos
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc Nat.card ↥(N ⊓ Subgroup.centralizer ({x} : Set G)) *
        Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓ Subgroup.centralizer ({x} : Set G))
      ≤ Nat.card ↥(Subgroup.centralizer ({x} : Set G)) * Nat.card Zs := h
    _ ≤ (25 * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓
          Subgroup.centralizer ({x} : Set G))) * Nat.card Zs := Nat.mul_le_mul_right _ hD
    _ = 25 * Nat.card Zs * Nat.card ↥(Subgroup.centralizer ({w} : Set G) ⊓
          Subgroup.centralizer ({x} : Set G)) := by ring

/-- If every `φ`-fixed element of `N` commutes with `x`, then `|Fix φ| ≤ |N ∩ C(x)|`. -/
theorem card_fixAut_le_NC [Finite G] (N : Subgroup G) (φ : ↥N ≃* ↥N) (x : G)
    (h : ∀ y : ↥N, φ y = y → x * (y : G) = (y : G) * x) :
    Nat.card ↥(fixAut φ) ≤ Nat.card ↥(N ⊓ Subgroup.centralizer ({x} : Set G)) := by
  refine Nat.card_le_card_of_injective
    (fun y => (⟨(y.1 : G), y.1.2, Subgroup.mem_centralizer_singleton_iff.2
      (h y.1 (mem_fixAut.1 y.2)).symm⟩ : ↥(N ⊓ Subgroup.centralizer ({x} : Set G)))) ?_
  intro y y' hyy
  have := congrArg (fun z : ↥(N ⊓ Subgroup.centralizer ({x} : Set G)) => (z : G)) hyy
  exact Subtype.ext (Subtype.ext this)

end CFSG.LeanEval.Ore.M.C5B
