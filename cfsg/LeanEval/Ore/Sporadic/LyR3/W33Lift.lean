module

public import CFSG.Sporadic.Recognition.LyonsAS44Facts
public import CFSG.Sporadic.Recognition.LyonsLocalCentralizerA3

/-!
# Ly: order-3 elements of `C(x₁)/⟨x₁⟩` lift to elements of order 3
-/

public section

namespace CFSG.LeanEval.Ore.LyR3

open Equiv Equiv.Perm Subgroup CFSG.Sporadic.Recognition.LyonsSims CFSG.Sporadic.Recognition.McLAS

theorem exists_order3_lift {G : Type} [Group G] [Finite G] {t : G}
    {ρ : ↥(centralizer ({t} : Set G)) →* Perm (Fin 11)}
    {x₁ x₂ x₃ : ↥(centralizer ({t} : Set G))} (hnrm : nrmCheck = true) (D : LyData G t ρ)
    (S : LyStd ρ x₁ x₂ x₃) (u : CentQuot (x₁ : G)) (hu : orderOf u = 3) :
    ∃ w : ↥(centralizer ({(x₁ : G)} : Set G)), orderOf w = 3 ∧
      IsConj (QuotientGroup.mk w : CentQuot (x₁ : G)) u := by
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨R, T, A, Y, F⟩ := D.exists_lyAFacts hnrm S
  have h2 : D.x₂M S ^ 3 = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val S.pow₂
    simpa [LyData.x₂M] using this
  have h3 : D.x₃M S ^ 3 = 1 := by
    apply Subtype.ext
    have := congrArg Subtype.val S.pow₃
    simpa [LyData.x₃M] using this
  rcases F.classes u hu with h | h
  · refine ⟨D.x₂M S, ?_, h.symm⟩
    refine orderOf_eq_prime h2 fun h1 => ?_
    have := D.orderOf_x₂Q S
    rw [LyData.x₂Q, h1] at this
    simp at this
  · have hc : D.x₂M S * D.x₃M S = D.x₃M S * D.x₂M S := by
      apply Subtype.ext
      exact (D.comm₃₂ S).symm
    refine ⟨D.x₂M S * D.x₃M S, ?_, ?_⟩
    · refine orderOf_eq_prime ?_ fun h1 => ?_
      · rw [Commute.mul_pow hc, h2, h3, one_mul]
      · apply D.x₃Q_notMem_zpowers S
        have : (QuotientGroup.mk (D.x₂M S * D.x₃M S) : CentQuot (x₁ : G)) = 1 := by rw [h1]; rfl
        rw [QuotientGroup.mk_mul] at this
        change D.x₂Q S * D.x₃Q S = 1 at this
        have : D.x₃Q S = (D.x₂Q S)⁻¹ := eq_inv_of_mul_eq_one_right this
        rw [this]
        exact Subgroup.inv_mem _ (mem_zpowers _)
    · rw [QuotientGroup.mk_mul]
      exact h.symm

end CFSG.LeanEval.Ore.LyR3
