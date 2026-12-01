module

public import LeanEval.Ore.Sporadic.B.C23.Co2Side
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BFiveAFix

/-!
# B, 23: 2-subgroups of `C_B(xB) ∩ C_B(y)` for `y` of order 23 have order at most 2
-/

public section

namespace CFSG.LeanEval.Ore.B23

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance CFSG.Blueprint.NativeSporadic

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem orderOf_fiveHom_23 {y : B} (hy : orderOf y = 23)
    (hyx : y ∈ Subgroup.centralizer ({xB} : Set B)) : orderOf (fiveHom ⟨y, hyx⟩) = 23 := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  have hy' : orderOf (⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B))) = 23 := by
    rw [Subgroup.orderOf_mk, hy]
  refine orderOf_eq_prime ?_ ?_
  · rw [← map_pow, ← hy', pow_orderOf_eq_one, map_one]
  · intro h1
    have hmem : (⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B))) ∈ fiveHom.ker := h1
    have hd : orderOf (⟨⟨y, hyx⟩, hmem⟩ : ↥fiveHom.ker) ∣ Nat.card fiveHom.ker :=
      orderOf_dvd_natCard _
    rw [Subgroup.orderOf_mk, hy', card_ker_fiveHom] at hd
    norm_num at hd

theorem card_two_group_le_two {y : B} (hy : orderOf y = 23)
    (hyx : y ∈ Subgroup.centralizer ({xB} : Set B)) (Q : Subgroup B)
    (hQx : Q ≤ Subgroup.centralizer ({xB} : Set B)) (hQy : Q ≤ Subgroup.centralizer ({y} : Set B))
    (hQ : ∀ q ∈ Q, q ^ 4 = 1) : Nat.card Q ≤ 2 := by
  haveI : Finite B := CFSG.Monster.B.Pinned.finite_B
  have hord := orderOf_fiveHom_23 hy hyx
  have hrank := B23.rank_co2_order23 hord
  have key : ∀ q : Q, (⟨(q : B), hQx q.2⟩ : ↥(Subgroup.centralizer ({xB} : Set B))) ∈
      fiveHom.ker ⊓ Subgroup.centralizer {(⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B)))} := by
    intro q
    have hc : (⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B))) * ⟨(q : B), hQx q.2⟩ =
        ⟨(q : B), hQx q.2⟩ * ⟨y, hyx⟩ :=
      Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (hQy q.2)).symm
    refine ⟨?_, Subgroup.mem_centralizer_singleton_iff.2 hc.symm⟩
    show fiveHom _ = 1
    refine B23.co2_two_elt hord (m := 2) ?_ ?_
    · rw [← map_mul, ← map_mul, ← hc]
    · rw [← map_pow, show (2 : ℕ) ^ 2 = 4 by norm_num]
      have : (⟨(q : B), hQx q.2⟩ : ↥(Subgroup.centralizer ({xB} : Set B))) ^ 4 = 1 :=
        Subtype.ext (hQ q q.2)
      rw [this, map_one]
  have h1 := Nat.card_le_card_of_injective
    (fun q : Q => (⟨⟨(q : B), hQx q.2⟩, key q⟩ : ↥(fiveHom.ker ⊓ Subgroup.centralizer
      {(⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B)))}))) (by
        intro a b hab
        apply Subtype.ext
        have h1 := congrArg Subtype.val hab
        have h2 := congrArg Subtype.val h1
        simpa using h2)
  have h2 := card_ker_inf_centralizer_le (⟨y, hyx⟩ : ↥(Subgroup.centralizer ({xB} : Set B)))
  have h3 : ((fiveHom ⟨y, hyx⟩).val.val - 1 : Matrix (Fin 22) (Fin 22) (ZMod 2)).rank = 22 := hrank
  rw [h3] at h2
  simpa using h1.trans h2

end CFSG.LeanEval.Ore.B23
