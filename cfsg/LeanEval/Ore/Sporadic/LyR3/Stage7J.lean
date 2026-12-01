module

public import LeanEval.Ore.Sporadic.LyR3.Stage7Core
public import LeanEval.Ore.Sporadic.LyR3.Stage7McL
public import LeanEval.Ore.Sporadic.LyR3.LyonsData
public import LeanEval.Ore.Sporadic.LyR3.Ly21
public import LeanEval.Ore.Sporadic.Local.Cover
public import CFSG.RankThree.PartOne.KS.LyFiveCore

/-!
# Stage 7 for `J`

`t₇ = (aStar 3)³`.  Inputs: `hcl`, the classification of elements of order 3 (3A = `x₁`, 3B = `x₁x₂`).
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive Subgroup

theorem card_J' : Nat.card J = 51765179004000000 := by
  rw [← Nat.card_congr (lyEquivJ : CFSG.Blueprint.NativeSporadic.Ly ≃* J).toEquiv]
  exact CFSG.Sporadic.Ly.card_Ly

theorem card_CQ_x1J : Nat.card (CQ x1J) = 898128000 := by
  obtain ⟨e⟩ := lyons_spec.2.2.1
  have := Nat.card_congr (@MulEquiv.toEquiv (CQ x1J) CFSG.Blueprint.NativeSporadic.McL _ _ e)
  rw [CFSG.Sporadic.McL.card_McL] at this
  exact this

theorem stage7_J
    (hcl : ∀ s : J, orderOf s = 3 → IsConj x1J s ∨ IsConj (x1J * x2J) s)
    (g : J) (ht : (Kit.wd [4]) ^ 3 ∈ zpowers g) (hodd : Odd (orderOf g))
    (hpr : ∀ q : ℕ, q.Prime → 7 < q → ¬ q ∣ orderOf g) : g ∈ commutatorSet J := by
  have hq3 : ∀ q : CQ x1J, orderOf q = 7 →
      ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ x1J))) := by
    obtain ⟨e⟩ := lyons_spec.2.2.1
    exact @no3_of_equiv (CQ x1J) CFSG.Blueprint.NativeSporadic.McL inferInstance inferInstance e 7 mcl_no3
  obtain ⟨d, hd⟩ := stage7_core (G := J) x1J (Kit.wd [4]) lyons_spec.1 Kit.order_g21
    (by rw [card_J']; norm_num)
    (fun w hw => by
      rcases lyFive_card_centralizer hw with h | h <;> rw [h] <;> norm_num)
    (fun s hs => by
      rcases hcl s hs with h | h
      · exact Or.inl h
      · right
        obtain ⟨c, hc⟩ := isConj_iff.1 h
        rw [← hc, card_cent_conj]
        exact not_seven_dvd_card_3B)
    (by rw [card_CQ_x1J]; norm_num) (by rw [card_CQ_x1J]; norm_num) hq3 g ht hodd hpr
  exact mem_commutatorSet_of_conj d (Kit.zpowers_g21_comm _ hd)

end CFSG.LeanEval.Ore.LyR3
