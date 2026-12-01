module

public import LeanEval.Ore.Sporadic.LyR3.Stage11Core
public import LeanEval.Ore.Sporadic.LyR3.Stage7J
public import LeanEval.Ore.Sporadic.LyR3.W33
public import LeanEval.Ore.Sporadic.LyR3.EvenMain
public import LeanEval.Ore.Sporadic.Ly77.Main
public import CFSG.Sporadic.Schreier.LyCentralizer

/-!
# Stage 11 for `J`

`t₁₁` from `Ly77`.  Inputs: `hcl` (classification of elements of order 3), `ly_no77`, `w33_of_class3`,
the McL class data (`mcl_no3_11`), and `heven_all` for the elements of order 11.
-/

public section

set_option maxRecDepth 100000
-- Expensive: kernel-checked `decide`/`rfl` evaluation of a large certificate (exceeds the default heartbeat limit).
set_option maxHeartbeats 2000000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.RankThree.PartOne.LyFive Subgroup

/-- every element of order 11 of `J` is a commutator: it is conjugate into `C(lyz) = 2.A₁₁` -/
theorem comm11_J : ∀ g : J, orderOf g = 11 → g ∈ commutatorSet J := by
  intro g hg
  obtain ⟨-, hcard⟩ := full_involution_centralizer
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have h11 : 11 ∣ Nat.card ↥(centralizer ({lyz} : Set J)) := by rw [hcard]; norm_num
  obtain ⟨s, hs⟩ := exists_prime_orderOf_dvd_card' (G := ↥(centralizer ({lyz} : Set J))) 11 h11
  have hs' : orderOf (s : J) = 11 := by rw [Subgroup.orderOf_coe]; exact hs
  obtain ⟨x, hx⟩ := exists_conj_zpowers_eq (G := J) (by norm_num : Nat.Prime 11)
    (by rw [card_J']; norm_num) (by rw [card_J']; norm_num) hs' hg
  have hmem : g ∈ zpowers (x * (s : J) * x⁻¹) := by rw [hx]; exact Subgroup.mem_zpowers g
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hmem
  rw [conj_zpow] at hj
  have hsj : (s : J) ^ j ∈ centralizer ({lyz} : Set J) :=
    (centralizer ({lyz} : Set J)).zpow_mem s.2 j
  rw [← hj]
  exact commutatorSet_conj_mem (CFSG.LeanEval.Ore.LyEven.heven_all _ hsj) x

theorem stage11_J
    (hcl : ∀ s : J, orderOf s = 3 → IsConj x1J s ∨ IsConj (x1J * x2J) s)
    (g : J) (ht : Ly77.t11 ∈ zpowers g) (hodd : Odd (orderOf g))
    (hpr : ∀ q : ℕ, q.Prime → 11 < q → ¬ q ∣ orderOf g) : g ∈ commutatorSet J := by
  have hq3 : ∀ q : CQ x1J, orderOf q = 11 →
      ¬ 3 ∣ Nat.card (centralizer ({q} : Set (CQ x1J))) := by
    obtain ⟨e⟩ := lyons_spec.2.2.1
    exact @no3_of_equiv (CQ x1J) CFSG.Blueprint.NativeSporadic.McL inferInstance inferInstance e 11
      mcl_no3_11
  exact stage11_core (G := J) x1J Ly77.t11 (commutatorSet J) lyons_spec.1 Ly77.order_t11
    (by rw [card_J']; norm_num)
    (fun w hw => by
      rcases lyFive_card_centralizer hw with h | h <;> rw [h] <;> norm_num)
    (fun u hu hc => Ly77.ly_no77 u Ly77.t11 hu Ly77.order_t11 hc.eq)
    (fun s hs => by
      rcases hcl s hs with h | h
      · exact Or.inl h
      · right
        obtain ⟨c, hc⟩ := isConj_iff.1 h
        rw [← hc, card_cent_conj]
        rcases lyons_spec.2.2.2 with h' | h' <;> rw [h'] <;> norm_num)
    hq3 comm11_J (w33_of_class3 hcl) g ht hodd hpr

end CFSG.LeanEval.Ore.LyR3
