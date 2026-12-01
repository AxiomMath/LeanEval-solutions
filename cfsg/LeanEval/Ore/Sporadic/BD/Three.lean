module

public import LeanEval.Ore.Sporadic.BD.Defs
public import LeanEval.Ore.Sporadic.Local.L2
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Fuse
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23Census
public import CFSG.HardMathSupport.Solomon.Coordinator.B3B.BRank0
public import CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocalThreeB

/-!
# Baby Monster, `p = 3`: the two classes of the corpus representatives (piece D3)

No rank certificate is needed.  Corpus facts: `phiB (t3 0) ~ phiB (t3 2)` and `phiB (t3 1) ~ phiB (t3 3)`
(`bThreeRc_holds`, `bThreeRd_holds`); `phiB (t3 0)` is inverted by a `BabyInv 0` involution
(`phiB_t3_zero_inverted`), and every such order-3 element has `|C| ≤ 387370509926400 = |3 × Fi22:2|`
(`tabBThreeACard_thm`): **3A = class of `t3 0`**; `3^13 ∣ |C(phiB (t3 1))|`
(`three_pow_dvd_card_centralizer_phiB_t3_one`): **3B = class of `t3 1`** (zJ).

`hodd_3` reduces to the two statements `OddAt (phiB (t3 0))` (P3A) and `OddAt (phiB (t3 1))` (P3B)
(`hodd_three_of_two`).
-/

public section

namespace CFSG.LeanEval.Ore.BD

open CFSG.Blueprint.NativeSporadic
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BThreeFi23

/-- the covering statement at the single root `t` (the body of `HOdd 3`) -/
@[expose] def OddAt (t : B) : Prop :=
  ∀ g ∈ Subgroup.centralizer ({t} : Set B), t ∈ Subgroup.zpowers g →
    (∀ q, q.Prime → q ≠ 2 → q < 3 → ¬ q ∣ orderOf g) → g ∈ commutatorSet B

/-- The predicate `OddAt` is invariant under conjugation. -/
theorem oddAt_of_isConj {a b : B} (h : IsConj a b) (ha : OddAt a) : OddAt b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  intro g hg hbg hq
  have hcg : c⁻¹ * g * c ∈ Subgroup.centralizer ({a} : Set B) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hg' := Subgroup.mem_centralizer_singleton_iff.1 hg
    have : (c * a * c⁻¹) * g = g * (c * a * c⁻¹) := by rw [hc]; exact hg'.symm
    calc c⁻¹ * g * c * a = c⁻¹ * (g * (c * a * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * a * c⁻¹) * g) * c := by rw [this]
      _ = a * (c⁻¹ * g * c) := by group
  have haz : a ∈ Subgroup.zpowers (c⁻¹ * g * c) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hbg
    refine Subgroup.mem_zpowers_iff.2 ⟨k, ?_⟩
    have : (c⁻¹ * g * c) ^ k = c⁻¹ * g ^ k * c := by
      have h := conj_zpow (a := c⁻¹) (b := g) (i := k)
      rwa [inv_inv] at h
    rw [this, hk, ← hc]; group
  have hord : orderOf (c⁻¹ * g * c) = orderOf g := by
    have := MulEquiv.orderOf_eq (MulAut.conj c⁻¹) g
    simpa [MulAut.conj_apply] using this
  have := ha _ hcg haz (by rw [hord]; exact hq)
  have h2 := CFSG.LeanEval.Ore.Sporadic.Local.conj_mem_commutatorSet (g := c) this
  simpa [mul_assoc] using h2

/-- If `OddAt` holds at the two class representatives `φ(t3 0)` and `φ(t3 1)`, then it holds at
every element of order 3 in the range of the `t3` representatives. -/
theorem hodd_three_of_two (h0 : OddAt (phiB (t3 0))) (h1 : OddAt (phiB (t3 1))) :
    ∀ t ∈ Set.range (fun i => phiB (t3 i)), orderOf t = 3 → OddAt t := by
  rintro t ⟨i, rfl⟩ -
  fin_cases i
  · exact h0
  · exact h1
  · exact oddAt_of_isConj (bThreeRc_holds.symm) h0
  · exact oddAt_of_isConj (bThreeRd_holds.symm) h1

/-- rank of `t - 1` on the 4370-dimensional module (corpus `rk`): `3A ↔ 2862`, `3B ↔ 2916` -/
theorem rk_t3_zero : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 0)) = 2862 :=
  CFSG.HardMathSupport.Solomon.Coordinator.B3B.rk_phiB_t3_zero

/-- The value of `rk` at `φ(t3 1)` is 2916. -/
theorem rk_t3_one : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 1)) = 2916 :=
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk_phiB_t3_one.1

/-- The value of `rk` at `φ(t3 2)` is 2862. -/
theorem rk_t3_two : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 2)) = 2862 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 bThreeRc_holds
  rw [← CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk_conj c, hc, rk_t3_zero]

/-- The value of `rk` at `φ(t3 3)` is 2916. -/
theorem rk_t3_three : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 3)) = 2916 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 bThreeRd_holds
  rw [← CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk_conj c, hc, rk_t3_one]

/-- 3A and 3B are distinct classes -/
theorem not_isConj_t3_zero_one : ¬ IsConj (phiB (t3 0)) (phiB (t3 1)) := fun h => by
  have e := CFSG.Monster.Existence.rank_sub_one_of_isConj h
  have h1 : CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 0)) =
      CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSevenLocal.rk (phiB (t3 1)) := e
  rw [rk_t3_zero, rk_t3_one] at h1
  omega

end CFSG.LeanEval.Ore.BD
