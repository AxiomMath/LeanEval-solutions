module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Frame
public import LeanEval.Ore.Sporadic.Fi24D.Main
public import LeanEval.Ore.Sporadic.Fi24D.CentEq

/-!
# Good3A: CENT=ORD classes (leaf, `BLUEPRINT-Good3A.md`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D

/-- **CENT=ORD**: if the centraliser of `rep i` in `J` has odd order equal to the order of `rep i`
then no involution commutes with any lift. -/
theorem coset_of_cent_eq_order (i : Fin 108) (hodd : Odd (cenT i)) (h : cenT i = orderOf (rep i)) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  have hG := CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  obtain ⟨y, hy⟩ := yJ_surjective (rep i)
  refine ⟨⟨y, by rw [hy], ?_⟩⟩
  intro k _
  by_cases hz : zetaM hG ∈ Subgroup.zpowers (yMc hG y * zetaM hG ^ k)
  swap
  · exact Or.inr (Or.inr hz)
  right; left
  rintro ⟨hn, -⟩
  obtain ⟨w, hw2, hw⟩ : ∃ w : MGriess, orderOf w = 2 ∧ w * (yMc hG y * zetaM hG ^ k) =
      (yMc hG y * zetaM hG ^ k) * w := by
    by_contra hcon
    exact hn (fun w h2 hcm => hcon ⟨w, h2, hcm⟩)
  -- w commutes with ζ
  have hwz : w * zetaM hG = zetaM hG * w := by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hz
    rw [← hm]
    exact ((Commute.zpow_right (show Commute w _ from hw) m)).eq
  have hwr : w ∈ (yMc hG).range := by
    rw [← hc]; exact Subgroup.mem_centralizer_singleton_iff.2 hwz
  set x : ↥(yMc hG).range := ⟨w, hwr⟩ with hx
  set ζ' : ↥(yMc hG).range := ⟨zetaM hG, hzr⟩ with hζ'
  set a : ↥(yMc hG).range := (yMc hG).rangeRestrict y * ζ' ^ k with ha
  have hz1 : coverHom (yMc hG) yJ h ζ' = 1 := (hker _).2 (Subgroup.mem_zpowers _)
  have hθ : coverHom (yMc hG) yJ h a = rep i := by
    rw [ha, map_mul, map_pow, hz1, one_pow, mul_one, coverHom_rangeRestrict, hy]
  have hcoe : (a : MGriess) = yMc hG y * zetaM hG ^ k := rfl
  have hxa : x * a = a * x := Subtype.ext (by
    show w * (a : MGriess) = (a : MGriess) * w
    rw [hcoe]; exact hw)
  have hxsq : x ^ 2 = 1 := Subtype.ext (by
    show w ^ 2 = 1
    rw [← hw2]; exact pow_orderOf_eq_one w)
  have hx1 : coverHom (yMc hG) yJ h x ≠ 1 := by
    intro h1
    have hm := (hker _).1 h1
    have hw' : w ∈ Subgroup.zpowers (zetaM hG) := hm
    have := orderOf_dvd_of_pow_eq_one (show w ^ 3 = 1 by
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hw'
      rw [← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      have : zetaM hG ^ ((3 : ℕ) : ℤ) = 1 := by
        rw [zpow_natCast, ← hζ3]; exact pow_orderOf_eq_one _
      rw [this, one_zpow])
    rw [hw2] at this
    omega
  set j := coverHom (yMc hG) yJ h x with hj
  have hj2 : orderOf j = 2 := by
    apply orderOf_eq_prime
    · rw [hj, ← map_pow, hxsq, map_one]
    · exact hx1
  have hjc : j ∈ Subgroup.centralizer ({rep i} : Set CFSG.Sporadic.Fi24.J) := by
    rw [Subgroup.mem_centralizer_singleton_iff, ← hθ, hj, ← map_mul, ← map_mul, hxa]
  have hdvd : orderOf (⟨j, hjc⟩ : Subgroup.centralizer ({rep i} : Set CFSG.Sporadic.Fi24.J)) ∣
      Nat.card (Subgroup.centralizer ({rep i} : Set CFSG.Sporadic.Fi24.J)) := orderOf_dvd_natCard _
  rw [Fi24D.cent_eq, Subgroup.orderOf_mk, hj2] at hdvd
  exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)

end CFSG.LeanEval.Ore.M
