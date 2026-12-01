module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Frame
public import LeanEval.Ore.Sporadic.MLoc.Good3A.Special
public import LeanEval.Ore.Sporadic.Fi24D.Main

/-!
# Good3A: the SPECIAL classes 13a (`rep 50`) and 26a (`rep 82`) — lifts in M-39a / 78a are commutators
(`Special.comm_39`, `Special.comm_78`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D

/-- Common part of `data_13a`/`data_26a`: a class `r` of order `o` prime to 3 whose `3o`-lifts are handled
by `hP`. -/
theorem liftDataCoset_special (r : CFSG.Sporadic.Fi24.J) (o : ℕ) (hr : orderOf r = o) (h3 : ¬ 3 ∣ o)
    (hP : ∀ g : Gmat, orderOf g = 3 * o → ¬ NoInvol g → (∀ c, c * g * c⁻¹ ∉ HmatG) →
      g ∈ commutatorSet Gmat) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 r) := by
  set hG := CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess with hGdef
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  obtain ⟨y, hy⟩ := yJ_surjective r
  refine ⟨⟨y, by rw [hy], ?_⟩⟩
  intro k _
  by_cases hmem : zetaM hG ∈ Subgroup.zpowers (yMc hG y * zetaM hG ^ k)
  swap
  · exact Or.inr (Or.inr hmem)
  by_cases hS : S3 (yMc hG y * zetaM hG ^ k)
  swap
  · exact Or.inr (Or.inl hS)
  left
  set g' := yMc hG y * zetaM hG ^ k with hg'
  set ζ' : ↥(yMc hG).range := ⟨zetaM hG, hzr⟩ with hζ'
  have hz1 : coverHom (yMc hG) yJ h ζ' = 1 := (hker _).2 (Subgroup.mem_zpowers _)
  set xK : ↥(yMc hG).range := (yMc hG).rangeRestrict y * ζ' ^ k with hxK
  have hxKc : (xK : MGriess) = g' := by simp [hxK, hζ', hg']
  have hθ : coverHom (yMc hG) yJ h xK = r := by
    rw [hxK, map_mul, map_pow, hz1, one_pow, mul_one, coverHom_rangeRestrict, hy]
  have hz3 : zetaM hG ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one _
  -- g'^o ∈ ⟨ζ⟩
  have hgo : g' ^ o ∈ Subgroup.zpowers (zetaM hG) := by
    have : ((xK ^ o : ↥(yMc hG).range) : MGriess) ∈ Subgroup.zpowers (zetaM hG) := by
      apply (hker _).1
      rw [map_pow, hθ, ← hr]; exact pow_orderOf_eq_one _
    rwa [Subgroup.coe_pow, hxKc] at this
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hgo
  have hg3o : g' ^ (3 * o) = 1 := by
    rw [mul_comm, pow_mul, ← hm, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp [← zpow_natCast, hz3]
  have hd1 : orderOf g' ∣ 3 * o := orderOf_dvd_of_pow_eq_one hg3o
  have hd3 : 3 ∣ orderOf g' := by
    rw [← hζ3]; exact orderOf_dvd_of_mem_zpowers hmem
  have hdo : o ∣ orderOf g' := by
    have : (r) ^ orderOf g' = 1 := by
      rw [← hθ, ← map_pow]
      have : xK ^ orderOf g' = 1 := by
        apply Subtype.ext
        rw [Subgroup.coe_pow, hxKc]; exact pow_orderOf_eq_one _
      rw [this, map_one]
    rw [← hr]; exact orderOf_dvd_of_pow_eq_one this
  have hcop : Nat.Coprime 3 o := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3
  have hord : orderOf g' = 3 * o :=
    Nat.dvd_antisymm hd1 (hcop.mul_dvd_of_dvd_of_dvd hd3 hdo)
  obtain ⟨hS1, hS2, -⟩ := hS
  have hni : ¬ NoInvol (eG g') := by
    intro hno
    apply hS1
    intro w hw hwc
    exact hno (eG w) (by rw [MulEquiv.orderOf_eq]; exact hw) (by
      have := congrArg eG hwc
      simpa [map_mul] using this)
  have hcomm := hP (eG g') (by rw [MulEquiv.orderOf_eq]; exact hord) hni (by
    intro c hc
    apply hS2 (eG.symm c)
    simpa using hc)
  obtain ⟨a, b, hab⟩ := hcomm
  refine ⟨eG.symm a, eG.symm b, eG.injective ?_⟩
  simpa [commutatorElement_def, map_mul] using hab

/-- SPECIAL class 13a (`rep 50`, lifts in `M`-39a): genuine commutator witnesses (leaf task). -/
theorem data_13a :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep 50)) :=
  liftDataCoset_special _ 13 (by rw [rep_orderOf]; decide +kernel) (by norm_num) comm_39

/-- SPECIAL class 26a (`rep 82`, lifts in `M`-78a): genuine commutator witnesses (leaf task). -/
theorem data_26a :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep 82)) :=
  liftDataCoset_special _ 26 (by rw [rep_orderOf]; decide +kernel) (by norm_num)
    (fun g hg _ hn => comm_78 g hg hn)

end CFSG.LeanEval.Ore.M
