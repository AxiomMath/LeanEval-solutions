module

public import LeanEval.Ore.Sporadic.MLoc.Good3A.Frame
public import LeanEval.Ore.Sporadic.Fi24D.Main
public import LeanEval.Ore.Sporadic.MLoc.CgL7
public import LeanEval.Ore.Sporadic.MLoc.CgenRoots
public import LeanEval.Ore.Sporadic.MLoc.L5B.Helpers
public import CFSG.Monster.Existence.Census.TwoClasses

/-!
# Good3A: classes with a 7A / 11A root (leaf, `BLUEPRINT-Good3A.md`)
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.LeanEval.Ore.Fi24D

/-- an element of order divisible by `11` in `Gmat` has an `11A` power: `OtherGoodRoot` -/
theorem otherGoodRoot_of_dvd11 (g : Gmat) (h11 : 11 ∣ orderOf g) : OtherGoodRoot g := by
  obtain ⟨hm, ho, h1⟩ := root_spec (by norm_num : (11 : ℕ).Prime) h11
  set y := g ^ (orderOf g / 11) with hy
  obtain ⟨a, j, hj, hj1⟩ := CFSG.HardMathSupport.Dickson.BMRows.M11.exists_conj_pow_x11 ho
  have hx : orderOf t11 = 11 :=
    CFSG.HardMathSupport.Timmesfeld.SporadicBalance.MonsterElevenLocal.orderOf_x11
  have hj' : y = a * t11 ^ j * a⁻¹ := hj
  have hj1' : t11 ^ j ≠ 1 := hj1
  have h11p : t11 ^ 11 = 1 := by rw [← hx]; exact pow_orderOf_eq_one _
  have hj11 : ¬ 11 ∣ j := by
    intro hd
    apply hj1'
    obtain ⟨m, rfl⟩ := hd
    rw [pow_mul, h11p, one_pow]
  have hcop : Nat.Coprime j 11 :=
    ((Nat.Prime.coprime_iff_not_dvd (by norm_num : (11 : ℕ).Prime)).2 hj11).symm
  have hs : (j * j ^ 9) % 11 = 1 := by
    have h := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime (by norm_num : (11 : ℕ).Prime)] at h
    have : j * j ^ 9 = j ^ (11 - 1) := by rw [← pow_succ']
    rw [this]; exact h
  set s := j ^ 9
  have hXs : (t11 ^ j) ^ s = t11 := by
    rw [← pow_mul, ← pow_mod_orderOf, hx, hs, pow_one]
  have hts : y ^ s = a * t11 * a⁻¹ := by
    rw [hj', conj_pow, hXs]
  refine ⟨y ^ s, Subgroup.pow_mem _ hm _, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
  · rw [hts]; intro h
    have : t11 = 1 := by
      have := congrArg (fun x => a⁻¹ * x * a) h
      simpa [mul_assoc] using this
    rw [this, orderOf_one] at hx; omega
  · exact isConj_iff.2 ⟨a, hts.symm⟩

/-- an element of `Gmat` of order divisible by 7 commuting with `tGmat` has a `7A` power -/
theorem otherGoodRoot_of_dvd7_comm (g : Gmat) (h7 : 7 ∣ orderOf g) (hc : tGmat * g = g * tGmat) :
    OtherGoodRoot g := by
  obtain ⟨hmem, hord, hne⟩ := root_spec (by norm_num : Nat.Prime 7) h7
  have hcomm : tGmat * g ^ (orderOf g / 7) = g ^ (orderOf g / 7) * tGmat :=
    ((Commute.symm (show Commute g tGmat from hc.symm)).pow_right _).eq
  exact ⟨_, hmem, hne, Or.inr (Or.inr (Or.inl (seven_conj_dG _ hord hcomm)))⟩

theorem not_S3_of_dvd7 (g : MGriess) (h7 : 7 ∣ orderOf g) : ¬ S3 g := by
  rintro ⟨h1, h2, h3⟩
  unfold NoInvolComm at h1
  push Not at h1
  obtain ⟨w, hw2, hw⟩ := h1
  have hw' : eG w * eG g = eG g * eG w := by rw [← map_mul, ← map_mul, hw]
  have hw2' : orderOf (eG w) = 2 := by rw [MulEquiv.orderOf_eq]; exact hw2
  rcases CFSG.Monster.Existence.Census.generated_group_two_involution_classes _ hw2' with hx | ht
  · obtain ⟨c, hc⟩ := L5B.hmat_conj_of_twoB ⟨eG w, hx, hw'⟩
    apply h2 (eG.symm c)
    simpa using hc
  · obtain ⟨a, ha⟩ := isConj_iff.1 ht
    apply h3
    have h7' : 7 ∣ orderOf (a⁻¹ * eG g * a) := by
      have := MulEquiv.orderOf_eq (MulAut.conj a⁻¹) (eG g)
      simp only [MulAut.conj_apply, inv_inv] at this
      rw [this, MulEquiv.orderOf_eq]; exact h7
    have hcom : tGmat * (a⁻¹ * eG g * a) = (a⁻¹ * eG g * a) * tGmat := by
      have e1 : tGmat = a⁻¹ * eG w * a := by rw [← ha]; group
      rw [e1]
      calc a⁻¹ * eG w * a * (a⁻¹ * eG g * a) = a⁻¹ * (eG w * eG g) * a := by group
        _ = a⁻¹ * (eG g * eG w) * a := by rw [hw']
        _ = _ := by group
    have := otherGoodRoot_conj a _ (otherGoodRoot_of_dvd7_comm _ h7' hcom)
    simpa [mul_assoc] using this

theorem not_S3_of_dvd11 (g : MGriess) (h : 11 ∣ orderOf g) : ¬ S3 g := fun hS =>
  hS.2.2 (otherGoodRoot_of_dvd11 _ (by rw [MulEquiv.orderOf_eq]; exact h))

/-- all lifts over a class of order divisible by `p` fail `S3` if every such element does -/
theorem coset_of_dvd (i : Fin 108) (p : ℕ) (h : p ∣ orderOf (rep i))
    (hP : ∀ g : MGriess, p ∣ orderOf g → ¬ S3 g) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) := by
  have hG := CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess
  have h0 := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h0
  obtain ⟨y, hy⟩ := yJ_surjective (rep i)
  refine ⟨⟨y, by rw [hy], ?_⟩⟩
  intro k _
  right; left
  have hz1 : coverHom (yMc hG) yJ h0 (⟨zetaM hG, hzr⟩ : ↥(yMc hG).range) = 1 :=
    (hker _).2 (Subgroup.mem_zpowers _)
  set d : ↥(yMc hG).range := (yMc hG).rangeRestrict y * (⟨zetaM hG, hzr⟩ : ↥(yMc hG).range) ^ k
  have hθ : coverHom (yMc hG) yJ h0 d = yJ y := by
    rw [map_mul, map_pow, hz1, one_pow, mul_one, coverHom_rangeRestrict]
  have hdv : p ∣ orderOf (d : MGriess) := by
    have h1 : orderOf (coverHom (yMc hG) yJ h0 d) ∣ orderOf d := orderOf_map_dvd _ _
    rw [hθ, hy] at h1
    have h2 : orderOf d = orderOf (d : MGriess) := (Subgroup.orderOf_coe d).symm
    exact h.trans (h2 ▸ h1)
  have hd : (d : MGriess) = yMc hG y * zetaM hG ^ k := by
    simp [d]
  rw [← hd]
  exact hP _ hdv

/-- **ROOT 7**: a class of order divisible by 7 has lifts with a 7A power. -/
theorem coset_of_root7 (i : Fin 108) (h : 7 ∣ orderOf (rep i)) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) :=
  coset_of_dvd i 7 h not_S3_of_dvd7

/-- **ROOT 11**: a class of order divisible by 11 has lifts with an 11A power. -/
theorem coset_of_root11 (i : Fin 108) (h : 11 ∣ orderOf (rep i)) :
    Nonempty (LiftDataCoset CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess S3 (rep i)) :=
  coset_of_dvd i 11 h not_S3_of_dvd11

end CFSG.LeanEval.Ore.M
