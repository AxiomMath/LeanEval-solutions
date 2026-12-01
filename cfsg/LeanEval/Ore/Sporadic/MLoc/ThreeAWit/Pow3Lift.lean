module

public import LeanEval.Ore.Sporadic.MLoc.ThreeAWit.PowLift

/-!
# Coset lift data from a lift of the 3-part

Let `r ∈ J = Fi24′` have order `o` with `3 ∣ o`. Every lift `y` of `r` to `3.Fi24′ = C_M(3A)` satisfies
`y^o = (y^{o/3})^3`, and `y^{o/3}` is (up to the central `ζ`, which dies on cubing) conjugate to any lift
`y_c` of an element `c` of `J` conjugate to `r^{o/3}`. Hence if one such `y_c` has `y_c^3 = 1`, then
`y^o = 1`, and `liftDataCoset_of_pow` applies.

CTblLib: for the 14 odd-centraliser classes of `Fi24′` with `3 ∣ o`, `r^{o/3}` lies in `3a`, `3b` or `3e`,
and every lift of these three classes has order 3. So three base certificates (`ThreeAWit/Base3.lean`)
replace 14 per-class Monster computations.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- If `r^d` is conjugate in `J` to the image of a lift `yc` with `(yMc yc)^3 = 1`, then every lift `y`
of `r` satisfies `(yMc y)^(3d) = 1` (the central kernel `⟨ζ⟩` has exponent 3). -/
theorem yMc_pow_eq_one_of_conj_pow (hG : Gmat = AutO) (r : CFSG.Sporadic.Fi24.J)
    (y yc : ↥(commutator (YGroup 4 4 2))) (hy : yJ y = r) (d : ℕ)
    (hconj : IsConj (r ^ d) (yJ yc)) (hpow : yMc hG yc ^ 3 = 1) :
    yMc hG y ^ (3 * d) = 1 := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, hzr, hker⟩ := ker_coverHom_yMc hG h
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have hz3 : zetaM hG ^ 3 = 1 := by rw [← hζ3]; exact pow_orderOf_eq_one _
  set ζ' : ↥(yMc hG).range := ⟨zetaM hG, hzr⟩ with hζ'
  have hζc : ∀ d : ↥(yMc hG).range, d * ζ' = ζ' * d := fun d => Subtype.ext (hcentr d)
  have hζ'3 : ζ' ^ 3 = 1 := Subtype.ext hz3
  obtain ⟨c, hc'⟩ := isConj_iff.1 hconj
  obtain ⟨u, hu⟩ := coverHom_surjective h yJ_surjective c
  set a : ↥(yMc hG).range := ((yMc hG).rangeRestrict y) ^ d with ha
  set b : ↥(yMc hG).range := (yMc hG).rangeRestrict yc with hb
  have hca : coverHom (yMc hG) yJ h a = r ^ d := by
    rw [ha, map_pow, coverHom_rangeRestrict, hy]
  have hcb : coverHom (yMc hG) yJ h b = yJ yc := by
    rw [hb, coverHom_rangeRestrict]
  have h1 : coverHom (yMc hG) yJ h (u * a * u⁻¹ * b⁻¹) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hu, hca, hcb]
    rw [← hc']; group
  obtain ⟨m, hm0⟩ := Subgroup.mem_zpowers_iff.1 ((hker _).1 h1)
  have hm : ζ' ^ m = u * a * u⁻¹ * b⁻¹ := Subtype.ext (by simpa [hζ'] using hm0)
  have hκ : u * a * u⁻¹ = ζ' ^ m * b := by
    rw [hm]; group
  have hκc : ∀ x : ↥(yMc hG).range, Commute (ζ' ^ m) x := fun x =>
    ((hζc x).symm : ζ' * x = x * ζ') |> fun e => (Commute.zpow_left (show Commute ζ' x from e) m)
  have hκ3 : (ζ' ^ m) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ'3, one_zpow]
  have hb3 : b ^ 3 = 1 := by
    apply Subtype.ext
    simpa [hb] using hpow
  have hcube : u * a ^ 3 * u⁻¹ = 1 := by
    have : (u * a * u⁻¹) ^ 3 = u * a ^ 3 * u⁻¹ := by
      exact conj_pow
    rw [← this, hκ, (hκc b).mul_pow, hκ3, hb3, one_mul]
  have ha3 : a ^ 3 = 1 := by
    have := congrArg (fun x => u⁻¹ * x * u) hcube
    simpa [mul_assoc] using this
  have : (yMc hG y ^ (3 * d)) = ((a ^ 3 : ↥(yMc hG).range) : MGriess) := by
    have e : a ^ 3 = ((yMc hG).rangeRestrict y) ^ (d * 3) := by rw [ha, ← pow_mul]
    rw [e, mul_comm 3 d]; simp
  rw [this, ha3]; rfl

/-- **Coset lift data from a cube-trivial lift of the 3-part.** -/
theorem liftDataCoset_of_pow3 (hG : Gmat = AutO) (S : MGriess → Prop) (r : CFSG.Sporadic.Fi24.J)
    (h3 : 3 ∣ orderOf r) (yc : ↥(commutator (YGroup 4 4 2)))
    (hconj : IsConj (r ^ (orderOf r / 3)) (yJ yc)) (hpow : yMc hG yc ^ 3 = 1) :
    Nonempty (LiftDataCoset hG S r) := by
  obtain ⟨y, hy⟩ := yJ_surjective r
  have h := yMc_pow_eq_one_of_conj_pow hG r y yc hy (orderOf r / 3) hconj hpow
  rw [Nat.mul_div_cancel' h3] at h
  exact liftDataCoset_of_pow hG S r y (by rw [hy]) h3 h

end CFSG.LeanEval.Ore.M
