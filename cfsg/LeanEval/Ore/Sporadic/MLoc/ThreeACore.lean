module

public import LeanEval.Ore.Sporadic.MLoc.ThreeA

/-!
# The cover glue for `C(3A)`: lift data per Fi24′ class and `ζ`-part

For every Fi24′ class `rep i` and `a ∈ {1, 2}` one explicit `LiftData`: a Y442 element `y` with
`yMc y` a commutator of the Monster, `(yMc y)^m = ζ^a` for an `m` prime to 3, and `yJ y` conjugate in `J`
to `rep i`. Then every `g ∈ C(ζ)` with `ζ ∈ ⟨g⟩` and `θ g ~ rep i` is `C(ζ)`-conjugate to
`yMc y`, hence a commutator (`local3A_core`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- pure group fact: `g = e' ζ^j`, `e'^m = g^m = ζ^a`, `3 ∤ m` give `g = e'` -/
theorem eq_of_pow_eq {G : Type*} [Group G] (ζ : G) (hζ : orderOf ζ = 3) (e' g : G) (m : ℕ)
    (hm : ¬ 3 ∣ m) (hcomm : e' * ζ = ζ * e') (j : ℤ) (hg : g = e' * ζ ^ j) (a : ℤ)
    (he : e' ^ m = ζ ^ a) (hgm : g ^ m = ζ ^ a) : g = e' := by
  have hc : Commute e' (ζ ^ j) := (Commute.zpow_right (show Commute e' ζ from hcomm) j)
  have h1 : g ^ m = e' ^ m * (ζ ^ j) ^ m := by rw [hg]; exact hc.mul_pow m
  have h2 : (ζ ^ j) ^ m = 1 := by
    have : ζ ^ a = ζ ^ a * (ζ ^ j) ^ m := by rw [← he, ← h1, hgm, he]
    simpa using this
  have h3 : ζ ^ (j * (m : ℤ)) = 1 := by rw [zpow_mul, zpow_natCast]; exact h2
  have h4 : (3 : ℤ) ∣ j * m := by
    have := (orderOf_dvd_iff_zpow_eq_one (x := ζ) (i := j * m)).2 h3
    rwa [hζ] at this
  have h5 : (3 : ℤ) ∣ j := by
    rcases Int.prime_three.dvd_or_dvd h4 with h | h
    · exact h
    · exact absurd (by exact_mod_cast h) hm
  have h6 : ζ ^ j = 1 :=
    (orderOf_dvd_iff_zpow_eq_one (x := ζ) (i := j)).1 (by rw [hζ]; exact_mod_cast h5)
  rw [hg, h6, mul_one]

/-- `IsConj` preserves `x ^ m = 1` -/
theorem isConj_pow_eq_one {G : Type*} [Group G] {a b : G} (h : IsConj a b) (m : ℕ)
    (ha : a ^ m = 1) : b ^ m = 1 := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  rw [← hc]
  have := map_pow (MulAut.conj c) a m
  simp only [MulAut.conj_apply] at this
  rw [← this, ha]; simp

/-- Lift data: a Y442 element whose Monster image is a commutator (or excluded by `S`), has `m`-th power `ζ^a`, and whose
Fi24′ image is conjugate to the class representative `r`. -/
structure LiftData (hG : Gmat = AutO) (S : MGriess → Prop) (r : CFSG.Sporadic.Fi24.J) (m a : ℕ) where
  y : ↥(commutator (YGroup 4 4 2))
  hm : ¬ 3 ∣ m
  hpow : (yMc hG y) ^ m = zetaM hG ^ a
  hconj : IsConj r (yJ y)
  /-- either a commutator, or excluded by the side condition `S` -/
  hres : yMc hG y ∈ commutatorSet MGriess ∨ ¬ S (yMc hG y)

/-- The cover glue for `C(3A)` in the Griess model: from a class cover of the relevant elements by
representatives `rep i` and lift data for each `(i, a)`, `a ∈ {1, 2}`. -/
theorem local3A_core (hG : Gmat = AutO) {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J)
    (m : ι → ℕ) (S : MGriess → Prop) (hSc : ∀ (x g : MGriess), S g → S (x * g * x⁻¹))
    (hcov : ∀ g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess), zetaM hG ∈ Subgroup.zpowers g →
      S g → ∃ i, ∃ x : ↥(yMc hG).range, (x : MGriess) = g ∧
        IsConj (rep i) (coverHom (yMc hG) yJ (ker_yMc_le hG) x))
    (hdata : ∀ i, ∀ a : ℕ, (a = 1 ∨ a = 2) → LiftData hG S (rep i) (m i) a) :
    ∀ g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess), zetaM hG ∈ Subgroup.zpowers g →
      S g → g ∈ commutatorSet MGriess := by
  intro g hg hroot hS
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG h
  obtain ⟨i, x, hxg, hi⟩ := hcov g hg hroot hS
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  have hd1 := hdata i 1 (Or.inl rfl)
  have e1 : coverHom (yMc hG) yJ h ((yMc hG).rangeRestrict hd1.y) = yJ hd1.y :=
    coverHom_rangeRestrict h hd1.y
  have hpowJ : (yJ hd1.y) ^ (m i) = 1 := by
    rw [← e1, ← map_pow]
    apply (hker _).2
    show (yMc hG hd1.y) ^ (m i) ∈ Subgroup.zpowers (zetaM hG)
    rw [hd1.hpow, pow_one]; exact Subgroup.mem_zpowers _
  have hxm : (coverHom (yMc hG) yJ h x) ^ (m i) = 1 :=
    isConj_pow_eq_one (hd1.hconj.symm.trans hi) (m i) hpowJ
  have hxz : ((x ^ (m i) : ↥(yMc hG).range) : MGriess) ∈ Subgroup.zpowers (zetaM hG) :=
    (hker _).1 (by rw [map_pow]; exact hxm)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hxz
  have hgmk : g ^ (m i) = zetaM hG ^ k := by
    rw [hk, Subgroup.coe_pow, hxg]
  have hgm0 : g ^ (m i) ≠ 1 := by
    intro h1
    obtain ⟨q, hq⟩ := Subgroup.mem_zpowers_iff.1 hroot
    have : zetaM hG ^ (m i) = 1 := by
      rw [← hq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h1, one_zpow]
    exact hd1.hm (by rw [← hζ3]; exact orderOf_dvd_of_pow_eq_one this)
  have hkmod : zetaM hG ^ (k % 3) = zetaM hG ^ k := by
    have := zpow_mod_orderOf (zetaM hG) k
    rwa [hζ3] at this
  have hk0 : 0 ≤ k % 3 := Int.emod_nonneg _ (by norm_num)
  have hk3 : k % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  set a : ℕ := (k % 3).toNat with ha
  have hae : ((a : ℕ) : ℤ) = k % 3 := Int.toNat_of_nonneg hk0
  have hza : zetaM hG ^ a = zetaM hG ^ k := by
    rw [← hkmod, ← hae, zpow_natCast]
  have ha12 : a = 1 ∨ a = 2 := by
    have : a ≠ 0 := by
      intro h0
      apply hgm0
      rw [hgmk, ← hza, h0]; simp
    omega
  have hda := hdata i a ha12
  set e := (yMc hG).rangeRestrict hda.y with he
  have hee : coverHom (yMc hG) yJ h e = yJ hda.y := coverHom_rangeRestrict h hda.y
  obtain ⟨c', hc'⟩ := isConj_iff.1 (hda.hconj.symm.trans hi)
  obtain ⟨u, hu⟩ := coverHom_surjective h yJ_surjective c'
  set e' : ↥(yMc hG).range := u * e * u⁻¹ with he'
  have hθe' : coverHom (yMc hG) yJ h e' = coverHom (yMc hG) yJ h x := by
    rw [he', map_mul, map_mul, map_inv, hu, hee]; exact hc'
  have hdz : ((e'⁻¹ * x : ↥(yMc hG).range) : MGriess) ∈ Subgroup.zpowers (zetaM hG) := by
    apply (hker _).1
    rw [map_mul, map_inv, hθe']; simp
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1 hdz
  have hgj : g = (e' : MGriess) * zetaM hG ^ j := by
    rw [hj]
    simp [Subgroup.coe_mul, Subgroup.coe_inv, hxg]
  have hem : (e' : MGriess) ^ (m i) = zetaM hG ^ (a : ℤ) := by
    have h1 : (e' : MGriess) = (u : MGriess) * (yMc hG hda.y) * (u : MGriess)⁻¹ := by
      rw [he']; simp [he, Subgroup.coe_mul, Subgroup.coe_inv]
    have h2 : (u : MGriess) * (zetaM hG ^ a) * (u : MGriess)⁻¹ = zetaM hG ^ a := by
      have : Commute (u : MGriess) (zetaM hG ^ a) :=
        (show Commute (u : MGriess) (zetaM hG) from hcentr u).pow_right a
      rw [this.eq]; group
    rw [h1, conj_pow, hda.hpow, h2, zpow_natCast]
  have hgm : g ^ (m i) = zetaM hG ^ (a : ℤ) := by rw [hgmk, zpow_natCast, hza]
  have hgeq : g = (e' : MGriess) :=
    eq_of_pow_eq (zetaM hG) hζ3 (e' : MGriess) g (m i) hd1.hm (hcentr e') j hgj (a : ℤ) hem hgm
  have h1 : (e' : MGriess) = (u : MGriess) * (yMc hG hda.y) * (u : MGriess)⁻¹ := by
    rw [he']; simp [he, Subgroup.coe_mul, Subgroup.coe_inv]
  rcases hda.hres with hcm | hnS
  · rw [hgeq, h1]
    exact commutatorSet_conj_mem hcm _
  · exfalso
    apply hnS
    have := hSc ((u : MGriess)⁻¹) g hS
    rw [hgeq, h1] at this
    simpa [mul_assoc] using this

end CFSG.LeanEval.Ore.M
