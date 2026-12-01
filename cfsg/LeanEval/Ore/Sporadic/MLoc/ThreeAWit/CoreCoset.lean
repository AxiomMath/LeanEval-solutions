module

public import LeanEval.Ore.Sporadic.MLoc.ThreeACore

/-!
# `local3A_core'`: lift data per class, either the rooted form or the coset form

For a Fi24′ class `rep i` whose order has `v₃ ≥ 2`, no `LiftData` exists (it forces `v₃(ord) ≤ 1`).  For these classes
`LiftDataCoset` carries one lift `y` and, for `k = 0, 1, 2`, a witness that `yMc y * ζ^k` is a commutator or is excluded
by the side condition `S` (the shape of the older `local3A_griess`).
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Generated CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- Coset lift data: one Y442 element over the class, with the three `ζ`-translates commutators or excluded. -/
structure LiftDataCoset (hG : Gmat = AutO) (S : MGriess → Prop) (r : CFSG.Sporadic.Fi24.J) where
  y : ↥(commutator (YGroup 4 4 2))
  hconj : IsConj r (yJ y)
  hres : ∀ k : ℕ, k < 3 →
    yMc hG y * zetaM hG ^ k ∈ commutatorSet MGriess ∨ ¬ S (yMc hG y * zetaM hG ^ k) ∨
      zetaM hG ∉ Subgroup.zpowers (yMc hG y * zetaM hG ^ k)

/-- the coset case of the cover glue -/
theorem local3A_core_coset (hG : Gmat = AutO) (S : MGriess → Prop)
    (hSc : ∀ (x g : MGriess), S g → S (x * g * x⁻¹)) {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J)
    (i : ι) (hC : LiftDataCoset hG S (rep i)) (g : MGriess)
    (hg : g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess))
    (hroot : zetaM hG ∈ Subgroup.zpowers g) (hS : S g)
    (x : ↥(yMc hG).range) (hxg : (x : MGriess) = g)
    (hi : IsConj (rep i) (coverHom (yMc hG) yJ (ker_yMc_le hG) x)) : g ∈ commutatorSet MGriess := by
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG h
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  set e := (yMc hG).rangeRestrict hC.y with he
  have hee : coverHom (yMc hG) yJ h e = yJ hC.y := coverHom_rangeRestrict h hC.y
  obtain ⟨c', hc'⟩ := isConj_iff.1 (hC.hconj.symm.trans hi)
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
  have h1 : (e' : MGriess) = (u : MGriess) * (yMc hG hC.y) * (u : MGriess)⁻¹ := by
    rw [he']; simp [he, Subgroup.coe_mul, Subgroup.coe_inv]
  have hkmod : zetaM hG ^ (j % 3) = zetaM hG ^ j := by
    have := zpow_mod_orderOf (zetaM hG) j
    rwa [hζ3] at this
  have hk0 : 0 ≤ j % 3 := Int.emod_nonneg _ (by norm_num)
  have hk3 : j % 3 < 3 := Int.emod_lt_of_pos _ (by norm_num)
  set k : ℕ := (j % 3).toNat with hk
  have hke : ((k : ℕ) : ℤ) = j % 3 := Int.toNat_of_nonneg hk0
  have hzk : zetaM hG ^ k = zetaM hG ^ j := by
    rw [← hkmod, ← hke, zpow_natCast]
  have hu2 : (u : MGriess) * (zetaM hG ^ k) * (u : MGriess)⁻¹ = zetaM hG ^ k := by
    have : Commute (u : MGriess) (zetaM hG ^ k) :=
      (show Commute (u : MGriess) (zetaM hG) from hcentr u).pow_right k
    rw [this.eq]; group
  have hgk : g = (u : MGriess) * (yMc hG hC.y * zetaM hG ^ k) * (u : MGriess)⁻¹ := by
    rw [hgj, h1, ← hzk]
    calc (u : MGriess) * (yMc hG hC.y) * (u : MGriess)⁻¹ * zetaM hG ^ k
        = (u : MGriess) * (yMc hG hC.y) * (u : MGriess)⁻¹ * ((u : MGriess) * zetaM hG ^ k * (u : MGriess)⁻¹) := by
          rw [hu2]
      _ = _ := by group
  have hkl : k < 3 := by omega
  rcases hC.hres k hkl with hcm | hnS | hnr
  · rw [hgk]
    exact commutatorSet_conj_mem hcm _
  · exfalso
    apply hnS
    have := hSc ((u : MGriess)⁻¹) g hS
    rw [hgk] at this
    simpa [mul_assoc] using this
  · exfalso
    apply hnr
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hroot
    refine Subgroup.mem_zpowers_iff.2 ⟨n, ?_⟩
    have h2 : (u : MGriess)⁻¹ * (g ^ n) * (u : MGriess) = (yMc hG hC.y * zetaM hG ^ k) ^ n := by
      rw [hgk, conj_zpow]; group
    have h3 : (u : MGriess)⁻¹ * zetaM hG * (u : MGriess) = zetaM hG := by
      have : Commute (u : MGriess)⁻¹ (zetaM hG) := (show Commute (u : MGriess) (zetaM hG) from hcentr u).inv_left
      rw [this.eq]; group
    rw [← h2, hn, h3]


/-- **`local3A_core'`**: `local3A_core` with, per class, either the rooted `LiftData` or the coset form. -/
theorem local3A_core' (hG : Gmat = AutO) {ι : Type*} (rep : ι → CFSG.Sporadic.Fi24.J)
    (m : ι → ℕ) (S : MGriess → Prop) (hSc : ∀ (x g : MGriess), S g → S (x * g * x⁻¹))
    (hcov : ∀ g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess), zetaM hG ∈ Subgroup.zpowers g →
      S g → ∃ i, ∃ x : ↥(yMc hG).range, (x : MGriess) = g ∧
        IsConj (rep i) (coverHom (yMc hG) yJ (ker_yMc_le hG) x))
    (hdata : ∀ i, (∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData hG S (rep i) (m i) a)) ∨
      Nonempty (LiftDataCoset hG S (rep i))) :
    ∀ g ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess), zetaM hG ∈ Subgroup.zpowers g →
      S g → g ∈ commutatorSet MGriess := by
  intro g hg hroot hS
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have h := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG h
  obtain ⟨i, x, hxg, hi⟩ := hcov g hg hroot hS
  by_cases hcos : Nonempty (LiftDataCoset hG S (rep i))
  · obtain ⟨hC⟩ := hcos
    exact local3A_core_coset hG S hSc rep i hC g hg hroot hS x hxg hi
  have hLn : ∀ a : ℕ, (a = 1 ∨ a = 2) → Nonempty (LiftData hG S (rep i) (m i) a) := by
    rcases hdata i with h | h
    · exact h
    · exact absurd h hcos
  have hcentr : ∀ d : ↥(yMc hG).range, (d : MGriess) * zetaM hG = zetaM hG * (d : MGriess) := by
    intro d
    have : (d : MGriess) ∈ Subgroup.centralizer ({zetaM hG} : Set MGriess) := by
      rw [hc]; exact d.2
    exact Subgroup.mem_centralizer_singleton_iff.1 this
  obtain ⟨hd1⟩ := hLn 1 (Or.inl rfl)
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
  obtain ⟨hda⟩ := hLn a ha12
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
