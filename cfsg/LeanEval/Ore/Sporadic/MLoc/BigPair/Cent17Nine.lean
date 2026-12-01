module

public import LeanEval.Ore.GroupTheory.Centralizer
public import LeanEval.Ore.Sporadic.MLoc.BigPair.Cent17NineAbs
public import LeanEval.Ore.Sporadic.MLoc.BigPair.U3Cent29
public import LeanEval.Ore.Sporadic.MLoc.CgL3root
public import LeanEval.Ore.Sporadic.MLoc.ThreeAConj
public import LeanEval.Ore.Sporadic.MLoc.Split3C
public import LeanEval.Ore.Sporadic.M3B.Wire

/-!
# `9 ∤ |C(y)|` for `y` of order 17 in the Monster

A Sylow 3-subgroup `T` of `C(y)` with `9 ∣ |T|` has a central element `u` of order `3`, and
`9 · 17 ∣ |C(u) ∩ C(y)|`.  By the 3-class theorem `u` is `3A`, `3B` or `3C`:
`3B`, `3C`: `17 ∤ |C(u)|`; `3A`: `C(u) → Fi24'` with kernel `⟨u⟩` gives `|C(u) ∩ C(y)| ≤ 51`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.BigPair

open CFSG.Monster.Generated (Gmat)

open Subgroup

section Concrete

open CFSG.Monster CFSG.Monster.Existence CFSG.Monster.Griess CFSG.YGroups
  CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMThreeA
  CFSG.Sporadic.Fi24 CFSG.LeanEval.Ore

theorem card_cent_le_17_Fi24 (x : CFSG.Sporadic.Fi24.J) (hx : orderOf x = 17) :
    Nat.card (centralizer ({x} : Set CFSG.Sporadic.Fi24.J)) ≤ 17 := by
  obtain ⟨i, t, ht⟩ := Fi24D.rep_cover x
  have hxe : x = t⁻¹ * Fi24D.rep i * t⁻¹⁻¹ := by
    rw [inv_inv, ← ht]; group
  have hord : orderOf (Fi24D.rep i) = 17 := by
    rw [← ht]
    have := MulEquiv.orderOf_eq (MulAut.conj t) x
    simpa [mul_assoc] using this.trans hx
  have h17 : ∀ i : Fin 108, Fi24D.ordT i = 17 → Fi24D.cenT i = 17 := by decide +kernel
  have := h17 i (by rw [← Fi24D.rep_orderOf]; exact hord)
  rw [hxe]
  refine (card_cent_conj_le _ _).trans ?_
  rw [Fi24D.cent_eq, this]

/-- `|C(ζ) ∩ C(y)| ≤ 51` for `ζ` the 3A element of `MGriess` and `y` of order `17` -/
theorem card_cent_zeta_le_51 (y : MGriess)
    (hy : orderOf y = 17)
    (huy : zetaM Y443.Gmat_eq_AutO_of_stroth * y = y * zetaM Y443.Gmat_eq_AutO_of_stroth) :
    Nat.card (centralizer ({zetaM Y443.Gmat_eq_AutO_of_stroth} : Set MGriess) ⊓
      centralizer ({y} : Set MGriess) : Subgroup MGriess) ≤ 3 * 17 := by
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  have hG : Gmat = AutO := CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  let e : Gmat ≃* MGriess := MulEquiv.subgroupCongr hG
  haveI : Finite MGriess := Finite.of_equiv _ e.toEquiv
  have hc := centralizer_zetaM_eq_range tabBThreeACard_thm hG
  have hk := ker_yMc_le hG
  obtain ⟨hζ3, -, -, hker⟩ := ker_coverHom_yMc hG hk
  let φ : Subgroup.centralizer ({zetaM hG} : Set MGriess) →* CFSG.Sporadic.Fi24.J :=
    (coverHom (yMc hG) yJ hk).comp (MulEquiv.subgroupCongr hc).toMonoidHom
  exact card_cent_le_of_cover_p (by norm_num) (by norm_num) hy hζ3 huy φ
    (fun k hk1 => (hker _).1 hk1) card_cent_le_17_Fi24

end Concrete


open CFSG.Blueprint CFSG.Open CFSG.Monster.Griess CFSG.HardMathSupport.Dickson.I271
  CFSG.HardMathSupport.Dickson.I271.TabMThreeA

/-- transport `C(u) ∩ C(y)` along a conjugation `a ↦ u` -/
theorem exists_conj_cent {a u y : Gmat} (h : IsConj a u) :
    ∃ y' : Gmat, orderOf y' = orderOf y ∧ (u * y = y * u → a * y' = y' * a) ∧
      Nat.card (centralizer ({u} : Set Gmat) ⊓ centralizer ({y} : Set Gmat) : Subgroup Gmat) =
        Nat.card (centralizer ({a} : Set Gmat) ⊓ centralizer ({y'} : Set Gmat) : Subgroup Gmat) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine ⟨c⁻¹ * y * c, ?_, ?_, ?_⟩
  · have := MulEquiv.orderOf_eq (MulAut.conj c⁻¹) y
    simpa [mul_assoc] using this
  · intro huy
    have ha : a = c⁻¹ * u * c := by rw [← hc]; group
    rw [ha]
    calc c⁻¹ * u * c * (c⁻¹ * y * c) = c⁻¹ * (u * y) * c := by group
      _ = c⁻¹ * (y * u) * c := by rw [huy]
      _ = c⁻¹ * y * c * (c⁻¹ * u * c) := by group
  · have := CFSG.LeanEval.Ore.GroupTheory.card_inf_centralizer_conj c a (c⁻¹ * y * c)
    rw [hc, show c * (c⁻¹ * y * c) * c⁻¹ = y by group] at this
    exact this

theorem card_cent_tbw_not_dvd_17 :
    ¬ 17 ∣ Nat.card (centralizer ({CFSG.AGLEmbedding.Norton.MON5_7.tbw} : Set Gmat)) := by
  rw [M3B.card_centralizer_tbw_final mainIn_holds]
  norm_num [M3B.suzOrd]

theorem nat_arith_gen (M p n : ℕ) (hM : 0 < M) (hc : Nat.Coprime p M) (hpos : 0 < n)
    (hcard : n < p * M) (hdvd : M ∣ n) (hp : p ∣ n) : False := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : p ∣ k := hc.dvd_of_dvd_mul_left hp
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  have h1 := Nat.le_of_dvd hk0 hk
  have := Nat.mul_le_mul_left M h1
  rw [mul_comm p M] at hcard
  omega

theorem nat_arith_17 (n : ℕ) (hpos : 0 < n) (hcard : n ≤ 3 * 90745943887872000)
    (hdvd : 90745943887872000 ∣ n) (h17 : 17 ∣ n) : False :=
  nat_arith_gen 90745943887872000 17 n (by norm_num) (by norm_num) hpos
    (lt_of_le_of_lt hcard (by norm_num)) hdvd h17

theorem card_cent_of_Is3C_not_dvd_17 {t : Gmat} (ht : Is3C t) :
    ¬ 17 ∣ Nat.card (centralizer ({t} : Set Gmat)) := by
  obtain ⟨ht3, α, hα2, hαc, hαt, ⟨e⟩⟩ := ht
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨⟨_, eM⟩⟩ := CFSG.HardMathSupport.Dickson.BMRows.exists_M_equivs
  have hC : CentThreeC Gmat := CentThreeC.of_equiv eM centThreeC_M
  have hcard : Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) ≤ 3 * 90745943887872000 :=
    hC t α ht3 hα2 hαc hαt ⟨e⟩
  have hcT : Nat.card NativeSporadic.Th = 90745943887872000 := CFSG.RankThree.PartOne.CTP.card_Th
  have hdvd : 90745943887872000 ∣ Nat.card ↥(Subgroup.centralizer ({t} : Set Gmat)) := by
    have h1 := Subgroup.card_dvd_of_le
      (inf_le_right : Subgroup.centralizer ({α} : Set Gmat) ⊓ Subgroup.centralizer ({t} : Set Gmat) ≤
        Subgroup.centralizer ({t} : Set Gmat))
    rwa [Nat.card_congr e.toEquiv, hcT] at h1
  intro h17
  exact nat_arith_17 _ Nat.card_pos hcard hdvd h17

/-- **`9 ∤ |C(y)|`** for `y` of order `17` in `Gmat`. -/
theorem cent17_not_dvd_9_Gmat (y : Gmat) (hy : orderOf y = 17) :
    ¬ 9 ∣ Nat.card (centralizer ({y} : Set Gmat)) := by
  intro h9
  haveI : Finite Gmat := CFSG.Monster.Generated.finite_Gmat
  obtain ⟨u, hu, huy, h9D⟩ := exists_central_three h9
  set D : Subgroup Gmat := centralizer {u} ⊓ centralizer {y} with hD
  have hyD : y ∈ D := Subgroup.mem_inf.mpr
    ⟨by rw [mem_centralizer_singleton_iff]; exact huy.symm, by rw [mem_centralizer_singleton_iff]⟩
  have h17D : 17 ∣ Nat.card D := hy ▸ Subgroup.orderOf_dvd_natCard D hyD
  have h153 : 9 * 17 ∣ Nat.card D := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h9D h17D
  -- the non-3A cases
  have key : ∀ a : Gmat, IsConj a u → ¬ 17 ∣ Nat.card (centralizer ({a} : Set Gmat)) → False := by
    intro a ha h17a
    obtain ⟨y', -, -, hcard⟩ := exists_conj_cent (y := y) ha
    apply h17a
    refine h17D.trans ?_
    rw [hD, hcard]
    exact Subgroup.card_dvd_of_le inf_le_left
  rcases x3root'_holds u hu with h | h | h
  · -- 3A
    have hz := isConj_eG_zetaM.trans h
    obtain ⟨y', hy'o, hy'c, hcard⟩ := exists_conj_cent (y := y) hz
    have hle := card_cent_zeta_le_51 (eG.symm y') (by rw [MulEquiv.orderOf_eq, hy'o, hy])
      (by
        have := congrArg eG.symm (hy'c huy)
        simpa using this)
    have h2 := CFSG.LeanEval.Ore.GroupTheory.card_inf_centralizer_equiv eG
      (TabMThreeA.zetaM CFSG.Blueprint.NativeSporadic.MonsterModel.gmat_eq_griess) (eG.symm y')
    rw [MulEquiv.apply_symm_apply] at h2
    have : Nat.card D ≤ 51 := by
      rw [hD, hcard, h2]; exact hle
    have := Nat.le_of_dvd Nat.card_pos h153
    omega
  · exact key t3C h (card_cent_of_Is3C_not_dvd_17 (pick_spec M_ex3C_proof))
  · exact key _ h card_cent_tbw_not_dvd_17

end CFSG.LeanEval.Ore.M.BigPair
