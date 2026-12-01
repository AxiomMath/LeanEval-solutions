module

public import LeanEval.Ore.Sporadic.MLoc.C5B.HmatW

/-!
# C(5B), Hmat side: the `v′`-type bound `|C(k)| ≤ 480000` when `5^4 ∣ |C(k)|`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1
  CFSG.HardMathSupport.Dickson.I271.TabMFive CFSG.Monster.Existence.Co1Bridge CFSG CFSG.Monster
  CFSG.Monster.Existence CFSG.Monster.Griess Subgroup CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- the Co1-class data of an element `k` of order 5 of `C(xGriess)` -/
theorem cent_class_cases (h : Co1FiveInputs) (k : cent xGriess) (hk : orderOf k = 5) :
    ∃ x : J24, Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ≤
        2 * fixCount ((x : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) *
          Nat.card (Subgroup.centralizer ({x} : Set J24)) ∧
      (∀ m : ℕ, Nat.Coprime m 2 → m ∣ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) →
        m ∣ Nat.card (Subgroup.centralizer ({x} : Set J24))) ∧
      (MRep repD0 (x : GL24) ∨ MRep repD1 (x : GL24) ∨ MRep repZ (x : GL24)) := by
  haveI : Finite (cent xGriess) := finite_cent_xGriess
  haveI : Finite J24 := finite_J24
  have hj5 : orderOf (cosetEquivJ24 (QuotientGroup.mk k)) = 5 :=
    @orderOf_quotient_image (cent xGriess) J24 _ (Subgroup.toGroup J24) (pCore 2 (cent xGriess)) _
      (CFSG.pCore_isPGroup) cosetEquivJ24 k hk
  have hbound := card_centralizer_cent_xGriess_le k
  set j := cosetEquivJ24 (QuotientGroup.mk k) with hj
  obtain ⟨c, hc⟩ := h.census j hj5
  have hcard := TabMSeven.card_centralizer_conj c j
  have hfix : fixCount (((c * j * c⁻¹ : J24) : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) =
      fixCount ((j : GL24) : Matrix (Fin 24) (Fin 24) (ZMod 2)) :=
    fixCount_conj (c : GL24) (j : GL24)
  refine ⟨c * j * c⁻¹, ?_, ?_, hc⟩
  · rw [hcard, hfix]; exact hbound
  · intro m hm hdvd
    rw [hcard]
    exact @dvd_card_centralizer_quotient (cent xGriess) J24 _ (Subgroup.toGroup J24) _
      (pCore 2 (cent xGriess)) _ (CFSG.pCore_isPGroup) cosetEquivJ24 k m hm hdvd

/-- exact order of the 5A centraliser in Co1, from one witness with a `7` in its Hmat-centraliser -/
theorem card_cent_fiveA_eq_J24 (h : Co1FiveInputs)
    (hex : ∃ k : cent xGriess, orderOf k = 5 ∧
      7 ∣ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ∧
      6048000 ≤ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))))
    (y : J24) (hy : MRep repD0 (y : GL24)) :
    Nat.card (Subgroup.centralizer ({y} : Set J24)) = 3024000 := by
  haveI : Finite J24 := finite_J24
  obtain ⟨k, hk5, hk7, hkge⟩ := hex
  obtain ⟨x, hb, hdv, hcl⟩ := cent_class_cases h k hk5
  have h7 := hdv 7 (by norm_num) hk7
  rcases hcl with hA | hB | hC
  · have hyx : y = x := Subtype.ext (hy.eq hA)
    subst hyx
    have h1 := h.cardA _ hy
    have h2 := fixCount_fiveA_le hA
    have h3 : Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ≤
        2 * 1 * Nat.card (Subgroup.centralizer ({y} : Set J24)) :=
      hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h2))
    omega
  · exfalso
    rw [card_cent_fiveB_eq_J24 _ hB] at h7
    omega
  · exfalso
    have h1 := h.cardC _ hC
    have h2 := fixCount_fiveC_le hC
    have h3 : Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ≤
        2 * 2 ^ 4 * 15000 := hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h1)
    omega

/-- Hmat side, `v′`-case: if `5^4 ∣ |C(k)|` then `|C(k)| ≤ 480000` (class 5C). -/
theorem card_centralizer_cent_le_of_five_pow (h : Co1FiveInputs)
    (hex : ∃ k : cent xGriess, orderOf k = 5 ∧
      7 ∣ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ∧
      6048000 ≤ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))))
    (k : cent xGriess) (hk : orderOf k = 5)
    (h5 : 5 ^ 4 ∣ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess)))) :
    Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ≤ 480000 := by
  haveI : Finite J24 := finite_J24
  obtain ⟨x, hb, hdv, hcl⟩ := cent_class_cases h k hk
  have h5' := hdv (5 ^ 4) (by norm_num) h5
  rcases hcl with hA | hB | hC
  · exfalso
    rw [card_cent_fiveA_eq_J24 h hex _ hA] at h5'
    omega
  · exfalso
    rw [card_cent_fiveB_eq_J24 _ hB] at h5'
    omega
  · have h1 := h.cardC _ hC
    have h2 := fixCount_fiveC_le hC
    calc _ ≤ _ := hb
      _ ≤ 2 * 2 ^ 4 * 15000 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h1
      _ ≤ 480000 := by norm_num

end CFSG.LeanEval.Ore.M.C5B
