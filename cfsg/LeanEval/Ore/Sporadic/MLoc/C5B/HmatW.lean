module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Gen7
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveCo1Bridge
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabCo1FiveB

/-!
# C(5B), Hmat side: if `7 ∣ |C_{C(w)}(k)|` for `k` of order 5, then `|C_{C(w)}(k)| ≤ 6048000`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.Sporadic.Co1Schreier CFSG.HardMathSupport.Dickson.I271.TabCo1
  CFSG.HardMathSupport.Dickson.I271.TabMFive CFSG.Monster.Existence.Co1Bridge CFSG CFSG.Monster
  CFSG.Monster.Existence CFSG.Monster.Griess Subgroup CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- exact order of the 5B centraliser in Co1 -/
theorem card_cent_fiveB_eq (x : ↥GA) (hx : MRep repD1 (x : GL24)) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set ↥GA)) = 36000 := by
  haveI : Finite ↥GA := finite_GA
  obtain ⟨k, x₁, y₁, τ, hk, hkG, hx₁, hy₁, hτ, -, hk1, hkx, hky, hkt, -, -, -, -, -, -, -, -,
    hE, hCbd, -⟩ := fiveB_data
  have hxk : (x : GL24) = k := hx.eq hk
  have hle : Subgroup.closure ({k, x₁, y₁, τ} : Set GL24) ≤
      Subgroup.centralizer ({k} : Set GL24) ⊓ GA := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    refine ⟨?_, ?_⟩
    · show g ∈ Subgroup.centralizer ({k} : Set GL24)
      rw [Subgroup.mem_centralizer_singleton_iff]
      rcases hg with rfl | rfl | rfl | rfl
      · rfl
      · exact hkx.symm
      · exact hky.symm
      · exact hkt.symm
    · rcases hg with rfl | rfl | rfl | rfl <;> assumption
  have hge : 36000 ≤ Nat.card ↥(Subgroup.centralizer ({k} : Set GL24) ⊓ GA) := by
    rw [← hE]
    exact Subgroup.card_le_of_le hle
  have heq : Nat.card ↥(Subgroup.centralizer ({k} : Set GL24) ⊓ GA) = 36000 :=
    le_antisymm hCbd hge
  rw [← Subgroup.card_map_of_injective (f := GA.subtype) GA.subtype_injective,
    map_centralizer_subtype' GA x, hxk]
  exact heq

/-- The centraliser in `J24` of a 5B-type element has order `36000`. -/
theorem card_cent_fiveB_eq_J24 (x : J24) (hx : MRep repD1 (x : GL24)) :
    Nat.card ↥(Subgroup.centralizer ({x} : Set J24)) = 36000 := by
  have key : ∀ G' : Subgroup GL24, G' = GA → ∀ x : G', MRep repD1 (x : GL24) →
      Nat.card ↥(Subgroup.centralizer ({x} : Set G')) = 36000 := by
    intro G' h
    subst h
    intro x hx
    exact card_cent_fiveB_eq x hx
  exact key J24 J24_eq_GA x hx

/-- Hmat side, `w`-case: `k` of order 5 in `C(w)`; if `7` divides its centraliser in `C(w)`, that
centraliser has order at most `6048000`. -/
theorem card_centralizer_cent_le_of_seven (h : Co1FiveInputs) (k : cent xGriess)
    (hk : orderOf k = 5)
    (h7 : 7 ∣ Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess)))) :
    Nat.card (Subgroup.centralizer ({k} : Set (cent xGriess))) ≤ 6048000 := by
  haveI : Finite (cent xGriess) := finite_cent_xGriess
  haveI : Finite J24 := finite_J24
  have h7' : 7 ∣ Nat.card (Subgroup.centralizer ({cosetEquivJ24 (QuotientGroup.mk k)} : Set J24)) :=
    @dvd_card_centralizer_quotient (cent xGriess) J24 _ (Subgroup.toGroup J24) _ (pCore 2 (cent xGriess)) _
      (CFSG.pCore_isPGroup) cosetEquivJ24 k 7 (by norm_num) h7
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
  rw [← hcard] at hbound h7'
  rw [← hfix] at hbound
  rcases hc with hA | hB | hC
  · have h1 := h.cardA _ hA
    have h2 := fixCount_fiveA_le hA
    calc _ ≤ _ := hbound
      _ ≤ 2 * 1 * 3024000 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h1
      _ = 6048000 := by norm_num
  · exfalso
    rw [card_cent_fiveB_eq_J24 _ hB] at h7'
    omega
  · have h1 := h.cardC _ hC
    have h2 := fixCount_fiveC_le hC
    calc _ ≤ _ := hbound
      _ ≤ 2 * 2 ^ 4 * 15000 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h2) h1
      _ ≤ 6048000 := by norm_num

end CFSG.LeanEval.Ore.M.C5B
