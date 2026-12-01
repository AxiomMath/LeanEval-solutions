module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Instance
public import LeanEval.Ore.Sporadic.MLoc.C5B.MasterL5B
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.KGmat
public import LeanEval.Ore.Sporadic.MLoc.C5B.J.CoverG

/-!
# C(5B): the unconditional end-to-end theorems

`card_centralizer_xFiveB`, `h5Bprime_holds`, `h5B2C_holds`, `cgL5B_holds_C5B`, `fiveBCore_holds`, `fiveBInv_holds`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open CFSG.LeanEval.Ore.M.C5B.Gmat
  CFSG.HardMathSupport.Dickson.I271.TabMFive

/-- **`|C(xFiveB)| = 5^7 · 1209600`** -/
theorem card_centralizer_xFiveB :
    Nat.card (Subgroup.centralizer ({xFiveB} : Set Gmat)) = 5 ^ 7 * 1209600 :=
  (C5B_master Gmat.instData).1

/-- The `H_5B_prime_stmt` hypothesis of `L5B` holds. -/
theorem h5Bprime_holds : CFSG.LeanEval.Ore.M.L5B.H_5B_prime_stmt :=
  (C5B_master Gmat.instData).2.1

/-- The `H_5B_2C_stmt` hypothesis of `L5B` holds. -/
theorem h5B2C_holds : CFSG.LeanEval.Ore.M.L5B.H_5B_2C_stmt :=
  (C5B_master Gmat.instData).2.2.1

/-- `CgL5B` holds (discharged using the C5B computations). -/
theorem cgL5B_holds_C5B : CFSG.LeanEval.Ore.M.CgL5B :=
  (C5B_master Gmat.instData).2.2.2

set_option maxRecDepth 100000 in
/-- The five-B input package holds. -/
theorem fiveB_inputs_holds :
    (∀ g : Subgroup.centralizer ({xFiveB} : Set Gmat),
      (∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat)), g * r = r * g) →
      g ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat))) ∧
    (∃ w : Gmat, orderOf w = 2 ∧ w * xFiveB = xFiveB * w ∧
      ∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat)),
        w * (r : Gmat) * w⁻¹ * (r : Gmat) ∈ Subgroup.zpowers xFiveB) := by
  haveI : Finite Gmat := finite_Gmat'
  have hG : Gmat = CFSG.Monster.Griess.AutO := CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  have ht5 : CFSG.LeanEval.Ore.M.Is5A CFSG.LeanEval.Ore.M.t5A :=
    CFSG.LeanEval.Ore.M.pick_spec CFSG.LeanEval.Ore.M.M_ex5A_proof
  have hfiveA : ∀ y : Gmat, orderOf y = 5 → InvertedByTwoA y →
      IsConj CFSG.LeanEval.Ore.M.t5A y := fun y hy hI =>
    CFSG.LeanEval.Ore.M.L5B.fiveA_conj ht5.1 hy ht5.2 hI
  let D := Gmat.instData
  have hcardz := card_centralizer_of_z co1FiveInputs hG D.z D.w D.a D.b D.hz5 D.hwz D.haz D.hbz
    D.hw D.hw1 D.hwc D.hab D.h7 D.hCwge D.hcover D.hO D.hVa D.hVb D.hVab D.hlow
  obtain ⟨k, hk⟩ := isConj_xFiveB_pow_of_card CFSG.LeanEval.Ore.M.t5A hfiveA
    CFSG.LeanEval.Ore.M.L5B.h5class_holds D.x5a D.y11 D.hx5a D.hI D.hy11 D.hcomm D.z D.hz5 hcardz
  have hk5 : ¬ 5 ∣ k := by
    intro hd
    obtain ⟨j, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk
    have : D.z = 1 := isConj_one_left.1 hk.symm
    have h5 := D.hz5
    rw [this, orderOf_one] at h5
    exact absurd h5 (by decide)
  obtain ⟨c, hc0⟩ := isConj_iff.1 hk
  have hcz : ∀ y, y ∈ Subgroup.centralizer ({D.z} : Set Gmat) ↔
      c⁻¹ * y * c ∈ Subgroup.centralizer ({xFiveB} : Set Gmat) := by
    intro y
    rw [← centralizer_pow_eq_of_orderOf_five orderOf_xFiveB hk5,
      Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff, ← hc0]
    constructor
    · intro hy
      calc c⁻¹ * y * c * xFiveB ^ k = c⁻¹ * (y * (c * xFiveB ^ k * c⁻¹)) * c := by group
        _ = c⁻¹ * ((c * xFiveB ^ k * c⁻¹) * y) * c := by rw [hy]
        _ = xFiveB ^ k * (c⁻¹ * y * c) := by group
    · intro hy
      calc y * (c * xFiveB ^ k * c⁻¹) = c * (c⁻¹ * y * c * xFiveB ^ k) * c⁻¹ := by group
        _ = c * (xFiveB ^ k * (c⁻¹ * y * c)) * c⁻¹ := by rw [hy]
        _ = (c * xFiveB ^ k * c⁻¹) * y := by group
  have hxy : Subgroup.zpowers (c⁻¹ * D.z * c) = Subgroup.zpowers xFiveB := by
    have e : c⁻¹ * D.z * c = xFiveB ^ k := by rw [← hc0]; group
    rw [e]
    have hcop : Nat.Coprime k (orderOf xFiveB) := by
      rw [orderOf_xFiveB]; exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hk5 |>.symm
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    apply le_antisymm
    · rw [Subgroup.zpowers_le]; exact ⟨k, by simp⟩
    · rw [Subgroup.zpowers_le]
      exact ⟨(m : ℤ), by simpa using hm⟩
  have hCsle : Nat.card JS.Cs ≤ 6048000 :=
    JS_hCs (Cw_le hG)
  have hGle : Nat.card HG ≤ 5 ^ 7 * 1209600 := le_of_eq hcardz
  have hA := JS_T2.hMA.trans rfl
  have hAi := JS_T2.hMAi.trans rfl
  have hB := JS_T2.hMB.trans rfl
  have hBi := JS_T2.hMBi.trans rfl
  have hwAct : Act DG JS.w negM := by
    have h := JS_aw
    have hneg : T2.wm T2.Ww = negM := by decide +kernel
    rwa [hneg] at h
  have hww : JS.w * JS.w = 1 := by rw [← pow_two]; exact JS_wsq
  have hw1' : JS.w ≠ 1 := fun h => hw1_wc (by have := congrArg Subtype.val h; exact this)
  constructor
  · exact fiveBCore_transport xFiveB D.z c hcz (fun g hg =>
      JS.fiveBCore_G hCsle hGle hA hAi hB hBi g hg)
  · refine fiveBInv_transport xFiveB D.z c hxy hcz ?_
    obtain ⟨w, hw2, hwz, hwr⟩ := JS.fiveBInv_G hCsle hGle hA hAi hB hBi hwAct hww hw1'
    refine ⟨w, hw2, congrArg Subtype.val hwz, fun r hr => ?_⟩
    have h := hwr r hr
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h
    exact ⟨m, congrArg Subtype.val hm⟩

/-- The five-B core statement holds. -/
theorem fiveBCore_holds :
    ∀ g : Subgroup.centralizer ({xFiveB} : Set Gmat),
      (∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat)), g * r = r * g) →
      g ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat)) := fiveB_inputs_holds.1

/-- The five-B involution statement holds. -/
theorem fiveBInv_holds :
    ∃ w : Gmat, orderOf w = 2 ∧ w * xFiveB = xFiveB * w ∧
      ∀ r ∈ CFSG.pCore 5 (Subgroup.centralizer ({xFiveB} : Set Gmat)),
        w * (r : Gmat) * w⁻¹ * (r : Gmat) ∈ Subgroup.zpowers xFiveB := fiveB_inputs_holds.2

end CFSG.LeanEval.Ore.M.C5B
