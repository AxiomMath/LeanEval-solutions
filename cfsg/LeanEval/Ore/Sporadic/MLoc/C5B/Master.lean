module

public import LeanEval.Ore.Sporadic.MLoc.C5B.H2C
public import LeanEval.Ore.Sporadic.MLoc.L5B.Main
public import LeanEval.Ore.Sporadic.MLoc.L5B.FiveClass
public import CFSG.YGroups.Y443.Tri.AssemblyLit

/-!
# C(5B), C5B-H: the master interface

`C5BData` collects every explicit-data hypothesis of the C(5B) route; `C5B_master` derives
`|C(xFiveB)| = 5^7·1209600`, `H_5B_prime`, `H_5B_2C` and `CgL5B` from it.

Field owners (everything else is already proved in `MLoc/C5B/*.lean` and `MLoc/L5B/*.lean`):

* **cdd34f57** (explicit mmgroup data / word identities): `z w a b v x5a y11`, `hz5 hwz haz hbz hw hw1
  hwc hab hv hx5a hI hy11 hcomm`, and the `conj sq comm` fields of `hVa hVb hVab`.
* **b612cfa3** (lower bounds / isolation): `h7 hCwge hlow`, and the `five lower` fields of
  `hVa hVb hVab` (`five_pow_dvd_isol`, `|C(z) ∩ C(w) ∩ C(x)| ≥ 19200`).
* **dc11a2f2** (2.J2 structure): `hcover hO hsq`.
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive
  CFSG.HardMathSupport.Timmesfeld.SporadicBalance
  CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Open

/-- all explicit data of the C(5B) route -/
structure C5BData where
  z : Gmat
  w : Gmat
  a : Gmat
  b : Gmat
  v : Gmat
  x5a : Gmat
  y11 : Gmat
  -- cdd34f57
  hz5 : orderOf z = 5
  hwz : w ∈ Subgroup.centralizer ({z} : Set Gmat)
  haz : a ∈ Subgroup.centralizer ({z} : Set Gmat)
  hbz : b ∈ Subgroup.centralizer ({z} : Set Gmat)
  hw : w * w = 1
  hw1 : w ≠ 1
  hwc : IsConj w xGmat
  hab : a * b = b * a
  hv : IsConj v xGmat
  hx5a : orderOf x5a = 5
  hI : InvertedByTwoA x5a
  hy11 : orderOf y11 = 11
  hcomm : x5a * y11 = y11 * x5a
  -- cdd34f57 (conj, sq, comm) and b612cfa3 (five, lower)
  hVa : V4Hyp z w a
  hVb : V4Hyp z w b
  hVab : V4Hyp z w (a * b)
  -- b612cfa3
  h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
    Subgroup.centralizer ({w} : Set Gmat))
  hCwge : 6048000 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
    Subgroup.centralizer ({w} : Set Gmat))
  hlow : 5 ^ 7 * 1209600 ≤ Nat.card (Subgroup.centralizer ({z} : Set Gmat))
  -- dc11a2f2
  hcover : ∀ t ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
    t * t = 1 → t ≠ 1 → t ≠ w →
    5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({t} : Set Gmat))
  hO : ∀ K : Subgroup Gmat,
    K ≤ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat) →
    (∀ c ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
      ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
    Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({z} : Set Gmat), k * g = g * k
  hsq : ∀ f ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
    orderOf f = 4 → IsConj w (f ^ 2) ∨ IsConj v (f ^ 2)

/-- `Gmat` is finite. -/
theorem finite_Gmat' : Finite Gmat :=
  Nat.finite_of_card_ne_zero (by
    rw [CFSG.YGroups.Y443.natCard_Gmat_eq_monsterOrder]; norm_num [monsterOrder])

/-- **C5B master theorem**: all four consumers of the C(5B) route from the explicit data. -/
theorem C5B_master (D : C5BData) :
    Nat.card (Subgroup.centralizer ({xFiveB} : Set Gmat)) = 5 ^ 7 * 1209600 ∧
    CFSG.LeanEval.Ore.M.L5B.H_5B_prime_stmt ∧ CFSG.LeanEval.Ore.M.L5B.H_5B_2C_stmt ∧
    CFSG.LeanEval.Ore.M.CgL5B := by
  haveI : Finite Gmat := finite_Gmat'
  have hG : Gmat = CFSG.Monster.Griess.AutO := CFSG.YGroups.Y443.Gmat_eq_AutO_of_stroth
  have ht5 : CFSG.LeanEval.Ore.M.Is5A CFSG.LeanEval.Ore.M.t5A :=
    CFSG.LeanEval.Ore.M.pick_spec CFSG.LeanEval.Ore.M.M_ex5A_proof
  have hfiveA : ∀ y : Gmat, orderOf y = 5 → InvertedByTwoA y →
      IsConj CFSG.LeanEval.Ore.M.t5A y := fun y hy hI =>
    CFSG.LeanEval.Ore.M.L5B.fiveA_conj ht5.1 hy ht5.2 hI
  have hcardz := card_centralizer_of_z co1FiveInputs hG D.z D.w D.a D.b D.hz5 D.hwz D.haz D.hbz
    D.hw D.hw1 D.hwc D.hab D.h7 D.hCwge D.hcover D.hO D.hVa D.hVb D.hVab D.hlow
  have hzw : D.z * D.w = D.w * D.z := (Subgroup.mem_centralizer_singleton_iff.1 D.hwz).symm
  have hCwle := card_inf_le_Gmat' hG D.w D.z D.hwc D.hz5 hzw D.h7
  have hCweq : Nat.card ↥(Subgroup.centralizer ({D.z} : Set Gmat) ⊓
      Subgroup.centralizer ({D.w} : Set Gmat)) = 6048000 := le_antisymm hCwle D.hCwge
  have hzx := isConj_xFiveB_pow_of_card CFSG.LeanEval.Ore.M.t5A hfiveA
    CFSG.LeanEval.Ore.M.L5B.h5class_holds D.x5a D.y11 D.hx5a D.hI D.hy11 D.hcomm D.z D.hz5 hcardz
  have hcard := card_centralizer_xFiveB_of_data co1FiveInputs hG CFSG.LeanEval.Ore.M.t5A hfiveA
    CFSG.LeanEval.Ore.M.L5B.h5class_holds D.x5a D.y11 D.hx5a D.hI D.hy11 D.hcomm D.z D.w D.a D.b
    D.hz5 D.hwz D.haz D.hbz D.hw D.hw1 D.hwc D.hab D.h7 D.hCwge D.hcover D.hO D.hVa D.hVb D.hVab
    D.hlow
  have hnot : ¬ IsConj tGmat xGmat := fun h => not_isConj_xGmat_tGmat h.symm
  have h5p := h5Bprime_of_card hcard
  have h5c : CFSG.LeanEval.Ore.M.L5B.H_5B_2C_stmt :=
    h5B2C_of_structure D.z D.w D.v D.hz5 hzx hcardz hCweq D.hwc D.hv D.hsq hnot
  exact ⟨hcard, h5p, h5c, CFSG.LeanEval.Ore.M.L5B.cgL5B_holds h5p h5c
    CFSG.LeanEval.Ore.M.L5B.h5class_holds⟩

end CFSG.LeanEval.Ore.M.C5B
