module

public import LeanEval.Ore.Sporadic.MLoc.C5B.Asm7
public import LeanEval.Ore.Sporadic.MLoc.C5B.HmatT
public import CFSG.HardMathSupport.Dickson.I271.SporGenR3Aux.TabMFiveNoCompK

/-!
# C(5B), final glue (C5B-F): `|C(xFiveB)| = 5^7·1209600` from explicit data, and `H_5B_prime`
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

open CFSG.HardMathSupport.Dickson.I271 CFSG.HardMathSupport.Dickson.I271.TabMFive
  CFSG.Monster CFSG.Monster.Generated CFSG.Monster.Existence CFSG.Monster.Griess CFSG.Monster.GMS

section Generic

variable {X : Type*} [Group X]

/-- Conjugate elements have centralisers of equal order. -/
theorem card_centralizer_of_isConj {a b : X} (h : IsConj a b) :
    Nat.card (Subgroup.centralizer ({a} : Set X)) = Nat.card (Subgroup.centralizer ({b} : Set X)) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  refine Nat.card_congr ((MulAut.conj c).toEquiv.subtypeEquiv fun x => ?_)
  simp only [Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe,
    MulAut.conj_apply]
  rw [← hc]
  constructor
  · intro hx
    calc c * x * c⁻¹ * (c * a * c⁻¹) = c * (x * a) * c⁻¹ := by group
      _ = c * (a * x) * c⁻¹ := by rw [hx]
      _ = c * a * c⁻¹ * (c * x * c⁻¹) := by group
  · intro hx
    calc x * a = c⁻¹ * (c * x * c⁻¹ * (c * a * c⁻¹)) * c := by group
      _ = c⁻¹ * (c * a * c⁻¹ * (c * x * c⁻¹)) * c := by rw [hx]
      _ = a * x := by group

/-- Commutation is preserved and reflected by a group automorphism. -/
theorem commute_iff_map (e : X ≃* X) {a b : X} : Commute a b ↔ Commute (e a) (e b) :=
  ⟨fun h => h.map e, fun h => by simpa using h.map e.symm⟩

/-- Intersection of centralisers has the same order after conjugating by an element centralising `z`. -/
theorem card_inf_conj_of_mem (z w g : X) (hg : g ∈ Subgroup.centralizer ({z} : Set X)) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({g * w * g⁻¹} : Set X)) =
      Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X)) := by
  have hgz : Commute g z := Subgroup.mem_centralizer_singleton_iff.1 hg
  have hez : (MulAut.conj g⁻¹) z = z := by
    simp only [MulAut.conj_apply, inv_inv]
    calc g⁻¹ * z * g = g⁻¹ * (z * g) := by group
      _ = g⁻¹ * (g * z) := by rw [← hgz.eq]
      _ = z := by group
  have hew : (MulAut.conj g⁻¹) (g * w * g⁻¹) = w := by
    simp only [MulAut.conj_apply, inv_inv]; group
  refine Nat.card_congr ((MulAut.conj g⁻¹).toEquiv.subtypeEquiv fun x => ?_)
  simp only [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff, MulEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  have h1 := commute_iff_map (MulAut.conj g⁻¹) (a := x) (b := z)
  have h2 := commute_iff_map (MulAut.conj g⁻¹) (a := x) (b := g * w * g⁻¹)
  rw [hez] at h1
  rw [hew] at h2
  exact and_congr h1 h2

/-- Isolation of `w`: if `|C(z) ∩ C(w)| = 6048000` and every other involution `t` of `C(z) ∩ C(w)` has `5⁴ ∣ |C(z) ∩ C(t)|`, then any conjugate of `w` by `C(z)` commuting with `w` equals `w`. -/
theorem hiso_of_hcover (z w : X) (hw : w * w = 1) (hw1 : w ≠ 1)
    (hwz : w ∈ Subgroup.centralizer ({z} : Set X))
    (hCw : Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X)) =
      6048000)
    (hcover : ∀ t ∈ Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({w} : Set X),
      t * t = 1 → t ≠ 1 → t ≠ w →
      5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set X) ⊓ Subgroup.centralizer ({t} : Set X))) :
    ∀ g ∈ Subgroup.centralizer ({z} : Set X),
      (g * w * g⁻¹) * w = w * (g * w * g⁻¹) → g * w * g⁻¹ = w := by
  intro g hg hcomm
  by_contra hne
  have hgz : Commute g z := Subgroup.mem_centralizer_singleton_iff.1 hg
  have hwz' : Commute w z := Subgroup.mem_centralizer_singleton_iff.1 hwz
  have htz : g * w * g⁻¹ ∈ Subgroup.centralizer ({z} : Set X) :=
    Subgroup.mem_centralizer_singleton_iff.2 ((hgz.mul_left hwz').mul_left hgz.inv_left)
  have htw : g * w * g⁻¹ ∈ Subgroup.centralizer ({w} : Set X) :=
    Subgroup.mem_centralizer_singleton_iff.2 hcomm
  have ht2 : (g * w * g⁻¹) * (g * w * g⁻¹) = 1 := by
    calc (g * w * g⁻¹) * (g * w * g⁻¹) = g * (w * w) * g⁻¹ := by group
      _ = 1 := by rw [hw]; group
  have ht1 : g * w * g⁻¹ ≠ 1 := by
    intro h
    apply hw1
    calc w = g⁻¹ * (g * w * g⁻¹) * g := by group
      _ = 1 := by rw [h]; group
  have h5 := hcover _ ⟨htz, htw⟩ ht2 ht1 hne
  rw [card_inf_conj_of_mem z w g hg, hCw] at h5
  omega

end Generic

section GmatGlue

/-- data for a `v′`-type involution `x` (2B, commuting with `z`) of `C(z)`: the isolation 5-power
and the lower bound on its centraliser in `C(z) ⊓ C(w)` -/
structure V4Hyp (z w x : Gmat) : Prop where
  conj : IsConj x xGmat
  sq : x * x = 1
  comm : z * x = x * z
  five : 5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
    Subgroup.centralizer ({x} : Set Gmat))
  lower : 19200 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
    Subgroup.centralizer ({w} : Set Gmat) ⊓ Subgroup.centralizer ({x} : Set Gmat))

/-- Ratio bound `|C(z) ∩ C(x)| ≤ 25 · |C(z) ∩ C(w) ∩ C(x)|` for `x` satisfying `V4Hyp z w x`, using the `Co1` input package. -/
theorem ratio_of_V4Hyp (h : Co1FiveInputs) (hG : Gmat = AutO) (z w x : Gmat)
    (hz5 : orderOf z = 5) (hwc : IsConj w xGmat) (hzw : z * w = w * z)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hCwge : 6048000 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hx : V4Hyp z w x) :
    Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({x} : Set Gmat)) ≤
      25 * Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat) ⊓
        Subgroup.centralizer ({x} : Set Gmat)) := by
  have := card_inf_le_480000_Gmat h hG ⟨w, z, hwc, hz5, hzw, h7, hCwge⟩ x z hx.conj hz5
    hx.comm (by simpa using hx.five)
  have h2 := hx.lower
  omega

/-- **C5B-F core.** `|C(z)| = 5^7·1209600` for `z` of order 5 in `Gmat`, from the explicit data. -/
theorem card_centralizer_of_z [Finite Gmat] (h : Co1FiveInputs) (hG : Gmat = AutO)
    (z w a b : Gmat) (hz5 : orderOf z = 5)
    (hwz : w ∈ Subgroup.centralizer ({z} : Set Gmat))
    (haz : a ∈ Subgroup.centralizer ({z} : Set Gmat))
    (hbz : b ∈ Subgroup.centralizer ({z} : Set Gmat))
    (hw : w * w = 1) (hw1 : w ≠ 1) (hwc : IsConj w xGmat) (hab : a * b = b * a)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hCwge : 6048000 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hcover : ∀ t ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
      t * t = 1 → t ≠ 1 → t ≠ w →
      5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
        Subgroup.centralizer ({t} : Set Gmat)))
    (hO : ∀ K : Subgroup Gmat,
      K ≤ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat) →
      (∀ c ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
        ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
      Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({z} : Set Gmat), k * g = g * k)
    (hVa : V4Hyp z w a) (hVb : V4Hyp z w b) (hVab : V4Hyp z w (a * b))
    (hlow : 5 ^ 7 * 1209600 ≤ Nat.card (Subgroup.centralizer ({z} : Set Gmat))) :
    Nat.card (Subgroup.centralizer ({z} : Set Gmat)) = 5 ^ 7 * 1209600 := by
  have hzw : z * w = w * z := (Subgroup.mem_centralizer_singleton_iff.1 hwz).symm
  have hCwle := card_inf_le_Gmat' hG w z hwc hz5 hzw h7
  have hCweq : Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)) = 6048000 := le_antisymm hCwle hCwge
  exact card_centralizer_of_data z w a b hwz haz hbz hw hw1 hVa.sq hVb.sq hab
    (hiso_of_hcover z w hw hw1 hwz hCweq hcover) hO hCwle
    (ratio_of_V4Hyp h hG z w a hz5 hwc hzw h7 hCwge hVa)
    (ratio_of_V4Hyp h hG z w b hz5 hwc hzw h7 hCwge hVb)
    (ratio_of_V4Hyp h hG z w (a * b) hz5 hwc hzw h7 hCwge hVab) hlow

/-- Order of the centraliser of any element conjugate to `xFiveB`. -/
theorem card_centralizer_xFiveB_of_conj {z : Gmat} (hz : IsConj xFiveB z)
    (hcard : Nat.card (Subgroup.centralizer ({z} : Set Gmat)) = 5 ^ 7 * 1209600) :
    Nat.card (Subgroup.centralizer ({xFiveB} : Set Gmat)) = 5 ^ 7 * 1209600 :=
  (card_centralizer_of_isConj hz).trans hcard

/-- `H_5B_prime` (as stated in `L5B/Inputs.lean`) from the order of the 5B centraliser -/
theorem h5Bprime_of_card
    (hcard : Nat.card (Subgroup.centralizer ({xFiveB} : Set Gmat)) = 5 ^ 7 * 1209600) :
    ∀ z y : Gmat, IsConj xFiveB z → z * y = y * z →
      orderOf y ∈ ({17, 19, 23, 29, 31, 41, 47, 59, 71} : Finset ℕ) → False := by
  intro z y hz hzy hy
  have h1 : Nat.card (Subgroup.centralizer ({z} : Set Gmat)) = 5 ^ 7 * 1209600 :=
    (card_centralizer_of_isConj hz).symm.trans hcard
  have hyc : y ∈ Subgroup.centralizer ({z} : Set Gmat) :=
    Subgroup.mem_centralizer_singleton_iff.2 hzy.symm
  have hd := orderOf_dvd_natCard (⟨y, hyc⟩ : Subgroup.centralizer ({z} : Set Gmat))
  rw [Subgroup.orderOf_mk, h1] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with h | h | h | h | h | h | h | h | h <;> rw [h] at hd <;> omega

section Class

open CFSG.HardMathSupport.Timmesfeld.SporadicBalance

/-- `z` is conjugate to a power of `xFiveB`: its centraliser order excludes 11, so it is not 5A
(a 5A element commutes with an element of order 11). -/
theorem isConj_xFiveB_pow_of_card (t5 : Gmat)
    (hfiveA : ∀ y : Gmat, orderOf y = 5 → InvertedByTwoA y → IsConj t5 y)
    (h5class : ∀ y : Gmat, orderOf y = 5 → ¬ IsConj t5 y → ∃ k, IsConj (xFiveB ^ k) y)
    (x5a y11 : Gmat) (hx5a : orderOf x5a = 5) (hI : InvertedByTwoA x5a)
    (hy11 : orderOf y11 = 11) (hcomm : x5a * y11 = y11 * x5a)
    (z : Gmat) (hz5 : orderOf z = 5)
    (hcard : Nat.card (Subgroup.centralizer ({z} : Set Gmat)) = 5 ^ 7 * 1209600) :
    ∃ k, IsConj (xFiveB ^ k) z := by
  refine h5class z hz5 fun hconj => ?_
  have h1 : IsConj z x5a := hconj.symm.trans (hfiveA x5a hx5a hI)
  have h2 := card_centralizer_of_isConj h1
  have hyc : y11 ∈ Subgroup.centralizer ({x5a} : Set Gmat) :=
    Subgroup.mem_centralizer_singleton_iff.2 hcomm.symm
  have hd := orderOf_dvd_natCard (⟨y11, hyc⟩ : Subgroup.centralizer ({x5a} : Set Gmat))
  rw [Subgroup.orderOf_mk, hy11, ← h2, hcard] at hd
  omega

/-- For `x` of order 5 and `5 ∤ k`, `C(x ^ k) = C(x)`. -/
theorem centralizer_pow_eq_of_orderOf_five {x : Gmat} (hx : orderOf x = 5) {k : ℕ}
    (hk : ¬ 5 ∣ k) :
    Subgroup.centralizer ({x ^ k} : Set Gmat) = Subgroup.centralizer ({x} : Set Gmat) := by
  have hcop : Nat.Coprime k (orderOf x) := by
    rw [hx]; exact (Nat.Prime.coprime_iff_not_dvd (by decide)).2 hk |>.symm
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  ext y
  simp only [Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    rw [← hm]
    exact (Commute.pow_right (show Commute y (x ^ k) from h) m).eq
  · intro h
    exact (Commute.pow_right (show Commute y x from h) k).eq

/-- The element `xFiveB` has order `5`. -/
theorem orderOf_xFiveB : orderOf xFiveB = 5 := by
  obtain ⟨P, -, h5, -⟩ := sylowData_xFiveB
  exact h5

/-- **C5B-F.** `|C(xFiveB)| = 5^7·1209600` from the explicit data of the DLP 5B element `z`
(not assumed conjugate to `xFiveB`) and an explicit 5A / order-11 witness. -/
theorem card_centralizer_xFiveB_of_data [Finite Gmat] (h : Co1FiveInputs) (hG : Gmat = AutO)
    (t5 : Gmat)
    (hfiveA : ∀ y : Gmat, orderOf y = 5 → InvertedByTwoA y → IsConj t5 y)
    (h5class : ∀ y : Gmat, orderOf y = 5 → ¬ IsConj t5 y → ∃ k, IsConj (xFiveB ^ k) y)
    (x5a y11 : Gmat) (hx5a : orderOf x5a = 5) (hI : InvertedByTwoA x5a)
    (hy11 : orderOf y11 = 11) (hcomm : x5a * y11 = y11 * x5a)
    (z w a b : Gmat) (hz5 : orderOf z = 5)
    (hwz : w ∈ Subgroup.centralizer ({z} : Set Gmat))
    (haz : a ∈ Subgroup.centralizer ({z} : Set Gmat))
    (hbz : b ∈ Subgroup.centralizer ({z} : Set Gmat))
    (hw : w * w = 1) (hw1 : w ≠ 1) (hwc : IsConj w xGmat) (hab : a * b = b * a)
    (h7 : 7 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hCwge : 6048000 ≤ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
      Subgroup.centralizer ({w} : Set Gmat)))
    (hcover : ∀ t ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
      t * t = 1 → t ≠ 1 → t ≠ w →
      5 ^ 4 ∣ Nat.card ↥(Subgroup.centralizer ({z} : Set Gmat) ⊓
        Subgroup.centralizer ({t} : Set Gmat)))
    (hO : ∀ K : Subgroup Gmat,
      K ≤ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat) →
      (∀ c ∈ Subgroup.centralizer ({z} : Set Gmat) ⊓ Subgroup.centralizer ({w} : Set Gmat),
        ∀ k ∈ K, c * k * c⁻¹ ∈ K) →
      Odd (Nat.card K) → ∀ k ∈ K, ∀ g ∈ Subgroup.centralizer ({z} : Set Gmat), k * g = g * k)
    (hVa : V4Hyp z w a) (hVb : V4Hyp z w b) (hVab : V4Hyp z w (a * b))
    (hlow : 5 ^ 7 * 1209600 ≤ Nat.card (Subgroup.centralizer ({z} : Set Gmat))) :
    Nat.card (Subgroup.centralizer ({xFiveB} : Set Gmat)) = 5 ^ 7 * 1209600 := by
  have hz := card_centralizer_of_z h hG z w a b hz5 hwz haz hbz hw hw1 hwc hab h7 hCwge hcover hO
    hVa hVb hVab hlow
  obtain ⟨k, hk⟩ := isConj_xFiveB_pow_of_card t5 hfiveA h5class x5a y11 hx5a hI hy11 hcomm z hz5 hz
  have hk5 : ¬ 5 ∣ k := by
    intro hd
    obtain ⟨j, rfl⟩ := hd
    have h1 : xFiveB ^ (5 * j) = 1 := by
      rw [pow_mul, ← orderOf_xFiveB, pow_orderOf_eq_one, one_pow]
    rw [h1] at hk
    have : z = 1 := isConj_one_left.1 hk.symm
    rw [this, orderOf_one] at hz5
    exact absurd hz5 (by decide)
  rw [← centralizer_pow_eq_of_orderOf_five orderOf_xFiveB hk5]
  exact (card_centralizer_of_isConj hk).trans hz

end Class

end GmatGlue

end CFSG.LeanEval.Ore.M.C5B
