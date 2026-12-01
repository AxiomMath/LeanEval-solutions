module

public import LeanEval.Ore.Sporadic.J4.Loc.E23
public import LeanEval.Ore.Sporadic.J4.Loc.E7Fix5

/-!
# J4 local elements: prime-order representatives in `Hj = 2^11:M24`

* `x23 = xJ₀` (order 23): `orderOf_x23`, `x23_mem_Hj`, **`J4_card_centralizer_x23 : Nat.card (centralizer {x23}) = 23`**
  (`E23*.lean`; axioms propext/choice/Quot.sound).
* `x7 = xJ₁ · xJ₂⁻¹` (order 7, image in `M24` of cycle type `1³7³`, class `7A`; `x7⁻¹` is `7B`):
  `x7_mem_Hj`, `orderOf_x7` (`E7Basic`), **`J4_card_centralizer_x7_le : Nat.card (centralizer {x7}) ≤ 840`**
  (equality is true; `E7*.lean`) and the same for `x7⁻¹`; moreover `x7` is not `Hj`-conjugate to `x7⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.J4Loc

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2

/-- `|C(7A)| ≤ 840` (equality is true) -/
theorem J4_card_centralizer_x7_le : Nat.card (Subgroup.centralizer ({x7} : Set J)) ≤ 840 :=
  CertificateChecks.KernelJ4Count.card_centralizer_x7_le

theorem centralizer_inv_eq {G : Type*} [Group G] (x : G) :
    Subgroup.centralizer ({x⁻¹} : Set G) = Subgroup.centralizer ({x} : Set G) := by
  ext g
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact (Commute.inv_right_iff (a := g) (b := x))

/-- `|C(7B)| ≤ 840`: the centraliser of `x7⁻¹` is the centraliser of `x7` -/
theorem J4_card_centralizer_x7_inv_le : Nat.card (Subgroup.centralizer ({x7⁻¹} : Set J)) ≤ 840 := by
  rw [centralizer_inv_eq]
  exact J4_card_centralizer_x7_le

/-- `x7` and `x7⁻¹` are not conjugate in `Hj` -/
theorem J4_x7_not_hj_conj_inv : ¬ ∃ h ∈ Hj, h * x7 * h⁻¹ = x7⁻¹ := not_conj_x7_inv

end CFSG.LeanEval.Ore.J4Loc
