module

public import LeanEval.FiveTransitive.SLRadData
public import LeanEval.FiveTransitive.HeisRadV
public import CFSG.LieType.Chevalley.GraphFixedOrbitParametrization

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace E6Tw

abbrev Vec : Type := Fin TwistTag.E6.tag.rank → ℤ

/-- The highest root of `E6`. -/
@[expose] def theta : Vec := ![1, 2, 2, 3, 2, 1]

/-- The 20 roots of the radical of the highest-root parabolic other than the highest root. -/
@[expose] def rad : Fin 20 → Vec := ![
  ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 1, 1, 0], ![0, 1, 0, 1, 1, 1],
  ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 1, 0], ![0, 1, 1, 1, 1, 1], ![0, 1, 1, 2, 1, 0],
  ![0, 1, 1, 2, 1, 1], ![0, 1, 1, 2, 2, 1], ![1, 1, 1, 1, 0, 0], ![1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1], ![1, 1, 1, 2, 1, 0], ![1, 1, 1, 2, 1, 1], ![1, 1, 1, 2, 2, 1],
  ![1, 1, 2, 2, 1, 0], ![1, 1, 2, 2, 1, 1], ![1, 1, 2, 2, 2, 1], ![1, 1, 2, 3, 2, 1]]

/-- `β ↦ θ - β`. -/
@[expose] def par : Fin 20 → Fin 20 := ![19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- the graph automorphism on the indices. -/
@[expose] def rho : Fin 20 → Fin 20 :=
  ![0, 1, 4, 10, 2, 5, 11, 7, 13, 16, 3, 6, 12, 8, 14, 17, 9, 15, 18, 19]

theorem isRoot_theta : IsRoot TwistTag.E6.tag theta := by
  rw [isRoot_iff_cert]; decide +kernel

theorem isRoot_rad : ∀ i, IsRoot TwistTag.E6.tag (rad i) := by
  intro i
  rw [isRoot_iff_cert]
  revert i
  decide +kernel

theorem par_par : ∀ i, par (par i) = i := by decide

theorem par_ne : ∀ i, par i ≠ i := by decide

theorem rho_rho : ∀ i, rho (rho i) = i := by decide

theorem rho_par : ∀ i, rho (par i) = par (rho i) := by decide

theorem rad_add_par : ∀ i, rad i + rad (par i) = theta := by
  intro i
  funext j
  revert i j
  decide +kernel

theorem not_isRoot_add : ∀ i j, j ≠ par i → ¬ IsRoot TwistTag.E6.tag (rad i + rad j) := by
  intro i j h hr
  rw [isRoot_iff_cert] at hr
  revert i j
  decide +kernel

theorem not_isRoot_add_theta : ∀ i, ¬ IsRoot TwistTag.E6.tag (rad i + theta) := by
  intro i hr
  rw [isRoot_iff_cert] at hr
  revert i
  decide +kernel

theorem rad_injective : Function.Injective rad := by
  intro i j
  revert i j
  decide +kernel

theorem rad_ne_theta : ∀ i, rad i ≠ theta := by decide +kernel

theorem rad_one : ∀ i, rad i ⟨1, by decide⟩ = 1 := by decide +kernel

theorem theta_one : theta ⟨1, by decide⟩ = 2 := by decide +kernel

theorem rad_nonneg : ∀ i k, 0 ≤ rad i k := by decide +kernel

theorem rad_ne_neg {i j : Fin 20} : rad i ≠ - rad j := by
  intro h
  have h1 := congrFun h ⟨1, by decide⟩
  have h2 := rad_one i
  have h3 := rad_one j
  simp only [Pi.neg_apply] at h1
  omega

theorem rad_ne_neg_theta : ∀ i, rad i ≠ - theta := by
  intro i h
  have h1 := congrFun h ⟨1, by decide⟩
  have h2 := rad_one i
  have h3 := theta_one
  simp only [Pi.neg_apply] at h1
  omega

theorem rad_height_pos : ∀ i, 0 < height (rad i) := by decide +kernel

theorem theta_height_pos : 0 < height theta := by decide +kernel

end E6Tw

section Comm

open E6Tw

variable {R : Type} [CommRing R]

attribute [local instance] commutatorElement

theorem commute_pinnedX_same_E6 (α : Fin TwistTag.E6.tag.rank → ℤ) (c d : R) :
    Commute (pinnedX TwistTag.E6.tag R α c) (pinnedX TwistTag.E6.tag R α d) := by
  show _ * _ = _ * _
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

theorem commute_pinnedX_rad_E6 {i j : Fin 20} (h : j ≠ par i) (c d : R) :
    Commute (pinnedX TwistTag.E6.tag R (rad i) c) (pinnedX TwistTag.E6.tag R (rad j) d) := by
  by_cases hij : i = j
  · subst hij; exact commute_pinnedX_same_E6 _ c d
  · exact (simply_laced_root_commutator_unit.{0} TwistTag.E6.tag (Or.inr (Or.inl rfl))
      (isRoot_rad i) (isRoot_rad j) (fun e => hij (rad_injective e)) rad_ne_neg).2
      (not_isRoot_add i j h) R _ (mem_rootSubgroup.2 ⟨c, rfl⟩) _ (mem_rootSubgroup.2 ⟨d, rfl⟩)

theorem commute_pinnedX_rad_theta_E6 (i : Fin 20) (c d : R) :
    Commute (pinnedX TwistTag.E6.tag R (rad i) c) (pinnedX TwistTag.E6.tag R theta d) :=
  (simply_laced_root_commutator_unit.{0} TwistTag.E6.tag (Or.inr (Or.inl rfl))
      (isRoot_rad i) isRoot_theta (rad_ne_theta i) (rad_ne_neg_theta i)).2
      (not_isRoot_add_theta i) R _ (mem_rootSubgroup.2 ⟨c, rfl⟩) _ (mem_rootSubgroup.2 ⟨d, rfl⟩)

/-- the structure constant of the pair `(rad i, rad (par i))`. -/
@[expose] noncomputable def cstE (i : Fin 20) : ℤ :=
  commConst TwistTag.E6.tag (rad i) (rad (par i)) (1, 1)

theorem comm_unit_E6 (i : Fin 20) :
    (cstE i = 1 ∨ cstE i = -1) ∧ ∀ (R : Type) [CommRing R] (c d : R),
      ⁅pinnedX TwistTag.E6.tag R (rad i) c, pinnedX TwistTag.E6.tag R (rad (par i)) d⁆ =
        pinnedX TwistTag.E6.tag R (rad i + rad (par i)) ((cstE i : R) * c * d) :=
  (simply_laced_root_commutator_unit.{0} TwistTag.E6.tag (Or.inr (Or.inl rfl))
      (isRoot_rad i) (isRoot_rad (par i)) (fun e => par_ne i (rad_injective e).symm)
      rad_ne_neg).1 (by rw [rad_add_par]; exact isRoot_theta)

theorem cstE_unit (i : Fin 20) : cstE i = 1 ∨ cstE i = -1 := (comm_unit_E6 i).1

theorem comm_pinnedX_rad_par_E6 (i : Fin 20) (c d : R) :
    ⁅pinnedX TwistTag.E6.tag R (rad i) c, pinnedX TwistTag.E6.tag R (rad (par i)) d⁆ =
      pinnedX TwistTag.E6.tag R theta ((cstE i : R) * c * d) := by
  rw [(comm_unit_E6 i).2 R c d, rad_add_par]

end Comm

end CFSG.Applications.LeanEval.FiveTransitive
