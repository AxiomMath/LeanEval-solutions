module

public import LeanEval.FiveTransitive.SLRadData
public import LeanEval.FiveTransitive.HeisRadV
public import CFSG.LieType.Chevalley.GraphFixedOrbitParametrization

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace D4Tw

/-- node indices `0, 1, 3` are the outer nodes, `2` the central node. -/
abbrev Vec : Type := Fin TwistTag.D4.tag.rank → ℤ

/-- The highest root `θ = (1,1,2,1)`. -/
@[expose] def theta : Vec := ![1, 1, 2, 1]

/-- the 8 roots of the radical of the highest-root parabolic other than `θ`:
`0 = e₂`, `1 = (1,1,1,1)` (both `ρ`-fixed); `2,3,4` the orbit `A`; `5,6,7` the orbit `B`. -/
@[expose] def rad : Fin 8 → Vec := ![
  ![0, 0, 1, 0], ![1, 1, 1, 1],
  ![1, 0, 1, 0], ![0, 1, 1, 0], ![0, 0, 1, 1],
  ![1, 1, 1, 0], ![0, 1, 1, 1], ![1, 0, 1, 1]]

/-- the involution `β ↦ θ - β` on the indices. -/
@[expose] def par : Fin 8 → Fin 8 := ![1, 0, 6, 7, 5, 4, 2, 3]

/-- the graph automorphism `ρ` on the indices. -/
@[expose] def rho : Fin 8 → Fin 8 := ![0, 1, 3, 4, 2, 6, 7, 5]

theorem isRoot_theta : IsRoot TwistTag.D4.tag theta := by
  rw [isRoot_iff_cert]; decide +kernel

theorem isRoot_rad : ∀ i, IsRoot TwistTag.D4.tag (rad i) := by
  intro i
  rw [isRoot_iff_cert]
  revert i
  decide +kernel

theorem par_par : ∀ i, par (par i) = i := by decide

theorem par_ne : ∀ i, par i ≠ i := by decide

theorem rad_add_par : ∀ i, rad i + rad (par i) = theta := by
  intro i
  funext j
  revert i j
  decide +kernel

theorem not_isRoot_add : ∀ i j, j ≠ par i → ¬ IsRoot TwistTag.D4.tag (rad i + rad j) := by
  intro i j h hr
  rw [isRoot_iff_cert] at hr
  revert i j
  decide +kernel

theorem not_isRoot_add_theta : ∀ i, ¬ IsRoot TwistTag.D4.tag (rad i + theta) := by
  intro i hr
  rw [isRoot_iff_cert] at hr
  revert i
  decide +kernel

theorem rad_injective : Function.Injective rad := by
  intro i j
  revert i j
  decide +kernel

theorem rad_ne_theta : ∀ i, rad i ≠ theta := by decide +kernel

theorem rad_nonneg : ∀ i k, 0 ≤ rad i k := by decide +kernel

theorem theta_nonneg : ∀ k, 0 ≤ theta k := by decide +kernel

theorem rad_two : ∀ i, rad i ⟨2, by decide⟩ = 1 := by decide +kernel

theorem theta_two : theta ⟨2, by decide⟩ = 2 := by decide +kernel

theorem rad_ne_neg {i j : Fin 8} : rad i ≠ - rad j := by
  intro h
  have h1 := congrFun h ⟨2, by decide⟩
  have h2 := rad_two i
  have h3 := rad_two j
  simp only [Pi.neg_apply] at h1
  omega

theorem rad_ne_neg_theta : ∀ i, rad i ≠ - theta := by
  intro i h
  have h1 := congrFun h ⟨2, by decide⟩
  have h2 := rad_two i
  have h3 := theta_two
  simp only [Pi.neg_apply] at h1
  omega

end D4Tw

section Comm

open D4Tw

variable {R : Type} [CommRing R]

attribute [local instance] commutatorElement

theorem commute_pinnedX_same (α : Fin TwistTag.D4.tag.rank → ℤ) (c d : R) :
    Commute (pinnedX TwistTag.D4.tag R α c) (pinnedX TwistTag.D4.tag R α d) := by
  show _ * _ = _ * _
  rw [← pinnedX_add, ← pinnedX_add, add_comm]

theorem commute_pinnedX_rad {i j : Fin 8} (h : j ≠ par i) (c d : R) :
    Commute (pinnedX TwistTag.D4.tag R (rad i) c) (pinnedX TwistTag.D4.tag R (rad j) d) := by
  by_cases hij : i = j
  · subst hij; exact commute_pinnedX_same _ c d
  · exact (simply_laced_root_commutator_unit.{0} TwistTag.D4.tag (Or.inl rfl)
      (isRoot_rad i) (isRoot_rad j) (fun e => hij (rad_injective e)) rad_ne_neg).2
      (not_isRoot_add i j h) R _ (mem_rootSubgroup.2 ⟨c, rfl⟩) _ (mem_rootSubgroup.2 ⟨d, rfl⟩)

theorem commute_pinnedX_rad_theta (i : Fin 8) (c d : R) :
    Commute (pinnedX TwistTag.D4.tag R (rad i) c) (pinnedX TwistTag.D4.tag R theta d) :=
  (simply_laced_root_commutator_unit.{0} TwistTag.D4.tag (Or.inl rfl)
      (isRoot_rad i) isRoot_theta (rad_ne_theta i) (rad_ne_neg_theta i)).2
      (not_isRoot_add_theta i) R _ (mem_rootSubgroup.2 ⟨c, rfl⟩) _ (mem_rootSubgroup.2 ⟨d, rfl⟩)

/-- the structure constant of the pair `(rad i, rad (par i))`. -/
@[expose] noncomputable def cst (i : Fin 8) : ℤ :=
  commConst TwistTag.D4.tag (rad i) (rad (par i)) (1, 1)

theorem comm_unit (i : Fin 8) :
    (cst i = 1 ∨ cst i = -1) ∧ ∀ (R : Type) [CommRing R] (c d : R),
      ⁅pinnedX TwistTag.D4.tag R (rad i) c, pinnedX TwistTag.D4.tag R (rad (par i)) d⁆ =
        pinnedX TwistTag.D4.tag R (rad i + rad (par i)) ((cst i : R) * c * d) :=
  (simply_laced_root_commutator_unit.{0} TwistTag.D4.tag (Or.inl rfl)
      (isRoot_rad i) (isRoot_rad (par i)) (fun e => par_ne i (rad_injective e).symm)
      rad_ne_neg).1 (by rw [rad_add_par]; exact isRoot_theta)

theorem cst_unit (i : Fin 8) : cst i = 1 ∨ cst i = -1 := (comm_unit i).1

theorem comm_pinnedX_rad_par (i : Fin 8) (c d : R) :
    ⁅pinnedX TwistTag.D4.tag R (rad i) c, pinnedX TwistTag.D4.tag R (rad (par i)) d⁆ =
      pinnedX TwistTag.D4.tag R theta ((cst i : R) * c * d) := by
  rw [(comm_unit i).2 R c d, rad_add_par]

end Comm


end CFSG.Applications.LeanEval.FiveTransitive
