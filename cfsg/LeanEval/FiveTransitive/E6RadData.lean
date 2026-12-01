module

public import LeanEval.FiveTransitive.SLRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace E6Rad

/-- The highest root of `E6`. -/
@[expose] def rho : Fin Tag.E6.rank → ℤ := ![1, 2, 2, 3, 2, 1]

/-- The roots of the radical of the highest-root parabolic other than the highest root. -/
@[expose] def rad : Fin 20 → Fin Tag.E6.rank → ℤ := ![
  ![0, 1, 0, 0, 0, 0],
  ![0, 1, 0, 1, 0, 0],
  ![0, 1, 0, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1],
  ![0, 1, 1, 1, 0, 0],
  ![0, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 0],
  ![0, 1, 1, 2, 1, 1],
  ![0, 1, 1, 2, 2, 1],
  ![1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 0],
  ![1, 1, 1, 2, 1, 1],
  ![1, 1, 1, 2, 2, 1],
  ![1, 1, 2, 2, 1, 0],
  ![1, 1, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 1]]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def par : Fin 20 → Fin 20 := ![19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The node adjacent to the extended node. -/
@[expose] def node : Fin Tag.E6.rank := ⟨1, by decide⟩

theorem isRoot_rad : ∀ i, IsRoot Tag.E6 (rad i) := by
  intro i
  rw [isRoot_iff_cert]
  revert i
  decide +kernel

theorem isRoot_rho : IsRoot Tag.E6 rho := by
  rw [isRoot_iff_cert]
  decide +kernel

theorem rad_injective : Function.Injective rad := by
  intro i j
  revert i j
  decide +kernel

theorem bound : ∀ v, IsRoot Tag.E6 v → v node ≤ 2 ∧ (v node = 2 → v = rho) := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

end E6Rad

/-- The radical data of `E6`. -/
@[expose] def e6RadData : SLRadData Tag.E6 where
  n := 20
  k := E6Rad.node
  rad := E6Rad.rad
  rho := E6Rad.rho
  par := E6Rad.par
  isRoot_rad := E6Rad.isRoot_rad
  isRoot_rho := E6Rad.isRoot_rho
  rad_k := by decide +kernel
  rho_k := by decide +kernel
  rad_nonneg := by decide +kernel
  rho_nonneg := by decide +kernel
  rad_injective := E6Rad.rad_injective
  rad_add_par := by decide +kernel
  par_involutive := by decide +kernel
  par_ne := by decide +kernel
  bound := E6Rad.bound
  cartan_rho := by decide +kernel
  constBound := rfl

/-- **Orbit bound for `E6(q)`.**  Every faithful action of the adjoint group of type `E6` over
`F` on a finite set has an orbit of size at least `|F|^11`. -/
theorem e6_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.E6 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.E6 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 11 ≤ (MulAction.orbit (adjointGroup Tag.E6 F) y).ncard :=
  e6RadData.orbit_ge hfaith

end CFSG.Applications.LeanEval.FiveTransitive
