module

public import LeanEval.FiveTransitive.SLRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace E7Rad

/-- The highest root of `E7`. -/
@[expose] def rho : Fin Tag.E7.rank → ℤ := ![2, 2, 3, 4, 3, 2, 1]

/-- The roots of the radical of the highest-root parabolic other than the highest root. -/
@[expose] def rad : Fin 32 → Fin Tag.E7.rank → ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0],
  ![1, 0, 1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0],
  ![1, 1, 1, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 0],
  ![1, 1, 1, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1],
  ![1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 1, 0],
  ![1, 1, 2, 3, 2, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1],
  ![1, 2, 2, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 1],
  ![1, 2, 2, 3, 2, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1],
  ![1, 2, 2, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1]]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def par : Fin 32 → Fin 32 := ![31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The node adjacent to the extended node. -/
@[expose] def node : Fin Tag.E7.rank := ⟨0, by decide⟩

theorem isRoot_rad : ∀ i, IsRoot Tag.E7 (rad i) := by
  intro i
  rw [isRoot_iff_cert]
  revert i
  decide +kernel

theorem isRoot_rho : IsRoot Tag.E7 rho := by
  rw [isRoot_iff_cert]
  decide +kernel

theorem rad_injective : Function.Injective rad := by
  intro i j
  revert i j
  decide +kernel

theorem bound : ∀ v, IsRoot Tag.E7 v → v node ≤ 2 ∧ (v node = 2 → v = rho) := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

end E7Rad

/-- The radical data of `E7`. -/
@[expose] def e7RadData : SLRadData Tag.E7 where
  n := 32
  k := E7Rad.node
  rad := E7Rad.rad
  rho := E7Rad.rho
  par := E7Rad.par
  isRoot_rad := E7Rad.isRoot_rad
  isRoot_rho := E7Rad.isRoot_rho
  rad_k := by decide +kernel
  rho_k := by decide +kernel
  rad_nonneg := by decide +kernel
  rho_nonneg := by decide +kernel
  rad_injective := E7Rad.rad_injective
  rad_add_par := by decide +kernel
  par_involutive := by decide +kernel
  par_ne := by decide +kernel
  bound := E7Rad.bound
  cartan_rho := by decide +kernel
  constBound := rfl

/-- **Orbit bound for `E7(q)`.**  Every faithful action of the adjoint group of type `E7` over
`F` on a finite set has an orbit of size at least `|F|^17`. -/
theorem e7_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.E7 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.E7 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 17 ≤ (MulAction.orbit (adjointGroup Tag.E7 F) y).ncard :=
  e7RadData.orbit_ge hfaith

end CFSG.Applications.LeanEval.FiveTransitive
