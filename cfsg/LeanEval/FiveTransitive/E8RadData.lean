module

public import LeanEval.FiveTransitive.SLRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace E8Rad

/-- The highest root of `E8`. -/
@[expose] def rho : Fin Tag.E8.rank → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

/-- The roots of the radical of the highest-root parabolic other than the highest root. -/
@[expose] def rad : Fin 56 → Fin Tag.E8.rank → ℤ := ![
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 0, 1, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 2, 1, 1],
  ![0, 1, 1, 2, 2, 2, 2, 1],
  ![1, 0, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 1, 1, 1, 1, 1],
  ![1, 1, 1, 2, 1, 1, 1, 1],
  ![1, 1, 1, 2, 2, 1, 1, 1],
  ![1, 1, 1, 2, 2, 2, 1, 1],
  ![1, 1, 1, 2, 2, 2, 2, 1],
  ![1, 1, 2, 2, 1, 1, 1, 1],
  ![1, 1, 2, 2, 2, 1, 1, 1],
  ![1, 1, 2, 2, 2, 2, 1, 1],
  ![1, 1, 2, 2, 2, 2, 2, 1],
  ![1, 1, 2, 3, 2, 1, 1, 1],
  ![1, 1, 2, 3, 2, 2, 1, 1],
  ![1, 1, 2, 3, 2, 2, 2, 1],
  ![1, 1, 2, 3, 3, 2, 1, 1],
  ![1, 1, 2, 3, 3, 2, 2, 1],
  ![1, 1, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 3, 2, 1, 1, 1],
  ![1, 2, 2, 3, 2, 2, 1, 1],
  ![1, 2, 2, 3, 2, 2, 2, 1],
  ![1, 2, 2, 3, 3, 2, 1, 1],
  ![1, 2, 2, 3, 3, 2, 2, 1],
  ![1, 2, 2, 3, 3, 3, 2, 1],
  ![1, 2, 2, 4, 3, 2, 1, 1],
  ![1, 2, 2, 4, 3, 2, 2, 1],
  ![1, 2, 2, 4, 3, 3, 2, 1],
  ![1, 2, 2, 4, 4, 3, 2, 1],
  ![1, 2, 3, 4, 3, 2, 1, 1],
  ![1, 2, 3, 4, 3, 2, 2, 1],
  ![1, 2, 3, 4, 3, 3, 2, 1],
  ![1, 2, 3, 4, 4, 3, 2, 1],
  ![1, 2, 3, 5, 4, 3, 2, 1],
  ![1, 3, 3, 5, 4, 3, 2, 1],
  ![2, 2, 3, 4, 3, 2, 1, 1],
  ![2, 2, 3, 4, 3, 2, 2, 1],
  ![2, 2, 3, 4, 3, 3, 2, 1],
  ![2, 2, 3, 4, 4, 3, 2, 1],
  ![2, 2, 3, 5, 4, 3, 2, 1],
  ![2, 2, 4, 5, 4, 3, 2, 1],
  ![2, 3, 3, 5, 4, 3, 2, 1],
  ![2, 3, 4, 5, 4, 3, 2, 1],
  ![2, 3, 4, 6, 4, 3, 2, 1],
  ![2, 3, 4, 6, 5, 3, 2, 1],
  ![2, 3, 4, 6, 5, 4, 2, 1],
  ![2, 3, 4, 6, 5, 4, 3, 1]]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def par : Fin 56 → Fin 56 := ![55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The node adjacent to the extended node. -/
@[expose] def node : Fin Tag.E8.rank := ⟨7, by decide⟩

theorem isRoot_rad : ∀ i, IsRoot Tag.E8 (rad i) := by
  intro i
  rw [isRoot_iff_cert]
  revert i
  decide +kernel

theorem isRoot_rho : IsRoot Tag.E8 rho := by
  rw [isRoot_iff_cert]
  decide +kernel

theorem rad_injective : Function.Injective rad := by
  intro i j
  revert i j
  decide +kernel

theorem bound : ∀ v, IsRoot Tag.E8 v → v node ≤ 2 ∧ (v node = 2 → v = rho) := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

end E8Rad

/-- The radical data of `E8`. -/
@[expose] def e8RadData : SLRadData Tag.E8 where
  n := 56
  k := E8Rad.node
  rad := E8Rad.rad
  rho := E8Rad.rho
  par := E8Rad.par
  isRoot_rad := E8Rad.isRoot_rad
  isRoot_rho := E8Rad.isRoot_rho
  rad_k := by decide +kernel
  rho_k := by decide +kernel
  rad_nonneg := by decide +kernel
  rho_nonneg := by decide +kernel
  rad_injective := E8Rad.rad_injective
  rad_add_par := by decide +kernel
  par_involutive := by decide +kernel
  par_ne := by decide +kernel
  bound := E8Rad.bound
  cartan_rho := by decide +kernel
  constBound := rfl

/-- **Orbit bound for `E8(q)`.**  Every faithful action of the adjoint group of type `E8` over
`F` on a finite set has an orbit of size at least `|F|^29`. -/
theorem e8_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (adjointGroup Tag.E8 F) Ω]
    (hfaith : ∀ g : adjointGroup Tag.E8 F, (∀ y : Ω, g • y = y) → g = 1) :
    ∃ y : Ω, Fintype.card F ^ 29 ≤ (MulAction.orbit (adjointGroup Tag.E8 F) y).ncard :=
  e8RadData.orbit_ge hfaith

end CFSG.Applications.LeanEval.FiveTransitive
