module

public import LeanEval.FiveTransitive.LeviRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace LeviE8Rad

/-- The highest root of the subsystem `{v | v k = 0}`. -/
@[expose] def rho : Fin Tag.E8.rank → ℤ := ![2, 2, 3, 4, 3, 2, 1, 0]

/-- The roots of the radical of the highest-root parabolic of the Levi other than the highest root. -/
@[expose] def rad : Fin 32 → Fin Tag.E8.rank → ℤ := ![
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 1, 0, 0, 0, 0, 0],
  ![1, 0, 1, 1, 0, 0, 0, 0],
  ![1, 0, 1, 1, 1, 0, 0, 0],
  ![1, 0, 1, 1, 1, 1, 0, 0],
  ![1, 0, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 1, 0, 0, 0, 0],
  ![1, 1, 1, 1, 1, 0, 0, 0],
  ![1, 1, 1, 1, 1, 1, 0, 0],
  ![1, 1, 1, 1, 1, 1, 1, 0],
  ![1, 1, 1, 2, 1, 0, 0, 0],
  ![1, 1, 1, 2, 1, 1, 0, 0],
  ![1, 1, 1, 2, 1, 1, 1, 0],
  ![1, 1, 1, 2, 2, 1, 0, 0],
  ![1, 1, 1, 2, 2, 1, 1, 0],
  ![1, 1, 1, 2, 2, 2, 1, 0],
  ![1, 1, 2, 2, 1, 0, 0, 0],
  ![1, 1, 2, 2, 1, 1, 0, 0],
  ![1, 1, 2, 2, 1, 1, 1, 0],
  ![1, 1, 2, 2, 2, 1, 0, 0],
  ![1, 1, 2, 2, 2, 1, 1, 0],
  ![1, 1, 2, 2, 2, 2, 1, 0],
  ![1, 1, 2, 3, 2, 1, 0, 0],
  ![1, 1, 2, 3, 2, 1, 1, 0],
  ![1, 1, 2, 3, 2, 2, 1, 0],
  ![1, 1, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 3, 2, 1, 0, 0],
  ![1, 2, 2, 3, 2, 1, 1, 0],
  ![1, 2, 2, 3, 2, 2, 1, 0],
  ![1, 2, 2, 3, 3, 2, 1, 0],
  ![1, 2, 2, 4, 3, 2, 1, 0],
  ![1, 2, 3, 4, 3, 2, 1, 0]]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def par : Fin 32 → Fin 32 := ![31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The Levi node `k`: the Levi has the roots `v` with `v k = 0`. -/
@[expose] def lnode : Fin Tag.E8.rank := ⟨7, by decide⟩

/-- The marker node `m` of the Levi: `ρ m = 2`. -/
@[expose] def mnode : Fin Tag.E8.rank := ⟨0, by decide⟩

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

theorem bound : ∀ v, IsRoot Tag.E8 v → v lnode = 0 → v mnode ≤ 2 ∧ (v mnode = 2 → v = rho) := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

end LeviE8Rad

/-- The Levi radical data of `E8`. -/
abbrev leviE8Data : LeviRadData Tag.E8 where
  n := 32
  k := LeviE8Rad.lnode
  m := LeviE8Rad.mnode
  k_ne := by decide +kernel
  rad := LeviE8Rad.rad
  rho := LeviE8Rad.rho
  par := LeviE8Rad.par
  isRoot_rad := LeviE8Rad.isRoot_rad
  isRoot_rho := LeviE8Rad.isRoot_rho
  rad_k := by decide +kernel
  rho_k := by decide +kernel
  rad_m := by decide +kernel
  rho_m := by decide +kernel
  rad_nonneg := by decide +kernel
  rho_nonneg := by decide +kernel
  rad_injective := LeviE8Rad.rad_injective
  rad_add_par := by decide +kernel
  par_involutive := by decide +kernel
  par_ne := by decide +kernel
  bound := LeviE8Rad.bound
  cartan_rho := by decide +kernel
  constBound := rfl

/-- **Orbit bound for the `E7`-Levi of `E8(q)`.**  If the highest root group of the Levi
(the root group of (2, 2, 3, 4, 3, 2, 1, 0)) acts faithfully on a finite set, some orbit of the Levi has size at least `|F|^17`. -/
theorem e8_levi_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (Levi Tag.E8 LeviE8Rad.lnode F) Ω]
    (hfaithZ : ∀ c : F, (∀ y : Ω, leviE8Data.zL F (Multiplicative.ofAdd c) • y = y) →
      c = 0) :
    ∃ y : Ω, Fintype.card F ^ 17 ≤ (MulAction.orbit (Levi Tag.E8 LeviE8Rad.lnode F) y).ncard :=
  leviE8Data.orbit_ge hfaithZ

end CFSG.Applications.LeanEval.FiveTransitive
