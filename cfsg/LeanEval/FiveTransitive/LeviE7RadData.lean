module

public import LeanEval.FiveTransitive.LeviRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

namespace LeviE7Rad

/-- The highest root of the subsystem `{v | v k = 0}`. -/
@[expose] def rho : Fin Tag.E7.rank → ℤ := ![0, 1, 1, 2, 2, 2, 1]

/-- The roots of the radical of the highest-root parabolic of the Levi other than the highest root. -/
@[expose] def rad : Fin 16 → Fin Tag.E7.rank → ℤ := ![
  ![0, 0, 0, 0, 0, 1, 0],
  ![0, 0, 0, 0, 0, 1, 1],
  ![0, 0, 0, 0, 1, 1, 0],
  ![0, 0, 0, 0, 1, 1, 1],
  ![0, 0, 0, 1, 1, 1, 0],
  ![0, 0, 0, 1, 1, 1, 1],
  ![0, 0, 1, 1, 1, 1, 0],
  ![0, 0, 1, 1, 1, 1, 1],
  ![0, 1, 0, 1, 1, 1, 0],
  ![0, 1, 0, 1, 1, 1, 1],
  ![0, 1, 1, 1, 1, 1, 0],
  ![0, 1, 1, 1, 1, 1, 1],
  ![0, 1, 1, 2, 1, 1, 0],
  ![0, 1, 1, 2, 1, 1, 1],
  ![0, 1, 1, 2, 2, 1, 0],
  ![0, 1, 1, 2, 2, 1, 1]]

/-- The involution `β ↦ ρ - β`. -/
@[expose] def par : Fin 16 → Fin 16 := ![15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- The Levi node `k`: the Levi has the roots `v` with `v k = 0`. -/
@[expose] def lnode : Fin Tag.E7.rank := ⟨0, by decide⟩

/-- The marker node `m` of the Levi: `ρ m = 2`. -/
@[expose] def mnode : Fin Tag.E7.rank := ⟨5, by decide⟩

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

theorem bound : ∀ v, IsRoot Tag.E7 v → v lnode = 0 → v mnode ≤ 2 ∧ (v mnode = 2 → v = rho) := by
  intro v hv
  rw [isRoot_iff_cert] at hv
  obtain ⟨m, hm, rfl⟩ := hv
  revert m
  decide +kernel

end LeviE7Rad

/-- The Levi radical data of `E7`. -/
abbrev leviE7Data : LeviRadData Tag.E7 where
  n := 16
  k := LeviE7Rad.lnode
  m := LeviE7Rad.mnode
  k_ne := by decide +kernel
  rad := LeviE7Rad.rad
  rho := LeviE7Rad.rho
  par := LeviE7Rad.par
  isRoot_rad := LeviE7Rad.isRoot_rad
  isRoot_rho := LeviE7Rad.isRoot_rho
  rad_k := by decide +kernel
  rho_k := by decide +kernel
  rad_m := by decide +kernel
  rho_m := by decide +kernel
  rad_nonneg := by decide +kernel
  rho_nonneg := by decide +kernel
  rad_injective := LeviE7Rad.rad_injective
  rad_add_par := by decide +kernel
  par_involutive := by decide +kernel
  par_ne := by decide +kernel
  bound := LeviE7Rad.bound
  cartan_rho := by decide +kernel
  constBound := rfl

/-- **Orbit bound for the `D6`-Levi of `E7(q)`.**  If the highest root group of the Levi
(the root group of (0, 1, 1, 2, 2, 2, 1)) acts faithfully on a finite set, some orbit of the Levi has size at least `|F|^9`. -/
theorem e7_levi_orbit_ge {F : Type} [Field F] [Fintype F] {Ω : Type} [Finite Ω]
    [MulAction (Levi Tag.E7 LeviE7Rad.lnode F) Ω]
    (hfaithZ : ∀ c : F, (∀ y : Ω, leviE7Data.zL F (Multiplicative.ofAdd c) • y = y) →
      c = 0) :
    ∃ y : Ω, Fintype.card F ^ 9 ≤ (MulAction.orbit (Levi Tag.E7 LeviE7Rad.lnode F) y).ncard :=
  leviE7Data.orbit_ge hfaithZ

end CFSG.Applications.LeanEval.FiveTransitive
