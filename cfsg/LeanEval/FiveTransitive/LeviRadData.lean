module

public import CFSG.LieType.Chevalley.RootCommutator
public import LeanEval.FiveTransitive.SLRadData

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- Combinatorial data of the Heisenberg radical of the highest-root parabolic of a simply laced
subsystem `{v | v k = 0}` of the root system of type `τ` (the Levi factor of a parabolic of `τ`):
`rho` is the highest root of the subsystem, `m` the node of the subsystem with `rho m = 2`
(`⟨β, ρ∨⟩ = β m` for subsystem roots `β`), and `rad i` are the `n` further roots of the subsystem
with `β m = 1`, with the involution `β ↦ ρ - β`. -/
structure LeviRadData (τ : Tag) where
  n : ℕ
  k : Fin τ.rank
  m : Fin τ.rank
  k_ne : k ≠ m
  rad : Fin n → Fin τ.rank → ℤ
  rho : Fin τ.rank → ℤ
  par : Fin n → Fin n
  isRoot_rad : ∀ i, IsRoot τ (rad i)
  isRoot_rho : IsRoot τ rho
  rad_k : ∀ i, rad i k = 0
  rho_k : rho k = 0
  rad_m : ∀ i, rad i m = 1
  rho_m : rho m = 2
  rad_nonneg : ∀ i j, 0 ≤ rad i j
  rho_nonneg : ∀ j, 0 ≤ rho j
  rad_injective : Function.Injective rad
  rad_add_par : ∀ i, rad i + rad (par i) = rho
  par_involutive : ∀ i, par (par i) = i
  par_ne : ∀ i, par i ≠ i
  bound : ∀ v, IsRoot τ v → v k = 0 → v m ≤ 2 ∧ (v m = 2 → v = rho)
  cartan_rho : ∑ l, τ.cartan m l * rho l = 1
  constBound : commConstBound τ = 1

end CFSG.Applications.LeanEval.FiveTransitive

