module

public import CFSG.LieType.Chevalley.RootCommutator

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- Combinatorial data of the Heisenberg radical of the highest-root parabolic of a simply laced
type `τ`: the `n` roots `rad i` of the radical other than the highest root `rho`, with
`⟨β, ρ∨⟩ = β k` (`k` is the node adjacent to the extended node), and the involution
`β ↦ ρ - β`. -/
structure SLRadData (τ : Tag) where
  n : ℕ
  k : Fin τ.rank
  rad : Fin n → Fin τ.rank → ℤ
  rho : Fin τ.rank → ℤ
  par : Fin n → Fin n
  isRoot_rad : ∀ i, IsRoot τ (rad i)
  isRoot_rho : IsRoot τ rho
  rad_k : ∀ i, rad i k = 1
  rho_k : rho k = 2
  rad_nonneg : ∀ i j, 0 ≤ rad i j
  rho_nonneg : ∀ j, 0 ≤ rho j
  rad_injective : Function.Injective rad
  rad_add_par : ∀ i, rad i + rad (par i) = rho
  par_involutive : ∀ i, par (par i) = i
  par_ne : ∀ i, par i ≠ i
  bound : ∀ v, IsRoot τ v → v k ≤ 2 ∧ (v k = 2 → v = rho)
  cartan_rho : ∀ j, ∑ l, τ.cartan j l * rho l = if j = k then 1 else 0
  constBound : commConstBound τ = 1

end CFSG.Applications.LeanEval.FiveTransitive

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley

/-- Roots are the entries of the certificate list (handy for `decide`). -/
theorem isRoot_iff_cert (τ : Tag) {v : Fin τ.rank → ℤ} :
    IsRoot τ v ↔ ∃ m < τ.rootCertificate.roots.length, τ.rootCertificate.root m = v :=
  RootCertificate.isRoot_iff τ.rootCertificate_check

end CFSG.Applications.LeanEval.FiveTransitive
