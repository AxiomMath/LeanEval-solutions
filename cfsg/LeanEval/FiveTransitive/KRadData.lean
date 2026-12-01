module

public import LeanEval.FiveTransitive.SLRadFinal
public import LeanEval.FiveTransitive.LeviRadFinal

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps

/-- Combinatorial data for the group `K = E · L` inside the adjoint group of type `τ`
(simply laced, `E7` or `E8`): `E` is the radical of the highest-root parabolic of `τ`
(`D`, with `k` the node adjacent to the extended node) and `L` the Levi subgroup of the node `k`,
containing the Levi radical data `D'`.  `lev` enumerates the roots `δ` with `δ k = 0`. -/
structure KRadData (τ : Tag) where
  D : SLRadData τ
  D' : LeviRadData τ
  hk : D'.k = D.k
  hτ : τ = .E7 ∨ τ = .E8
  N : ℕ
  lev : Fin N → Fin τ.rank → ℤ
  lev_isRoot : ∀ a, IsRoot τ (lev a)
  lev_k : ∀ a, lev a D.k = 0
  lev_complete : ∀ v, IsRoot τ v → v D.k = 0 → ∃ a, lev a = v
  /-- every root `v` with `v k = 1` is one of the `rad i`. -/
  rad_complete : ∀ v, IsRoot τ v → v D.k = 1 → ∃ i, D.rad i = v
  /-- two distinct weights are separated by a Levi root: `rad i + δ` is a weight but `rad j + δ`
  is not. -/
  sep : ∀ i j, i ≠ j → ∃ a, (∃ i', D.rad i' = D.rad i + lev a) ∧ ¬∃ j', D.rad j' = D.rad j + lev a
  /-- the weight graph is connected. -/
  conn : ∀ i i', Relation.ReflTransGen (fun i i' => ∃ a, D.rad i' = D.rad i + lev a) i i'
  /-- all Levi roots are reached from the highest Levi root `ρ'` by simple reflections in the
  nodes `≠ k`: an enumeration in which every root is `ρ'` or the reflection of an earlier one. -/
  chain : ∀ a : Fin N, lev a = D'.rho ∨
    ∃ j : Fin τ.rank, j ≠ D.k ∧ ∃ b : Fin N, b < a ∧ lev a = reflect τ j (lev b)
  hn : D'.n / 2 + 1 ≤ D.n / 2
  hn2 : 2 ≤ D.n

end CFSG.Applications.LeanEval.FiveTransitive
