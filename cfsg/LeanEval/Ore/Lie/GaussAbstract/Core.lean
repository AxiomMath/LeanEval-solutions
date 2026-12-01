module

public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Field.Defs

/-!
# Abstract data for the Ellers–Gordeev torus-elimination iteration

`GaussCore G n A` packages what the untwisted iteration (`Lie/F4/GaussStep.lean`,
`GaussIter.lean` on `leaneval/ore_conjecture-gauss-step2`) uses of a split BN-pair with torus,
indexed by `n` *relative simple roots* `j : Fin n`, each with its own finite parameter field `A j`
(`F_q`, `F_{q³}`, ... for twisted groups).

Roles: `Pos`/`Neg` the unipotent radicals `U⁺`/`U⁻`, `Tor` the torus, `Adj` the ambient group in which
conjugators live, `x j`/`y j : A j → G` rank-one root elements, `tor j : (A j)ˣ → G` the coroot torus
elements, `Levi j` the rank-one Levi, `Rad j ⊲ U⁺` / `NegRad j ⊲ U⁻` the radicals of the minimal
parabolic and its opposite, `Hge m` the torus filtration (products of `tor l _`, `l ≥ m`).
-/

public section

namespace CFSG.LeanEval.Ore.GaussAbstract

/-- Abstract Gauss-decomposition data on a group `G` of rank `n`: positive, negative, torus and adjoint subgroups, together with the rank-one root subgroups over fields `A j`, subject to the axioms used by the Ellers–Gordeev argument. -/
structure GaussCore (G : Type*) [Group G] (n : ℕ) (A : Fin n → Type) [∀ j, Field (A j)] where
  Pos : Subgroup G
  Neg : Subgroup G
  Tor : Subgroup G
  Adj : Subgroup G
  Levi : Fin n → Subgroup G
  Rad : Fin n → Subgroup G
  NegRad : Fin n → Subgroup G
  Hge : ℕ → Subgroup G
  x : (j : Fin n) → A j → G
  y : (j : Fin n) → A j → G
  tor : (j : Fin n) → (A j)ˣ → G
  -- number of bad parameters of `A j` produced by the `k`-th coordinate dirt polynomials
  bad : Fin n → Fin n → ℕ
  -- additivity
  x_add : ∀ j a b, x j (a + b) = x j a * x j b
  y_add : ∀ j a b, y j (a + b) = y j a * y j b
  x_zero : ∀ j, x j 0 = 1
  y_zero : ∀ j, y j 0 = 1
  tor_mul : ∀ j a b, tor j (a * b) = tor j a * tor j b
  tor_one : ∀ j, tor j 1 = 1
  -- membership
  x_mem_pos : ∀ j a, x j a ∈ Pos
  y_mem_neg : ∀ j a, y j a ∈ Neg
  x_mem_levi : ∀ j a, x j a ∈ Levi j
  y_mem_levi : ∀ j a, y j a ∈ Levi j
  tor_mem_tor : ∀ j t, tor j t ∈ Tor
  tor_mem_hge : ∀ j t, tor j t ∈ Hge j.val
  tor_le_levi : ∀ j, Tor ≤ Levi j
  x_mem_adj : ∀ j a, x j a ∈ Adj
  y_mem_adj : ∀ j a, y j a ∈ Adj
  -- rank-one identity
  rank_one : ∀ j (b c : A j) (h : 1 + b * c ≠ 0),
    x j b * y j c = y j (c / (1 + b * c)) * tor j (Units.mk0 _ h) * x j (b / (1 + b * c))
  -- radicals
  rad_le_pos : ∀ j, Rad j ≤ Pos
  negrad_le_neg : ∀ j, NegRad j ≤ Neg
  conj_rad : ∀ j {u q}, u ∈ Levi j → q ∈ Rad j → u * q * u⁻¹ ∈ Rad j
  conj_negrad : ∀ j {u q}, u ∈ Levi j → q ∈ NegRad j → u * q * u⁻¹ ∈ NegRad j
  x_mem_rad : ∀ {j k}, k ≠ j → ∀ c, x k c ∈ Rad j
  pos_decomp : ∀ j {U}, U ∈ Pos → ∃ q ∈ Rad j, ∃ b, U = q * x j b
  neg_decomp : ∀ j {V}, V ∈ Neg → ∃ c, ∃ n ∈ NegRad j, V = y j c * n
  -- torus
  tor_comm : ∀ {a b}, a ∈ Tor → b ∈ Tor → a * b = b * a
  tor_conj : ∀ j {T}, T ∈ Tor →
    (∃ ε : (A j)ˣ, ∀ c, T * x j c * T⁻¹ = x j ((ε : A j) * c)) ∧
    (∃ ε : (A j)ˣ, ∀ c, T * y j c * T⁻¹ = y j ((ε : A j) * c))
  hge_le_tor : ∀ m, Hge m ≤ Tor
  hge_anti : ∀ {m m'}, m ≤ m' → Hge m' ≤ Hge m
  hge_top : Hge n = ⊥
  hge_decomp : ∀ j {t}, t ∈ Hge j.val → ∃ s : (A j)ˣ, ∃ T1 ∈ Hge (j.val + 1), t = tor j s * T1

end CFSG.LeanEval.Ore.GaussAbstract
