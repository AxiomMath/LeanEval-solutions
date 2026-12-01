module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# CertKitBig: permutations, encodings, configuration, search (generic in the code type)

`Enc n X` encodes permutations of `Fin n` by codes of an arbitrary type `X` with digit extraction
(`dg x k = σ k`), composition, identity; `Cfg` is the search configuration with an arbitrary
labelling function `lab`; `Cfg.sub` is the depth-first search through the stabiliser chain.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitBig

open Equiv

variable {n m : ℕ} {X : Type}

/-- Permutations of `Fin n`, the ambient group of the certificate kit. -/
abbrev P (n : ℕ) := Perm (Fin n)

/-- Image of a point (junk `k` if out of range). -/
@[expose] def app (x : P n) (k : ℕ) : ℕ := if h : k < n then (x ⟨k, h⟩).val else k

/-- `app x k < n` for `k < n`. -/
theorem app_lt (x : P n) {k : ℕ} (hk : k < n) : app x k < n := by
  simp [app, hk]

/-- `app` is multiplicative: `app (x * y) k = app x (app y k)`. -/
theorem app_mul (x y : P n) (k : ℕ) : app (x * y) k = app x (app y k) := by
  by_cases hk : k < n
  · have h2 : app y k < n := app_lt y hk
    simp [app, hk, h2]
  · simp [app, hk]

/-- `app 1 k = k`. -/
theorem app_one (k : ℕ) : app (1 : P n) k = k := by
  by_cases hk : k < n <;> simp [app, hk]

/-- `app x⁻¹ (app x k) = k`. -/
theorem app_inv_app (x : P n) (k : ℕ) : app x⁻¹ (app x k) = k := by
  rw [← app_mul, inv_mul_cancel, app_one]

/-- `app x (app x⁻¹ k) = k`. -/
theorem app_app_inv (x : P n) (k : ℕ) : app x (app x⁻¹ k) = k := by
  rw [← app_mul, mul_inv_cancel, app_one]

/-- Permutations of `Fin n` agreeing under `app` on `k < n` are equal. -/
theorem eq_of_app {x y : P n} (h : ∀ k < n, app x k = app y k) : x = y := by
  refine Equiv.ext fun i => Fin.ext ?_
  have := h i.1 i.2
  simpa [app, i.2] using this

/-- An encoding of permutations of `Fin n` by codes of type `X`: digit extraction, composition and
identity computed on codes. -/
structure Enc (n : ℕ) (X : Type) where
  dg : X → ℕ → ℕ
  mc : X → X → X
  idC : X
  PR : X → P n → Prop
  dg_pr : ∀ {x σ}, PR x σ → ∀ {k}, k < n → dg x k = app σ k
  mc_pr : ∀ {x y σ τ}, PR x σ → PR y τ → PR (mc x y) (σ * τ)
  idC_pr : PR idC 1
  pr_unique : ∀ {x σ τ}, PR x σ → PR x τ → σ = τ

/-- Configuration of the stabiliser-chain search for a conjugator between permutations `g` and `g2` of `n` points, over an abstract encoding `E : Enc n X` of group elements: labelling, candidate lists `Ts`, power pairs and fixed-point data used to prune the search tree. -/
structure Cfg (n m : ℕ) (X : Type) where
  E : Enc n X
  /-- the (`G`-invariant) labelling of pairs of points, an arbitrary computable function -/
  lab : ℕ → ℕ → ℕ
  /-- candidate children of the node `x` at level `i` (may depend on the node: forced levels) -/
  Ts : ℕ → X → List X
  /-- number of exponents `e < ord` checked by the pair-label conditions (powers of `cg`, `cg2` are
  obtained by iterating `E.dg`, never stored) -/
  ord : ℕ
  cg : X
  cg2 : X
  /-- Fixed-point sets of powers `(Fix g^e, Fix g2^e)` for the profile pruning. -/
  FX : List (List ℕ × List ℕ)
  /-- Bits per label in the profile power sums (counts must be `< 2 ^ FXs`). -/
  FXs : ℕ

/-- Label profile of a point list seen from the point `q`. -/
@[expose] def Cfg.hs (c : Cfg n m X) (l : List ℕ) (q : ℕ) : ℕ :=
  (l.map fun z => 2 ^ (c.FXs * c.lab z q)).sum

/-- One exponent of the pair-label condition: `gk = [g^e k]_{k ≤ i}`, `hk = [g2^e (y k)]_{k ≤ i}`,
`ys = [y k]_{k ≤ i}` (all as lists indexed from `0`). -/
@[expose] def Cfg.chk (c : Cfg n m X) (i : ℕ) (ys gk hk : List ℕ) : Bool :=
  (List.range (i + 1)).all fun k =>
    c.lab (gk.getD i 0) k == c.lab (hk.getD i 0) (ys.getD k 0) &&
    c.lab (gk.getD k 0) i == c.lab (hk.getD k 0) (ys.getD i 0)

/-- The exponent loop: advance both lists by one application of `cg`, `cg2` per exponent. -/
@[expose] def Cfg.loopE (c : Cfg n m X) (i : ℕ) (ys : List ℕ) : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => true
  | e + 1, gk, hk =>
    c.chk i ys gk hk && c.loopE i ys e (gk.map (c.E.dg c.cg)) (hk.map (c.E.dg c.cg2))

/-- Necessary condition on the images of the first `i + 1` base points: the digits of the child
node `x ∘ t` (computed lazily as `dg x (dg t j)`); the pair-label condition for the exponents
`e < ord`, powers obtained by iteration. -/
@[expose] def Cfg.condK (c : Cfg n m X) (i : ℕ) (x t : X) : Bool :=
  (c.FX.all fun fp => c.hs fp.2 (c.E.dg x (c.E.dg t i)) == c.hs fp.1 i) &&
  c.loopE i ((List.range (i + 1)).map fun k => c.E.dg x (c.E.dg t k)) c.ord
    (List.range (i + 1)) ((List.range (i + 1)).map fun k => c.E.dg x (c.E.dg t k))

/-- Leaf test: the element `x` conjugates `g` to `g2` on the first `m` points. -/
@[expose] def Cfg.leafK (c : Cfg n m X) (x : X) : Bool :=
  (List.range m).all fun j => c.E.dg x (c.E.dg c.cg j) == c.E.dg c.cg2 (c.E.dg x j)

/-- Number of leaves of the search tree below the node `x` at level `i` (remaining depth `r`) surviving the pruning test `condK` and the leaf test. -/
@[expose] def Cfg.sub (c : Cfg n m X) : ℕ → ℕ → X → ℕ
  | 0, _, x => if c.leafK x then 1 else 0
  | r + 1, i, x => ((c.Ts i x).map fun t =>
      if c.condK i x t then c.sub r (i + 1) (c.E.mc x t) else 0).sum

/-! ### Semantics -/

/-- Semantic version of `condK` (for all exponents); `L` is the `G`-invariant labelling. -/
@[expose] def CondP (L : ℕ → ℕ → ℕ) (g g2 y : P n) (i : ℕ) : Prop :=
  ∀ e : ℕ, ∀ k ≤ i,
    L (app (g ^ e) i) k = L (app (g2 ^ e) (app y i)) (app y k) ∧
    L (app (g ^ e) k) i = L (app (g2 ^ e) (app y k)) (app y i)

/-- Semantic version of the fixed-point profile condition at base point `i`. -/
@[expose] def FixP (s : ℕ) (L : ℕ → ℕ → ℕ) (g g2 y : P n) (i : ℕ) : Prop :=
  ∀ e : ℕ, ∑ z ∈ (Finset.range n).filter (fun z => app (g2 ^ e) z = z), 2 ^ (s * L z (app y i)) =
    ∑ z ∈ (Finset.range n).filter (fun z => app (g ^ e) z = z), 2 ^ (s * L z i)

/-- `y` conjugates `g` to `g2` on the first `m` points. -/
@[expose] def LeafP (m : ℕ) (g g2 y : P n) : Prop := ∀ j < m, app y (app g j) = app g2 (app y j)

/-- `y` is good for `(g, g2)`: it satisfies the label and fixed-point-profile conditions at each base point and conjugates `g` to `g2` on the first `m` points. -/
@[expose] def Good (m s : ℕ) (L : ℕ → ℕ → ℕ) (g g2 y : P n) : Prop :=
  (∀ i < m, CondP L g g2 y i ∧ FixP s L g g2 y i) ∧ LeafP m g g2 y

/-- Semantic hypotheses on a search configuration for `(g, g2)` in `Gp`: the power pairs and fixed-point data are genuine, labels are `Gp`-invariant, the candidate lists lie in `Gp` and cover each coset level, and the first `m` points form a base of `Gp`. -/
structure Setup (Gp : Subgroup (P n)) (g g2 : P n) (c : Cfg n m X) : Prop where
  hmn : m ≤ n
  FX_spec : ∀ fp ∈ c.FX, ∃ e : ℕ, fp.1.Nodup ∧ fp.2.Nodup ∧ (∀ y ∈ fp.1, y < n) ∧
    (∀ y ∈ fp.2, y < n) ∧ (∀ y < n, (y ∈ fp.1 ↔ app (g ^ e) y = y)) ∧
    (∀ y < n, (y ∈ fp.2 ↔ app (g2 ^ e) y = y))
  cg_pr : c.E.PR c.cg g
  cg2_pr : c.E.PR c.cg2 g2
  lab_inv : ∀ σ ∈ Gp, ∀ p q, p < n → q < n → c.lab (app σ p) (app σ q) = c.lab p q
  Ts_mem : ∀ i < m, ∀ x, ∀ t ∈ c.Ts i x, ∃ τ ∈ Gp, c.E.PR t τ
  /-- every transporter `y` agreeing with the partial product `x` below level `i` has its level-`i`
  component among the candidates `Ts i xc` of the node `xc` of `x` -/
  cover : ∀ i < m, ∀ x ∈ Gp, ∀ xc, c.E.PR xc x → ∀ y ∈ Gp, y * g = g2 * y →
    (∀ j < i, app y j = app x j) →
    ∃ τ ∈ Gp, ∃ t ∈ c.Ts i xc, c.E.PR t τ ∧ (∀ j < i, app τ j = j) ∧ app τ i = app (x⁻¹ * y) i
  base : ∀ x ∈ Gp, (∀ j < m, app x j = j) → x = 1

end CFSG.LeanEval.Ore.CertKitBig
