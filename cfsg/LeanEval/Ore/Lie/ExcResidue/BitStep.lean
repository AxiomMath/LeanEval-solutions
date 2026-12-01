module

public import LeanEval.Ore.Lie.F4.GaussCell
public import LeanEval.Ore.Lie.F4.GaussH1
public import LeanEval.Ore.Lie.F4.GaussGeneric

/-!
# Refined Step 1: Gauss cell with one bit of control (exceptional residue, wave 2)

Statements (SORRIED; pieces: flip lemma at `q = 3`, pivot repair, `q = 2` parity case analysis).
Spike notes (94263063, branch `-x-rg-spike`, `numerics/exc-residue/onebit/`):

* The cell data of `k g k⁻¹ = v * t * u` is `bigCellMat cm a cp`; `a i = α_i(t)` (character values,
  `rootDiagUnit τ a`), `cm`, `cp` are the product coordinates of `U⁻` (conjugated by `nLong`) and `U⁺`.
* `cm` at the simple root `α_k` is the `X_{-α_{δ k}}`-coordinate of `v`, where `δ = -w₀` is the
  Dynkin symmetry (`id` for F4, E7, E8; `1↔6, 3↔5` for E6).
* `q = 2` parity bit at the node `j`: `v`'s coordinate at `-α_j` is nonzero iff `u`'s at `α_j` is,
  i.e. `cm (α_{δ j}) = cp (α_j)` (both in `𝔽_2`).
* `q = 3` square bit: `ϖ_j(t) = ∏ a_i ^ e_i` with `e` the `j`-th row of the inverse Cartan matrix
  (integral for F4, E8, and E6 at `j = 2`), is a square (`= 1` in `𝔽_3`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell CFSG.LeanEval.Ore.Chev

variable {τ : Tag} {K : Type} [Field K]

/-- Parity bit: the coordinate of `cm` at the simple root `α_k` equals that of `cp` at `α_j`. -/
@[expose] def ParBit (τ : Tag) (K : Type) [Field K] (k j : Fin τ.rank)
    (cm cp : Fin (nPos τ) → K) : Prop :=
  ∀ i i' : Fin (nPos τ), posRootEnum τ i = Pi.single k 1 → posRootEnum τ i' = Pi.single j 1 →
    cm i = cp i'

/-- Square bit: `∏ a_i ^ e_i` is a square. -/
@[expose] def SqBit (τ : Tag) (K : Type) [Field K] (e : Fin τ.rank → ℤ) (a : Fin τ.rank → Kˣ) :
    Prop :=
  IsSquare (∏ i, a i ^ e i)

/-- `e` gives the coweight coordinate `ϖ_j`: `∑ₗ eₗ C(i,l) = δ_{ij}` (so
`ϖ_j(α_i^∨(ν)) = ν ^ δ_{ij}`; the `j`-th column of the inverse Cartan matrix). -/
@[expose] def InvCartanRow (τ : Tag) (j : Fin τ.rank) (e : Fin τ.rank → ℤ) : Prop :=
  ∀ i, ∑ l, e l * τ.cartan i l = if i = j then 1 else 0

end CFSG.LeanEval.Ore.ExcResidue
