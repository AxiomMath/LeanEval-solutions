module

public import LeanEval.Ore.Lie.ReeF4.Assembly
public import LeanEval.Ore.Lie.ReeF4.Coord.Group
public import CFSG.LieType.Simplicity.ReeLarge
public import LeanEval.Ore.Lie.ReeF4.Gauss.RepCellProof
public import LeanEval.Ore.Lie.ReeF4.Gauss.Defs0
public import LeanEval.Ore.Lie.ReeF4.Gauss.H2Final2

/-!
# ²F₄ Gauss step: sorried skeleton

`U = reeUnipPart`, `V = w₀ U w₀⁻¹`, `H = reeTorusPart`.  The Gauss decomposition up to conjugacy is
split as in the untwisted `Lie/F4/Gauss*` pipeline:

* **S1** (big cell): a Bruhat element `ẇ b` (`w ≠ 1`) is conjugate into `V · H · U`.
* **S2** (torus part): a non-Borel element of `V · H · U` is conjugate into `V · U`.

`V · U` is conjugate to `U · V` by an element of `U`, which gives `ree4_gauss_cell` (in `Core`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree CFSG.LieType.Simplicity
  CFSG.LeanEval.Ore.Ree4

variable {m : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

/-- **(R) [sorried; Γ-level BN-pair fact].** Every Weyl representative has a unipotent translate in
the opposite big cell `V · B`.  Paper proof (as untwisted `GaussCell.exists_unip_mul_rep_cell_all`,
branch `leaneval/ore_conjecture-x-F4-gauss`): `ẇ ∈ B ẇ₀ B · B ẇ₀ B` (`R(w) ⊆ R(w₀)R(w₀)`),
so `ẇ = u₁ t₁ ẇ₀ b₁' b₂ ẇ₀ b₂'`; write `b₁' b₂ = t₂ u₂`; then
`u₁⁻¹ ẇ = (t₁ · ẇ₀t₂ẇ₀⁻¹) · (ẇ₀ u₂ ẇ₀⁻¹) · (ẇ₀² b₂')` with `ẇ₀² ∈ H`, giving `∈ H V B = V B`.
Needs the Γ-level inclusion `R(w) ⊆ R(w₀)R(w₀)` (Tits-system axiom for `Γ`, `W = D₁₆`) and
`ẇ₀² ∈ H`. -/
theorem ree4_rep_cell
    {w : WeylGroup ReeTag.F4.tag} (hw : w ∈ ReeTag.F4.relWeylRee) :
    ∃ u ∈ reeUnipPart ReeTag.F4 K m, ∃ v ∈ reeF4V m K, ∃ β ∈ reeBorelPart ReeTag.F4 K m,
      u * nrepFixed ReeTag.F4 K m hw = v * β :=
  CFSG.LeanEval.Ore.RepCell.rep_cell_aux (K := K) (m := m) ⟨w, hw⟩

/-- **[sorried, small]** `ẇ ∉ B` for `w ≠ 1` (disjointness of the fixed Bruhat cells,
`disjoint_reeFixedBruhatCell`). -/
theorem nrepFixed_not_mem_B {w : WeylGroup ReeTag.F4.tag} (hw : w ∈ ReeTag.F4.relWeylRee)
    (hw1 : w ≠ 1) (b : reeFixed ReeTag.F4 K m) (hb : b ∈ reeBorelPart ReeTag.F4 K m) :
    nrepFixed ReeTag.F4 K m hw * b ≠ 1 := by
  intro h
  exact hw1 (congrArg Subtype.val
    (CFSG.SectionRank.LargeRee.eq_one_of_mul_relNrepHom_mul_eq_one (K := K) (a := m) ⟨w, hw⟩
      (one_mem _) hb (by rw [one_mul]; exact h)))

/-- **(S1) [proved from (R)].** Big cell step: `ẇ b` is conjugate into `V · B`. -/
theorem ree4_gauss_bigcell
    {w : WeylGroup ReeTag.F4.tag} (hw : w ∈ ReeTag.F4.relWeylRee)
    (b : reeFixed ReeTag.F4 K m) (hb : b ∈ reeBorelPart ReeTag.F4 K m) :
    ∃ c v β : reeFixed ReeTag.F4 K m, v ∈ reeF4V m K ∧ β ∈ reeBorelPart ReeTag.F4 K m ∧
      c * (nrepFixed ReeTag.F4 K m hw * b) * c⁻¹ = v * β := by
  obtain ⟨u, hu, v, hv, β, hβ, h⟩ := ree4_rep_cell (m := m) (K := K) hw
  refine ⟨u, v, β * b * u⁻¹, hv, mul_mem (mul_mem hβ hb) (inv_mem (reeUnip_le_reeBorel hu)), ?_⟩
  calc u * (nrepFixed ReeTag.F4 K m hw * b) * u⁻¹ = (u * nrepFixed ReeTag.F4 K m hw) * b * u⁻¹ := by
        group
    _ = _ := by rw [h]; group

/-- **(S2a) [sorried] — H2′ for `²F₄`.**  Every nontrivial element of `V · B` has a conjugate
`v t u` (`v ∈ V`, `t` torus, `u = ucElt x` with `SimpleNeU x`).  Templates: untwisted
`exists_conj_cell_simple_ne` (branches `-h2-base`, `-h2-char23`). -/
theorem ree4_h2 (hm : 2 ≤ m) (hK : Nat.card K = 2 ^ (2 * m + 1))
    {v β : reeFixed ReeTag.F4 K m} (hv : v ∈ reeF4V m K) (hβ : β ∈ reeBorelPart ReeTag.F4 K m)
    (h1 : v * β ≠ 1) :
    ∃ (c v' t' : reeFixed ReeTag.F4 K m) (x : Fin 12 → K), v' ∈ reeF4V m K ∧
      t' ∈ reeTorusPart ReeTag.F4 K m ∧ SimpleNeU x ∧
      c * (v * β) * c⁻¹ = v' * t' * Ree4.ucElt hK x :=
  ree4_h2_main hm hK hv hβ h1

end CFSG.LeanEval.Ore
