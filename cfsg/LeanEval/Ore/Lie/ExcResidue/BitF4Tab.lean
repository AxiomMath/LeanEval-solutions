module

public import LeanEval.Ore.Lie.ExcResidue.BitF4Claim
public import LeanEval.Ore.Lie.ExcResidue.BitLevels2
public import LeanEval.Ore.Lie.ExcResidue.RootModel.ClaimF4

/-!
# The F4(3) descent table (WP3)

`tabF4_ZMod3`: the finite kernel-checked table `TabStmt Tag.F4 (ZMod 3) m L0 L1 L2` for
`2 ≤ m ≤ 11`, from the executable `RootModule` model (`RootModel/ClaimF4.lean`, 46,664 tuple
witnesses checked in the kernel).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

theorem wl_one_eq_weight (a : Label Tag.F4) : wl Tag.F4 1 a = (Label.weight a : ℝ) := by
  rw [wl, gradeBy_phiS, phiS_one]
  cases a <;> simp [labelWt, Label.weight, height]

theorem tabF4_ZMod3 : ∀ m : ℕ, 2 ≤ m → m ≤ 11 → ∃ L0 L1 L2 : List (Fin Tag.F4.rank → ℤ),
    L0.Nodup ∧ L1.Nodup ∧ L2.Nodup ∧
    (∀ α, α ∈ L0 ↔ IsRoot Tag.F4 α ∧ height α = m) ∧
    (∀ α, α ∈ L1 ↔ IsRoot Tag.F4 α ∧ height α = (m + 1 : ℕ)) ∧
    (∀ α, α ∈ L2 ↔ IsRoot Tag.F4 α ∧ height α = (m + 2 : ℕ)) ∧
    TabStmt Tag.F4 (ZMod 3) m L0 L1 L2 := by
  intro m h2 h11
  obtain ⟨L0, L1, L2, n0, n1, n2, m0, m1, m2, raw⟩ := RM.tabF4 m h2 h11
  refine ⟨L0, L1, L2, n0, n1, n2, m0, m1, m2, ?_⟩
  intro c0 c1 c2 hnz
  obtain ⟨i, w, a, b, hab, hgap, hne⟩ := raw c0 c1 c2 hnz
  refine ⟨i, w, a, b, hab, ?_, hne⟩
  rw [wl_one_eq_weight, wl_one_eq_weight]
  exact_mod_cast hgap

end CFSG.LeanEval.Ore.ExcResidue
