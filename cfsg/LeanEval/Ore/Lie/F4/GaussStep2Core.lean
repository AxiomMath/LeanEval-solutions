module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Group
public import LeanEval.Ore.Lie.F4.AdjointRegular
public import CFSG.Adapters.TauCetiExceptional.BigCellOp
public import CFSG.Adapters.TauCetiExceptional.BigCellBruhat
public import LeanEval.Ore.Lie.F4.GaussH1b
public import LeanEval.Ore.Lie.F4.GaussH2

/-!
# STEP 2, abstract reduction: torus part of a `U⁺`-conjugate

Pure group theory.  If `g = v t u` (`v ∈ N`, `t` normalising `P`, `u ∈ P`) and `y ∈ P` with
`y v = v' t' u'` (`v' ∈ N`, `t'` normalising `P`, `u' ∈ P`), then
`y g y⁻¹ = v' (t' t) u''` with `u'' ∈ P`: the torus part of the conjugate is `t' t`,
where `t'` is the torus part of `y v`.  (Dually for conjugation by `N`.)
-/

public section

namespace CFSG.LeanEval.Ore.Chev

theorem conj_torus_part {G : Type*} [Group G] (P : Subgroup G) {v v' t t' u u' y : G}
    (ht : ∀ x ∈ P, t⁻¹ * x * t ∈ P) (hu : u ∈ P) (hu' : u' ∈ P) (hy : y ∈ P)
    (hyv : y * v = v' * t' * u') :
    ∃ u'' ∈ P, y * (v * t * u) * y⁻¹ = v' * (t' * t) * u'' := by
  refine ⟨(t⁻¹ * u' * t) * u * y⁻¹, ?_, ?_⟩
  · exact mul_mem (mul_mem (ht u' hu') hu) (inv_mem hy)
  · calc y * (v * t * u) * y⁻¹ = (y * v) * t * u * y⁻¹ := by group
      _ = v' * t' * u' * t * u * y⁻¹ := by rw [hyv]
      _ = _ := by group

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell

variable {τ : Tag}

/-- H2' (genericisation): every non-central element has a conjugate in the cell
with all simple-root coordinates of the `U⁺` part `cp` nonzero. -/
theorem exists_conj_cell_simple_ne :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        bigCellDet (natMat τ K (g.1 : Module.End K (RootModule τ K))) ≠ 0 →
        ∃ (k : adjointGroup τ K) (cm cp : Fin (nPos τ) → K) (a : Fin τ.rank → Kˣ),
          SimpleNe cp ∧
          bigCellMat cm a cp =
            natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K)) := by
  obtain ⟨q₀, h⟩ := h2_main τ
  exact ⟨q₀, fun K _ _ hK g hg hΔ => h K hK g hg hΔ⟩

end CFSG.LeanEval.Ore.Chev
