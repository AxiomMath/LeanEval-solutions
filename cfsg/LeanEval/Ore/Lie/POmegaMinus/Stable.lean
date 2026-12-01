module

public import Mathlib.GroupTheory.Commutator.Basic
public import LeanEval.Ore.Lie.POmegaMinus.Embed

/-!
# Ω⁻ is normalised by the isometry group, and its commutator set is stable under conjugation
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

theorem conj_mem_omega (m : ℕ) (K : Type) [Field K] (b c : K)
    {o : Matrix.GeneralLinearGroup (Idx m) K} (ho : o ∈ Iso m K b c)
    {g : Matrix.GeneralLinearGroup (Idx m) K} (hg : g ∈ OmegaM m K b c) :
    o * g * o⁻¹ ∈ OmegaM m K b c := by
  have hle : (⁅Iso m K b c, Iso m K b c⁆).map (MulAut.conj o).toMonoidHom ≤
      ⁅Iso m K b c, Iso m K b c⁆ := by
    rw [Subgroup.map_commutator]
    have : (Iso m K b c).map (MulAut.conj o).toMonoidHom ≤ Iso m K b c := by
      rintro _ ⟨x, hx, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ho hx) (Subgroup.inv_mem _ ho)
    exact Subgroup.commutator_mono this this
  rw [omega_eq] at hg ⊢
  exact hle ⟨g, hg, by simp⟩

/-- The commutator set of Ω is stable under conjugation by the isometry group. -/
theorem conj_mem_commutatorSet (m : ℕ) (K : Type) [Field K] (b c : K)
    {o : Matrix.GeneralLinearGroup (Idx m) K} (ho : o ∈ Iso m K b c)
    {g : OmegaM m K b c} (hg : g ∈ commutatorSet (OmegaM m K b c)) :
    ∃ g' ∈ commutatorSet (OmegaM m K b c), (g' : Matrix.GeneralLinearGroup (Idx m) K) = o * g * o⁻¹ := by
  obtain ⟨x, y, rfl⟩ := mem_commutatorSet_iff.1 hg
  let x' : OmegaM m K b c := ⟨o * x * o⁻¹, conj_mem_omega m K b c ho x.2⟩
  let y' : OmegaM m K b c := ⟨o * y * o⁻¹, conj_mem_omega m K b c ho y.2⟩
  refine ⟨x' * y' * x'⁻¹ * y'⁻¹, mem_commutatorSet_iff.2 ⟨x', y', rfl⟩, ?_⟩
  simp [x', y', commutatorElement_def, mul_assoc]

end CFSG.LeanEval.Ore.OmegaMinus
