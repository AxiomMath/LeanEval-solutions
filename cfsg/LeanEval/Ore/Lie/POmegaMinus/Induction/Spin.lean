module

public import LeanEval.Ore.Lie.POmegaMinus.Induction.Witt
public import LeanEval.Ore.Lie.POmegaMinus.Induction.Spin.One7

/-!
# Ω⁻ induction, sub-lemma S: `Ω⁻_{2m+4}` ∩ `embedGL(Iso_{2m+2})` = `embedGL(Ω⁻_{2m+2})`
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open CFSG.Open Matrix

/-- **S′** (compatibility of det / spinor norm / Dickson invariant with the block embedding). -/
theorem omega_of_embedGL (m : ℕ) (hm : 1 ≤ m) (K : Type) [Field K] [Finite K] (b c : K)
    (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0) (M : Matrix.GeneralLinearGroup (Idx m) K)
    (hM : M ∈ Iso m K b c) (h : embedGL m K M ∈ OmegaM (m + 1) K b c) : M ∈ OmegaM m K b c := by
  rcases Nat.eq_or_lt_of_le hm with rfl | h2
  · exact BlockData.omega_of_embed_one hbc M hM (lastData 1 K b c) h
  · exact (lastData m K b c).omega_of_embed_two_le (by omega) hbc M hM h

/-- converse: the block embedding maps `Ω⁻_{2m+2}` into `Ω⁻_{2m+4}` -/
theorem embedGL_mem_omega (m : ℕ) (K : Type) [Field K] (b c : K)
    (M : Matrix.GeneralLinearGroup (Idx m) K) (hM : M ∈ OmegaM m K b c) :
    embedGL m K M ∈ OmegaM (m + 1) K b c := by
  rw [omega_eq] at hM ⊢
  have hle : (⁅Iso m K b c, Iso m K b c⁆).map (embedGL m K) ≤ ⁅Iso (m + 1) K b c, Iso (m + 1) K b c⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono (map_iso_le m K b c) (map_iso_le m K b c)
  exact hle ⟨M, hM, rfl⟩

end CFSG.LeanEval.Ore.OmegaMinus
