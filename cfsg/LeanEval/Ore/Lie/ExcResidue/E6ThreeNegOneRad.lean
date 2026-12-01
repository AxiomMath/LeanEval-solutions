module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeNegOneData
public import LeanEval.Ore.Lie.ExcResidue.E6ThreeBridge

/-!
# `ṅ_β` maps the radical of the `A5` parabolic into the opposite radical, and centralises `π(SL₆)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue

/-- the Weyl element of the highest root, over `𝔽₃` -/
@[expose] def nB : ModGL Tag.E6 (ZMod 3) := nRefl Tag.E6 (ZMod 3) uE6 iE6

theorem nB_mem : nB ∈ adjointGroup Tag.E6 (ZMod 3) := nRefl_mem uE6 iE6

theorem nB_conj_pinnedX_levi {α : Fin Tag.E6.rank → ℤ} (hα : IsRoot Tag.E6 α)
    (h1 : α ⟨1, by decide⟩ = 0) (c : ZMod 3) :
    nB * pinnedX Tag.E6 (ZMod 3) α c * nB⁻¹ = pinnedX Tag.E6 (ZMod 3) α c := by
  obtain ⟨hu, himg, hσ, hs⟩ := levi_fixed_E6 α (mem_rootFinset.2 hα) h1
  have hα' : IsRoot Tag.E6 (preE6 α) := isRoot_wordImage _ hα
  have := nRefl_conj_pinnedX (K := ZMod 3) uE6 iE6 hα' hu hσ c
  rw [nB, this]
  have e : wordImage Tag.E6 uE6 (reflect Tag.E6 iE6 (preE6 α)) = α := himg
  rw [e, hs]
  simp

theorem nB_conj_pinnedX_rad {α : Fin Tag.E6.rank → ℤ} (hα : IsRoot Tag.E6 α)
    (h1 : 1 ≤ α ⟨1, by decide⟩) (c : ZMod 3) :
    ∃ c' : ZMod 3, nB * pinnedX Tag.E6 (ZMod 3) α c * nB⁻¹ =
      pinnedX Tag.E6 (ZMod 3) (imgE6 α) c' := by
  obtain ⟨hu, -, hσ⟩ := rad_swap_E6 α (mem_rootFinset.2 hα) h1
  have hα' : IsRoot Tag.E6 (preE6 α) := isRoot_wordImage _ hα
  exact ⟨_, nRefl_conj_pinnedX (K := ZMod 3) uE6 iE6 hα' hu hσ c⟩

end CFSG.LeanEval.Ore.ExcResidue.E6Three
