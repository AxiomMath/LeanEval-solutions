module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
import all LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Defs
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.OreAlt.Main
public import CFSG.ThirdParty.QiuzhenCFSG.Theory.AutAlternating

/-! # Alternating groups (nodes `qs-alt-out`, `qs-alt-width`) -/

public section

namespace NikolovSegal.Quasisimple

/-- (`qs-alt-out`) `|Out(A_n)| ≤ 2` for `n ≥ 7`: every automorphism of `A_n` is conjugation by
a permutation. -/
theorem alt_outer_index_le {n : ℕ} (hn : 7 ≤ n) :
    (MulAut.conj (G := alternatingGroup (Fin n))).range.index ≤ 2 := by
  have hbij := CFSG.GroupTheory.AutAlternating.aut_alternatingGroup_bijective_conj n (by omega)
    (by omega)
  have hrange : (MulAut.conj (G := alternatingGroup (Fin n))).range =
      (alternatingGroup (Fin n)).map
        (MulAut.conjNormal (H := alternatingGroup (Fin n))) := by
    ext φ
    simp only [MonoidHom.mem_range, Subgroup.mem_map]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, g.2, by
        ext x; simp [MulAut.conjNormal_apply, MulAut.conj_apply]⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, by ext x; simp [MulAut.conjNormal_apply, MulAut.conj_apply]⟩
  haveI : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [hrange, Subgroup.index_map_of_bijective hbij, alternatingGroup.index_eq_two]

/-- (`qs-alt-width`) Bounded commutator width of `A_n` (Ore–Miller: every element is a
commutator, so `δ = 1`; any absolute bound is fine). -/
theorem alt_commWidth : ∃ δ : ℕ, ∀ n : ℕ, 5 ≤ n → CommWidthLE (alternatingGroup (Fin n)) δ := by
  -- every element of `A_n` is a commutator; the proof (Ore–Miller) is the one of the Ore
  -- conjecture team (branch `leaneval/ore_conjecture-alt`), copied into `Quasisimple/OreAlt/`.
  refine ⟨1, fun n hn => ?_⟩
  unfold CommWidthLE
  intro g
  obtain ⟨a, b, hab⟩ : g ∈ commutatorSet (alternatingGroup (Fin n)) := OreAlt.perm_mem_comm (α := Fin n) (by simpa using hn) g.2
  refine ⟨fun _ => a, fun _ => b, ?_⟩
  simpa [prodFin, Fin.prod_univ_one, commutatorElement_def] using hab.symm

end NikolovSegal.Quasisimple
