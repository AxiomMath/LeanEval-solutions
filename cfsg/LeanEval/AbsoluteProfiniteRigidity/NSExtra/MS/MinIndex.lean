module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.LieC.MinIndex
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Main
public import CFSG.LocalAnalysis.ComponentInitial.LinearFlagElation

/-!
# Minimal indices of groups of Lie type (overlay for MS inputs)

Proper subgroups of groups of Lie type have large index, from quasirandomness
(`MS.LieC.le_index_of_isQuasirandom`: an `m`-quasirandom group has no proper subgroup of index `< m`):

* `psl_minIndex`: `MS.PSL.minIndex` (`MS/Classical/PSL.lean`), same statement, from
  `SL_n(F_q)` being `(q^(n-1) - 1)`-quasirandom (`T1.isQuasirandom_SL`, `LieFacts/MinDegreeSL.lean`).
* `minIndex_lie_weak`: every proper subgroup of a finite simple group `S ≅ d.Group` of Lie type has
  index `≥ q^((r+1)/10) / 10` (weak Landazuri–Seitz `T1.lieQuasirandomWeak`, `LS/Main.lean`).
  Suggested replacement for `MS.minIndex_lie` (`MS/LieExc.lean`, strong form `q^r/2`).

## Blueprint

BLUEPRINT.md node **NS** (via `BLUEPRINT-AbsIrr.md`: inputs `MS.PSL.minIndex`, `MS.minIndex_lie` of the Nikolov–Segal development).

## References

* Landazuri–Seitz, *On the minimal degrees of projective representations of the finite Chevalley groups*, Math. Z. 133 (1973), 43–51 (the weak form used here); Lübeck's tables are not needed.
* Quasirandomness: Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17 (2008); Nikolov–Pyber, *Product decompositions of quasirandom groups and a Jordan type theorem*, JEMS 13 (2011) (`m`-quasirandom ⇒ no proper subgroup of index `< m`).
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

universe u

/-- **Min index of `PSL_n(q)`**, `n ≥ 3` (statement of `MS.PSL.minIndex`). -/
theorem psl_minIndex {n : ℕ} {K : Type} [Field K] [Fintype K] [DecidableEq K] (hn : 3 ≤ n)
    (H : Subgroup (projectiveSL n K)) (hH : H ≠ ⊤) :
    Fintype.card K ^ (n - 1) ≤ 4 * H.index ^ 2 := by
  classical
  have hq := NikolovSegal.KeyThm.T1.isQuasirandom_SL K hn
  have hq' := NikolovSegal.KeyThm.T1.IsQuasirandom.of_surjective hq (proj n K)
    (QuotientGroup.mk'_surjective _)
  haveI : Finite (projectiveSL n K) := inferInstanceAs (Finite (_ ⧸ scalars n K))
  have h1 := NikolovSegal.MS.LieC.le_index_of_isQuasirandom hq' hH
  have h2 : 1 ≤ H.index := Nat.one_le_iff_ne_zero.2 Subgroup.index_ne_zero_of_finite
  have h3 : Fintype.card K ^ (n - 1) ≥ 1 := Nat.one_le_pow _ _ Fintype.card_pos
  have h4 : Fintype.card K ^ (n - 1) ≤ H.index + 1 := by omega
  nlinarith

/-- **Weak min index for all groups of Lie type**: a proper subgroup of a finite simple group
`S ≅ d.Group` has index at least `q^((r+1)/10) / 10`. -/
theorem minIndex_lie_weak (d : TauCeti.ValidLieTypeIndex) {S : Type u} [Group S] [Finite S]
    [IsSimpleGroup S] (hS : commutator S = ⊤) (e : S ≃* d.Group) (H : Subgroup S) (hH : H ≠ ⊤) :
    (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * H.index := by
  have hc : Subgroup.center S = ⊥ := by
    rcases (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)) with h | h
    · exact h
    · exfalso
      haveI : IsMulCommutative S := ⟨⟨fun a b => (Subgroup.mem_center_iff.1
        (h ▸ Subgroup.mem_top b) a)⟩⟩
      have : commutator S = ⊥ := (commutator_eq_bot_iff_center_eq_top S).2 h
      rw [hS] at this
      obtain ⟨a, b, hab⟩ := exists_pair_ne S
      have ha : a ∈ (⊥ : Subgroup S) := this ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup S) := this ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      exact hab (ha.trans hb.symm)
  let f : S ⧸ Subgroup.center S ≃* S :=
    (QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot
  have hqs : NikolovSegal.KeyThm.IsQuasisimple S :=
    ⟨hS, MulEquiv.isSimpleGroup f⟩
  obtain ⟨m, hm, hmq⟩ := NikolovSegal.KeyThm.T1.lieQuasirandomWeak d S hqs (f.trans e)
  have := NikolovSegal.MS.LieC.le_index_of_isQuasirandom hm hH
  refine hmq.trans ?_
  have : (m : ℝ) ≤ H.index := by exact_mod_cast this
  linarith

end NikolovSegal.MS.APR
