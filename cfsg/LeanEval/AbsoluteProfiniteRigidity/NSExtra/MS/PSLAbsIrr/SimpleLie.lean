module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.SimpleIndex
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Main

/-!
# Lie-type simple groups inside `PSL_n(K)`

If a simple non-abelian `T ≅ d.Group` embeds in `PSL_n(K)` then `q_d^(r+1) ≤ |K|^(10(n+4))`:
weak Landazuri–Seitz gives `T` the quasirandomness degree `m ≥ q_d^((r+1)/10)/10`, while
`m ≤ [T : H] ≤ |K|^n` for a point stabiliser `H`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Landazuri–Seitz, *On the minimal degrees of projective representations of the finite Chevalley groups*, Math. Z. 133 (1973), 43–51.  Weak Landazuri–Seitz: `T1.lieQuasirandomWeak`.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag NikolovSegal.KeyThm
open scoped commutatorElement

/-- A non-abelian simple group has trivial centre. -/
theorem center_eq_bot_of_simple {T : Type} [Group T] [IsSimpleGroup T]
    (hab : ¬ ∀ x y : T, x * y = y * x) : Subgroup.center T = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center T) with h | h
  · exact h
  · exact absurd (fun x y => (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top y) x)) hab

/-- A non-abelian simple group is quasisimple. -/
theorem isQuasisimple_of_simple {T : Type} [Group T] [IsSimpleGroup T]
    (hab : ¬ ∀ x y : T, x * y = y * x) : IsQuasisimple T := by
  have hc := center_eq_bot_of_simple hab
  refine ⟨?_, ?_⟩
  · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator T) with h | h
    · exfalso; apply hab; intro x y
      have : ⁅x, y⁆ ∈ commutator T :=
        Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)
      rw [h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
      exact this
    · exact h
  · exact ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).isSimpleGroup

open TauCeti NikolovSegal.T1 NikolovSegal.KeyThm.T1 in
/-- **Lie-type simple subgroups of `PSL_n(K)`.** -/
theorem lie_fieldOrder_pow_le {n : ℕ} {K : Type} [Field K] [Fintype K] (d : ValidLieTypeIndex)
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] (hab : ¬ ∀ x y : T, x * y = y * x)
    (e : T ≃* d.Group) (φ : T →* projectiveSL n K) (hφ : Function.Injective φ) :
    d.fieldOrder ^ (untwistedRank d.1 + 1) ≤ Fintype.card K ^ (10 * (n + 4)) := by
  have hc := center_eq_bot_of_simple hab
  have e' : (T ⧸ Subgroup.center T) ≃* d.Group :=
    ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).trans e
  obtain ⟨m, hm, hle⟩ := lieQuasirandomWeak d T (isQuasisimple_of_simple hab) e'
  obtain ⟨H, hH, hidx⟩ := exists_proper_index_le φ hφ
  have hmq : m ≤ Fintype.card K ^ n :=
    (LieC.le_index_of_isQuasirandom hm hH).trans hidx
  set Q := d.fieldOrder with hQ
  set r := untwistedRank d.1
  have hQ1 : 1 < Q := LieTypeIndex.one_lt_fieldOrder d.1
  have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hx : ((Q : ℝ) ^ (((r : ℝ) + 1) / 10)) ^ 10 = (Q : ℝ) ^ (r + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have h1 : (Q : ℝ) ^ (r + 1) ≤ (10 * (Fintype.card K : ℝ) ^ n) ^ 10 := by
    rw [← hx]
    refine pow_le_pow_left₀ (by positivity) (hle.trans ?_) 10
    have : (m : ℝ) ≤ (Fintype.card K : ℝ) ^ n := by exact_mod_cast hmq
    linarith
  have h2 : Q ^ (r + 1) ≤ (10 * Fintype.card K ^ n) ^ 10 := by exact_mod_cast h1
  have h3 : 10 * Fintype.card K ^ n ≤ Fintype.card K ^ (n + 4) := by
    calc 10 * Fintype.card K ^ n ≤ Fintype.card K ^ 4 * Fintype.card K ^ n := by
          apply Nat.mul_le_mul_right
          calc 10 ≤ 2 ^ 4 := by norm_num
            _ ≤ _ := Nat.pow_le_pow_left hq2 4
      _ = _ := by ring
  calc Q ^ (r + 1) ≤ _ := h2
    _ ≤ (Fintype.card K ^ (n + 4)) ^ 10 := Nat.pow_le_pow_left h3 10
    _ = _ := by rw [← pow_mul]; ring_nf

end NikolovSegal.MS.APR
