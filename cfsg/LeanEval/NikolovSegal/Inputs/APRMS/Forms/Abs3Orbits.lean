module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrrDeep
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Abs3ViaPSL

/-! # Orbit count O3 for classical groups (moved out of `AbsIrrDeep.lean` by vendor
script to break an import cycle; content unchanged). -/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

/-- **O3** for a classical group `Ŝ ≤ SL(ι)`, `|ι| ≥ 3`: case-3 subgroups lie in `≤ |K|^(c|ι|)`
orbits of the linear normaliser of `Ŝ`, provided `GL`-conjugate absolutely irreducible subgroups of
`Ŝ` are conjugate under the normaliser (`hconj`; from Schur's lemma: such a conjugating element is
a similitude of the form, `isSimilitude_of_conj`, and similitudes normalise `Ŝ`).

Case A (image modulo scalars elementary abelian) uses `AbsIrr.caseA_orbits` and exact
`GL`-classes; case B (a product of nonabelian simple groups) uses `PSL.exists_reps`
(`abs3B_orbits`). -/
theorem abs3_orbits (hCFSG : TauCeti.ClassificationStatement.{0}) : ∃ c : ℕ,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (K : Type) [Field K] [Fintype K]
      (Ŝ : Subgroup (GL ι K)), (∀ g ∈ Ŝ, (g : Matrix ι ι K).det = 1) → 3 ≤ Fintype.card ι →
      (∀ (H : Subgroup (GL ι K)) (g : GL ι K), H ≤ Ŝ → H.map (MulAut.conj g).toMonoidHom ≤ Ŝ →
        IsIrred H → IsScalarCommutant H → g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K))) →
      SubgroupOrbitBound (Subgroup.normalizer (Ŝ : Set (GL ι K))) (abs3 Ŝ)
        (Fintype.card K ^ (c * Fintype.card ι)) := by
  obtain ⟨cA, hA⟩ := AbsIrr.caseA_orbits
  obtain ⟨cB, hB⟩ := abs3B_orbits hCFSG
  refine ⟨max cA cB + 1, fun ι _ _ K _ _ Ŝ hdet hn hconj => ?_⟩
  haveI : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have h1 := abs3_orbits_of_gl Ŝ hconj (hA ι K)
  have h2 := hB ι K Ŝ hdet hn hconj
  refine (AbsIrr.SubgroupOrbitBound.union h1 h2).mono le_rfl ?_ ?_
  · intro H hH
    obtain ⟨-, hI, hS, hC⟩ := mem_abs3 hH
    rcases (AbsIrr.isCharSimpleModScalars_iff H).1 hC with h | h
    · exact Or.inl ⟨hH, hI, hS, h⟩
    · exact Or.inr ⟨hH, h⟩
  · set q := Fintype.card K
    set n := Fintype.card ι
    have e1 : q ^ (cA * n) ≤ q ^ (max cA cB * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_left _ _))
    have e2 : q ^ (cB * n) ≤ q ^ (max cA cB * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_right _ _))
    calc q ^ (cA * n) + q ^ (cB * n) ≤ q * q ^ (max cA cB * n) := by
          have h2 : 2 * q ^ (max cA cB * n) ≤ q * q ^ (max cA cB * n) :=
            Nat.mul_le_mul_right _ hq
          omega
      _ ≤ q ^ n * q ^ (max cA cB * n) :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) q)
      _ = q ^ ((max cA cB + 1) * n) := by rw [← pow_add]; congr 1; ring

end NikolovSegal.MS.Forms
