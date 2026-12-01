module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Generic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.CaseAOrbits
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Abs3Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.Abs3ViaPSL
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification

/-!
# Orbit count O3: absolutely irreducible subgroups (DEEP)

`BLUEPRINT-MSForms.md` §3, O3.
* `abs3_orbits`: the case-3 subgroups of a classical `Ŝ` lie in `≤ |K|^(c n)` orbits of the linear
  normaliser of `Ŝ` (which contains the similitudes of `B` when these normalise `Ŝ`).  Case A
  (image modulo scalars elementary abelian) uses `AbsIrr.caseA_orbits` (exact `GL`-classes);
  case B (product of nonabelian simple groups) uses `PSL.exists_reps` via
  `abs3B_orbits` (`Abs3ViaPSL.lean`).  Schur (`isSimilitude_of_conj`) supplies the hypothesis
  `hconj`, transferring `GL`-orbits to orbits of the normaliser (`abs3_orbits_of_gl`).
* The former route `absIrr_glClasses` through the random generation development's S1 was removed;
  `AbsIrr/Assembly.lean` is kept but no longer in the closure.

The case-3 subgroups correspond to the Aschbacher classes C5–C8 and S (Aschbacher 1984;
Kleidman–Liebeck, ch. 4); the count is an ingredient of the Nikolov–Segal class bound
(Ann. Math. 165 (2007), arXiv 1102.3037) and depends on the classification of finite simple groups.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum

section Abs3Orbits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]

/-- Transfer of a `GL`-orbit bound to the normaliser of `Ŝ`, for the subgroups in `abs3 Ŝ`
(`hconj`: from Schur's lemma). -/
theorem abs3_orbits_of_gl (Ŝ : Subgroup (GL ι K))
    (hconj : ∀ (H : Subgroup (GL ι K)) (g : GL ι K), H ≤ Ŝ → H.map (MulAut.conj g).toMonoidHom ≤ Ŝ →
      IsIrred H → IsScalarCommutant H → g ∈ Subgroup.normalizer (Ŝ : Set (GL ι K)))
    {P : Set (Subgroup (GL ι K))} {b : ℕ} (hP : SubgroupOrbitBound (⊤ : Subgroup (GL ι K)) P b) :
    SubgroupOrbitBound (Subgroup.normalizer (Ŝ : Set (GL ι K))) {Y | Y ∈ abs3 Ŝ ∧ Y ∈ P} b := by
  obtain ⟨R, hR, hcov⟩ := hP
  classical
  let f : R → Subgroup (GL ι K) := fun r =>
    if h : ∃ H, (H ∈ abs3 Ŝ ∧ H ∈ P) ∧ ∃ g : GL ι K,
      (r : Subgroup (GL ι K)).map (MulAut.conj g).toMonoidHom = H
    then h.choose else ⊥
  haveI : Finite R := Set.toFinite R
  refine ⟨Set.range f, (Nat.card_le_card_of_surjective _
    (Set.rangeFactorization_surjective (f := f))).trans hR, fun Y ⟨hY, hYP⟩ => ?_⟩
  obtain ⟨-, hYI, hYS, hYC⟩ := mem_abs3 hY
  obtain ⟨r, hrR, g, -, hg⟩ := hcov Y hYP
  have hex : ∃ H, (H ∈ abs3 Ŝ ∧ H ∈ P) ∧ ∃ g : GL ι K,
      (r : Subgroup (GL ι K)).map (MulAut.conj g).toMonoidHom = H := ⟨Y, ⟨hY, hYP⟩, g, hg⟩
  have hfr : f ⟨r, hrR⟩ = hex.choose := dif_pos hex
  obtain ⟨⟨hr'abs, -⟩, g', hg'⟩ := hex.choose_spec
  set r' := hex.choose
  obtain ⟨hr'S, hr'I, hr'C, -⟩ := mem_abs3 hr'abs
  have hY' : r'.map (MulAut.conj (g * g'⁻¹)).toMonoidHom = Y := by
    rw [← hg, ← hg', Subgroup.map_map]
    congr 1
    ext x
    simp [mul_assoc]
  refine ⟨r', ⟨⟨r, hrR⟩, hfr⟩, g * g'⁻¹, ?_, hY'⟩
  refine hconj r' (g * g'⁻¹) hr'S ?_ hr'I hr'C
  rw [hY']; exact (mem_abs3 hY).1

end Abs3Orbits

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
