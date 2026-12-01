module

public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Generic
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.AbsIrr.CaseAOrbits
public import LeanEval.NikolovSegal.Inputs.APRMS.Forms.Abs3Basic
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

end NikolovSegal.MS.Forms
