module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.ZeroLocus

set_option maxSynthPendingDepth 3

/-!
# Elementary facts on nonvanishing loci used to restrict the family to the curve
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Link.SLE.Gen

open KLOS.Link.Lift

variable {k : Type u} [Field k]

/-- A `k`-multiple of a section does not vanish where the section vanishes. -/
theorem nonvanishingLocus_smul_k_subset {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) (M : W.Modules)
    (b : k) (s : Stacks.Bertini.globalSections k g M) :
    Stacks.Ample.nonvanishingLocus M (secA (b • s : Stacks.Bertini.globalSections k g M)) ⊆
      Stacks.Ample.nonvanishingLocus M (secA s) :=
  Stacks.Ample.nonvanishingLocus_smul_subset M (Stacks.Bertini.baseRingHom k g b) (secA s)

/-- If a linear combination of sections does not vanish at `y`, one of the sections does not. -/
theorem exists_mem_nonvanishingLocus_of_sum {W : Scheme.{u}} (g : W ⟶ Spec (.of k)) (M : W.Modules)
    {ι : Type*} (s : Finset ι) (r : ι → k) (t : ι → Stacks.Bertini.globalSections k g M) (y : W)
    (hy : y ∈ Stacks.Ample.nonvanishingLocus M (secA (∑ i ∈ s, r i • t i))) :
    ∃ i ∈ s, y ∈ Stacks.Ample.nonvanishingLocus M (secA (t i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    have h0 : secA (∑ i ∈ (∅ : Finset ι), r i • t i : Stacks.Bertini.globalSections k g M) =
        (0 : Γ(M, ⊤)) := by rw [Finset.sum_empty]; rfl
    rw [h0, Stacks.Ample.nonvanishingLocus_zero] at hy
    exact hy
  | insert a s ha ih =>
    rw [Finset.sum_insert ha] at hy
    rcases Stacks.Ample.nonvanishingLocus_add_subset M _ _ hy with h1 | h1
    · exact ⟨a, Finset.mem_insert_self _ _, nonvanishingLocus_smul_k_subset g M _ _ h1⟩
    · obtain ⟨i, hi, hi'⟩ := ih h1
      exact ⟨i, Finset.mem_insert_of_mem hi, hi'⟩

end KLOS.Link.SLE.Gen

end
