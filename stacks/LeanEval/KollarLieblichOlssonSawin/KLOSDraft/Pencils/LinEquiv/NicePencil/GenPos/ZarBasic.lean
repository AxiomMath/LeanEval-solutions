module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.GenPos.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# Zariski toolkit for `GenPos`
-/

@[expose] public noncomputable section

open Classical

universe u

namespace KLOS.NicePencil.GenPos

section Zar

variable {k : Type u} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem isZariskiOpen_univ : IsZariskiOpen (k := k) (Set.univ : Set V) := by
  unfold IsZariskiOpen
  have : (Set.univ : Set V)ᶜ = {v : V | ∀ p ∈ ({1} : Set (MvPolynomial (Fin (Module.finrank k V)) k)),
      MvPolynomial.eval (fun i => (Module.finBasis k V).repr v i) p = 0} := by
    ext v; simp
  rw [this]
  exact KLOS.isZariskiClosed_of_basis (Module.finBasis k V) _

/-- Finitely many nonempty Zariski-open sets have a common nonempty Zariski-open subset. -/
theorem exists_open_forall [Infinite k] {ι : Type*} (s : Finset ι) (P : ι → Set V)
    (hP : ∀ i ∈ s, IsZariskiOpen (k := k) (P i)) (hne : ∀ i ∈ s, (P i).Nonempty) :
    ∃ U : Set V, IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ p ∈ U, ∀ i ∈ s, p ∈ P i := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Set.univ, isZariskiOpen_univ, ⟨0, trivial⟩, fun p _ i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨U, hU, hUne, hUP⟩ := ih (fun i hi => hP i (Finset.mem_insert_of_mem hi))
      (fun i hi => hne i (Finset.mem_insert_of_mem hi))
    refine ⟨U ∩ P a, KLOS.IsZariskiOpen.inter hU (hP a (Finset.mem_insert_self _ _)),
      IsZariskiOpen.nonempty_inter hU (hP a (Finset.mem_insert_self _ _)) hUne
        (hne a (Finset.mem_insert_self _ _)), fun p hp i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hp.2
    · exact hUP p hp.1 i hi

end Zar

end KLOS.NicePencil.GenPos

end
