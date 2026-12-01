module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.ClosedPts.Zariski
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.SemilinearZariski

set_option maxSynthPendingDepth 3

/-!
# From `Bertini.IsGeneral` to a nonempty Zariski-open set
-/

@[expose] public noncomputable section

namespace KLOS.FreshPair

open KLOS.Bertini

variable {k : Type*} [Field k]

theorem IsGeneral.exists_open [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] {P : V → Prop} (h : IsGeneral (k := k) P) :
    ∃ U : Set V, IsZariskiOpen (k := k) U ∧ U.Nonempty ∧ ∀ s ∈ U, P s := by
  classical
  obtain ⟨F, hF, hP⟩ := h
  refine ⟨{s | MvPolynomial.eval (coords (k := k) s) F ≠ 0}, ?_, ?_, fun s hs => hP s hs⟩
  · have : ({s : V | MvPolynomial.eval (coords (k := k) s) F ≠ 0})ᶜ = {v : V | ∀ p ∈ ({F} : Set _),
        MvPolynomial.eval (fun i => (Module.finBasis k V).repr v i) p = 0} := by
      ext v
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not, Set.mem_singleton_iff, forall_eq]
      rfl
    unfold IsZariskiOpen
    rw [this]
    exact KLOS.isZariskiClosed_of_basis (Module.finBasis k V) _
  · exact IsGeneral.exists (k := k) (P := fun s => MvPolynomial.eval (coords (k := k) s) F ≠ 0)
      ⟨F, hF, fun s hs => hs⟩

end KLOS.FreshPair

end
