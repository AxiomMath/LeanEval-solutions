module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AmpleCritGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.QCartier

set_option maxSynthPendingDepth 3

/-!
# A base point free power (helpers for `isAmple_of_separating_sections`)

If at every closed point some power of `L` has a section not vanishing there, then a *single* power
`L^{m₀}` is base point free (quasi-compactness + Jacobson).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample

universe u

namespace KLOS.Lsim

open KLOS.Link KLOS.Link.Lift

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem exists_bpf_degree [CompactSpace X] [JacobsonSpace X] (L : X.Modules) [IsInvertibleModule X L]
    (h : ∀ p : X, IsClosed ({p} : Set X) → ∃ (m : ℕ) (s : Γ(tensorPowModule X L m, ⊤)),
      0 < m ∧ p ∈ nonvanishingLocus _ s) :
    ∃ m₀ : ℕ, 0 < m₀ ∧ ∀ x : X, ∃ s : Γ(tensorPowModule X L m₀, ⊤), x ∈ nonvanishingLocus _ s := by
  classical
  choose! m s hm hs using h
  set P : Set X := {p | IsClosed ({p} : Set X)} with hP
  have hUo : ∀ p ∈ P, IsOpen (nonvanishingLocus (tensorPowModule X L (m p)) (s p)) := fun p _ =>
    Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X _ _
  have hcover : (Set.univ : Set X) ⊆ ⋃ p ∈ P, nonvanishingLocus _ (s p) := by
    by_contra hnot
    have hK : (Set.univ \ ⋃ p ∈ P, nonvanishingLocus _ (s p)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; intro he
      exact hnot (Set.diff_eq_empty.1 he)
    have hKc : IsClosed (Set.univ \ ⋃ p ∈ P, nonvanishingLocus _ (s p)) := by
      rw [← Set.compl_eq_univ_diff]
      exact isClosed_compl_iff.2 (isOpen_biUnion fun p hp => hUo p hp)
    obtain ⟨c, hcK, hcc⟩ := nonempty_inter_closedPoints hK hKc.isLocallyClosed
    exact hcK.2 (Set.mem_biUnion (show c ∈ P from hcc) (hs c hcc))
  obtain ⟨b', hb'P, hb'fin, hb'cov⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun p hp => hUo p hp) hcover
  haveI := hb'fin.fintype
  refine ⟨∏ p ∈ hb'fin.toFinset, m p, Finset.prod_pos fun p hp => hm p (hb'P (hb'fin.mem_toFinset.1 hp)), fun z => ?_⟩
  obtain ⟨p0, hp0, hz⟩ := Set.mem_iUnion₂.1 (hb'cov (Set.mem_univ z))
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (hb'fin.mem_toFinset.2 hp0)
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · exfalso
      have := Finset.prod_pos fun p hp => hm p (hb'P (hb'fin.mem_toFinset.1 hp))
      rw [hc, h0] at this; simp at this
    · exact h0
  obtain ⟨Pg, -, hPg, -, -, -⟩ := exists_secPow L hcpos (m p0)
  obtain ⟨t, ht⟩ := nonvanishing_cast hc.symm L (Pg (s p0))
  exact ⟨t, by rw [ht, hPg]; exact hz⟩

end KLOS.Lsim

end
