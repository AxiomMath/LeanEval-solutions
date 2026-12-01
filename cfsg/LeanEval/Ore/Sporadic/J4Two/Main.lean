module

public import LeanEval.Ore.Sporadic.J4Two.Cover

/-!
# J4-2: every 2-element of `Hj = 2^11:M24` is a commutator in `J4`
-/

public section

namespace CFSG.LeanEval.Ore.J4Two

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.QT

attribute [local instance] commutatorElement

theorem class_sweep_basis {c : Nat} (hc : c < 7) :
    ∀ t < 2048, eta uJ 11 t * ((repH c : Hj) : J) ∈ commutatorSet J := by
  rw [repH_eq]
  refine class_sweep _ _ (dw_letters _) (dw_letters _) fun t ht => ?_
  refine fmap_surj _ _ (fun j hj => ?_) 11 le_rfl t (by simpa using ht)
  have h := all_of (all_of chkBasis_true hc) hj
  simp only [beq_iff_eq] at h
  exact ⟨_, _, h⟩

theorem h2_elements_J4 : ∀ g ∈ Hj, (∃ k, orderOf g = 2 ^ k) → g ∈ commutatorSet J := by
  intro g hg hord
  obtain ⟨h, c, t, hc, ht, he⟩ := two_cover ⟨g, hg⟩ hord
  have := commutatorSet_conj_mem (class_sweep_basis hc t ht) ((h : J)⁻¹)
  rw [← he] at this
  simpa [mul_assoc] using this

end CFSG.LeanEval.Ore.J4Two
