module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.Top
public import Mathlib.RingTheory.Spectrum.Prime.Topology

set_option maxSynthPendingDepth 3

/-!
# Auxiliary lemmas on `TopConnDim`
-/

@[expose] public noncomputable section

open Order TopologicalSpace

universe u v

namespace KLOS.Bertini

/-- `TopConnDim` is antitone in `c`. -/
theorem TopConnDim.mono {X : Type u} [TopologicalSpace X] {c c' : ℕ} (h : TopConnDim X c)
    (hcc : c' ≤ c) : TopConnDim X c' := fun T hT hdim =>
  h T hT (hdim.trans_le (by exact_mod_cast hcc))

/-- `TopConnDim` implies the space is connected. -/
theorem TopConnDim.connectedSpace {X : Type u} [TopologicalSpace X] {c : ℕ} (h : TopConnDim X c) :
    ConnectedSpace X :=
  by
  have := h ∅ isClosed_empty (topologicalKrullDim_empty_lt _ c)
  rw [Set.compl_empty] at this
  exact (Homeomorph.Set.univ X).symm.connectedSpace_iff.mpr this

/-- `TopConnDim` is invariant under ring isomorphisms of the spectra. -/
theorem TopConnDim.of_ringEquiv {A : Type u} {B : Type v} [CommRing A] [CommRing B] (e : A ≃+* B)
    {c : ℕ} (h : TopConnDim (PrimeSpectrum A) c) : TopConnDim (PrimeSpectrum B) c := by
  exact TopConnDim.homeomorph (PrimeSpectrum.homeomorphOfRingEquiv e) h

end KLOS.Bertini

end
