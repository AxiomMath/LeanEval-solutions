module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# Ampleness in terms of `tpow` and `zeroSetOf` (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

variable {L} in
/-- Unfolding of ampleness: quasi-compactness, and every point lies in an affine open which is
the complement of the zero set of a section of a positive tensor power. -/
theorem exists_affine_compl_zeroSetOf_of_isAmple (hL : Scheme.Modules.IsAmple X L) (z : X) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ t : Γ(tpow X L n, ⊤), ∃ U : X.Opens, (U : Set X) = (zeroSetOf (tpow X L n) t)ᶜ ∧
      z ∈ U ∧ IsAffineOpen U := by
  obtain ⟨n, hn, s, hxs, haff⟩ := hL.exists_affine_nonvanishingLocus z
  refine ⟨n, hn, PresheafOfModules.sections.eval s (op ⊤),
    Stacks.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) _ s, ?_, hxs, haff⟩
  unfold zeroSetOf
  rw [compl_compl]
  exact (Stacks.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval
      (X := X.toRingedSpace) _ s).symm.trans
    (Stacks.AmpleBridge.nonvanishingLocus_sectionsOfTop (X := X) _
      (PresheafOfModules.sections.eval s (op ⊤)))

variable {L} in
theorem compactSpace_of_isAmple (hL : Scheme.Modules.IsAmple X L) : CompactSpace X := hL.1

end KLOS.Lsim

end
