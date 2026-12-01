module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Defs
public import StacksFrontier.AlgebraicGeometry.Properties.Serre
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre.S2Equiv

set_option maxSynthPendingDepth 3

/-!
# `IsS2 (Spec R)` is the ring-level `(S₂)`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.S2
open KLOS.Bertini

theorem skAt_comap_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (k : ℕ)
    (q : Ideal B) [q.IsPrime] : SkAt A k (q.comap e) ↔ SkAt B k q := by
  unfold SkAt
  let f := Localization.localRingEquiv (q.comap e) q e rfl
  rw [ringKrullDim_eq_of_ringEquiv f, Module.depth_self_eq_of_ringEquiv f]

theorem isS2_spec_iff_skAt (R : Type u) [CommRing R] :
    IsS2 (Spec (CommRingCat.of R)) ↔ ∀ q : PrimeSpectrum R, SkAt R 2 q.asIdeal := by
  unfold IsS2 SkAt
  refine forall_congr' fun q => ?_
  rw [SerreAux.s2_aux]
  let e := (Spec.stalkIso (CommRingCat.of R) q).commRingCatIsoToRingEquiv
  rw [ringKrullDim_eq_of_ringEquiv e, Module.depth_self_eq_of_ringEquiv e]

end KLOS.Bertini.SmoothCI.S2

end
