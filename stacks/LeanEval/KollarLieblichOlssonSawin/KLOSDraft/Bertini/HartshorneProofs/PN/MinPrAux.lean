module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.HartshorneProofs.PN.Defs
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.Localization.Ideal

set_option maxSynthPendingDepth 3

/-!
# Flatness and contraction for `S → Ŝ`

Auxiliary facts for `MinPr.lean`: `S_irr → Ŝ` is faithfully flat, hence `S → Ŝ` is flat and has
going-down, and extended primes contract back: `qŜ ∩ S = q` for primes `q ≤ irr`.

## Main results
* `KLOS.Bertini.Hartshorne.PN.faithfullyFlat_Sloc_Shat_aux` : `S_irr → Ŝ` is faithfully flat.
* `KLOS.Bertini.Hartshorne.PN.comap_map_toShat_aux` : `qŜ ∩ S = q` for primes `q ≤ irr`.
* `KLOS.Bertini.Hartshorne.PN.hasGoingDown_toShat` : `S → Ŝ` satisfies going-down.
-/

@[expose] public noncomputable section

open Order TopologicalSpace IsLocalRing

universe u

namespace KLOS.Bertini.Hartshorne.PN

variable {K : Type u} [Field K] {N : ℕ}

/-- `S_irr → Ŝ` is faithfully flat. -/
theorem faithfullyFlat_Sloc_Shat_aux : Module.FaithfullyFlat (Sloc K N) (Shat K N) := by
  haveI : Module.Flat (Sloc K N) (Shat K N) := AdicCompletion.flat_of_isNoetherian _
  haveI : IsLocalHom (algebraMap (Sloc K N) (Shat K N)) := inferInstance
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- Contraction: for a prime `q ≤ irr`, `q Ŝ ∩ S = q`. -/
theorem comap_map_toShat_aux (q : Ideal (S K N)) [q.IsPrime] (hq : q ≤ irr K N) :
    (q.map (toShat K N)).comap (toShat K N) = q := by
  have h1 : (q.map (toShat K N)) =
      (q.map (algebraMap (S K N) (Sloc K N))).map (algebraMap (Sloc K N) (Shat K N)) := by
    rw [Ideal.map_map]; rfl
  have h2 : (toShat K N) = (algebraMap (Sloc K N) (Shat K N)).comp
      (algebraMap (S K N) (Sloc K N)) := rfl
  haveI := faithfullyFlat_Sloc_Shat_aux (K := K) (N := N)
  rw [h1, h2, ← Ideal.comap_comap, Ideal.comap_map_eq_self_of_faithfullyFlat]
  exact IsLocalization.comap_map_of_isPrime_disjoint (irr K N).primeCompl (Sloc K N) inferInstance
    (by
      rw [Set.disjoint_left]; intro x hx hx'; exact hx (hq hx'))

/-- `S → Ŝ` is flat, hence satisfies going-down. -/
theorem hasGoingDown_toShat : Algebra.HasGoingDown (S K N) (Shat K N) := by
  haveI : Module.Flat (Sloc K N) (Shat K N) := AdicCompletion.flat_of_isNoetherian _
  haveI : Module.Flat (S K N) (Sloc K N) := IsLocalization.flat _ (irr K N).primeCompl
  haveI : Module.Flat (S K N) (Shat K N) := Module.Flat.trans (S K N) (Sloc K N) (Shat K N)
  exact Algebra.HasGoingDown.of_flat

end KLOS.Bertini.Hartshorne.PN

end
