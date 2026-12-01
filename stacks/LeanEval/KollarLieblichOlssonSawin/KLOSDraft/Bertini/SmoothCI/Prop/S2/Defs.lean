module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.RingTheory.Serre.Defs
public import StacksFrontier.RingTheory.Depth.Defs
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import StacksFrontier.RingTheory.Depth.Defs.Defs

set_option maxSynthPendingDepth 3

/-!
# Ring-level `(S_k)` and the openness of the `(S_k)` locus of the fibres of a flat morphism

* `KLOS.Bertini.SmoothCI.S2.SkAt R k q` : `(S_k)` of `R` at the prime `q`.
* `KLOS.Bertini.SmoothCI.S2.FibreSkAt A B k q` : the fibre `B ⧸ 𝔭B` (`𝔭 = q ∩ A`) satisfies `(S_k)`
  at `q`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

/-- `(S_k)` of the ring `R` at the prime `q`: `min(k, dim R_q) ≤ depth R_q`. -/
def SkAt (R : Type*) [CommRing R] (k : ℕ) (q : Ideal R) [q.IsPrime] : Prop :=
  min (k : WithBot ℕ∞) (ringKrullDim (Localization.AtPrime q)) ≤
    (Module.depth (Localization.AtPrime q) (IsLocalRing.maximalIdeal (Localization.AtPrime q))
      (Localization.AtPrime q) : WithBot ℕ∞)

/-- The fibre `B ⧸ 𝔭 B` of `A → B` over `𝔭 = q ∩ A` satisfies `(S_k)` at (the image of) `q`. -/
def FibreSkAt (A B : Type*) [CommRing A] [CommRing B] [Algebra A B] (k : ℕ)
    (q : PrimeSpectrum B) : Prop :=
  ∀ Q : PrimeSpectrum (B ⧸ Ideal.map (algebraMap A B) (q.asIdeal.comap (algebraMap A B))),
    PrimeSpectrum.comap (Ideal.Quotient.mk _) Q = q → SkAt _ k Q.asIdeal

end KLOS.Bertini.SmoothCI.S2

end
