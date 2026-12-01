module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Proofs.HilbertFinEtale

set_option maxSynthPendingDepth 3

/-!
# Hilbert irreducibility for finite étale domains over `k[X]_f` (node HG)

If `k` is Hilbertian, `f ∈ k[X]` nonzero and `B` is a domain, finite and étale over `A = k[X]_f`,
then for infinitely many `a ∈ k` (with `f(a) ≠ 0`) the fibre `B ⊗_A k` at `X ↦ a` is a field.

Proof: `Frac B / k(X)` is finite separable, pick a primitive element `θ ∈ B` (clear denominators,
multiply by a power of `f`), with minimal polynomial `P ∈ k[X][Y]` irreducible and separable over
`k(X)` (`Permanence/Gauss.lean`, `Permanence/Spec.lean`).  For `a` in the Hilbert set of `P`
(infinite) and outside the finite set of zeros of `f`, of the discriminant of `P`, of the leading
coefficient, and of the conductor of `A[θ] ⊆ B`, one has `B ⊗_A k ≅ A[θ] ⊗_A k ≅ k[Y]/P(a, Y)`, a
field since `P(a, Y)` is irreducible.
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace KLOS.Neron.Spec

variable {k : Type u} [Field k]

theorem hilbert_finite_etale (hH : IsHilbertian k) (f : k[X]) (hf : f ≠ 0)
    (B : Type u) [CommRing B] [IsDomain B] [Algebra (Localization.Away f) B]
    [Module.Finite (Localization.Away f) B] [Algebra.Etale (Localization.Away f) B] :
    {a : k | ∃ h : f.eval a ≠ 0,
      FibreIsField (A := Localization.Away f) (B := B) (evalAway f a h).toRingHom}.Infinite :=
  Proofs.hilbert_finite_etale_aux hH f hf B

end KLOS.Neron.Spec

end
