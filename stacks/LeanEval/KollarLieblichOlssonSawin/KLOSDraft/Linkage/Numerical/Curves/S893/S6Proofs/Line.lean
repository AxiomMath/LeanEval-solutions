module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# Closed points of the affine line are `V(q)` for `q` irreducible
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

theorem exists_irreducible_of_isClosed' {k : Type u} [Field k] (t : AffLine k)
    (ht : IsClosed ({t} : Set (AffLine k))) :
    ∃ (q : k[X]) (hq : Irreducible q), t = AffLine.pt q hq := by
  have hmax : t.asIdeal.IsMaximal :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal t).1 ht
  obtain ⟨q, hq⟩ := (IsPrincipalIdealRing.principal t.asIdeal).principal
  have hqi : Irreducible q := by
    have := hmax.isPrime
    have hne : q ≠ 0 := by
      rintro rfl
      have h0 : t.asIdeal = ⊥ := by simpa using hq
      have : (⊥ : Ideal k[X]).IsMaximal := h0 ▸ hmax
      exact (Ideal.bot_lt_of_maximal (⊥ : Ideal k[X]) (Polynomial.not_isField k)).ne rfl
    have hp : Prime q := by
      rw [← Ideal.span_singleton_prime hne]
      have h2 : t.asIdeal = Ideal.span {q} := hq
      rw [← h2]; exact this
    exact hp.irreducible
  refine ⟨q, hqi, ?_⟩
  apply PrimeSpectrum.ext
  exact hq

end KLOS.S893

end
