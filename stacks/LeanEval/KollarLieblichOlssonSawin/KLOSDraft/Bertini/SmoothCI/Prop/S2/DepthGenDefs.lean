module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Defs

set_option maxSynthPendingDepth 3

/-!
# Notation for the generic depth/dimension jump
`locQuot J Q`, `depthAt T Q`, `depthQuot J Q`.
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

/-- The local ring at `Q` of `T/J` (for `J ≤ Q`), i.e. the localisation of `T/J` at the image of `Q`. -/
abbrev locQuot {T : Type*} [CommRing T] (J Q : Ideal T) [Q.IsPrime] (hJ : J ≤ Q) :=
  @Localization.AtPrime (T ⧸ J) _ (Q.map (Ideal.Quotient.mk J))
    (Ideal.isPrime_map_quotientMk_of_isPrime hJ)

/-- The depth of the local ring of `T` at a prime (as an element of `WithBot ℕ∞`). -/
abbrev depthAt (T : Type*) [CommRing T] (Q : Ideal T) [Q.IsPrime] : WithBot ℕ∞ :=
  (Module.depth (Localization.AtPrime Q) (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
    (Localization.AtPrime Q) : ℕ∞)

/-- The depth of the local ring of `T/J` at (the image of) `Q ⊇ J`. -/
abbrev depthQuot {T : Type*} [CommRing T] (J Q : Ideal T) [Q.IsPrime] (hJ : J ≤ Q) : WithBot ℕ∞ :=
  @depthAt (T ⧸ J) _ (Q.map (Ideal.Quotient.mk J)) (Ideal.isPrime_map_quotientMk_of_isPrime hJ)


end KLOS.Bertini.SmoothCI.S2

end
