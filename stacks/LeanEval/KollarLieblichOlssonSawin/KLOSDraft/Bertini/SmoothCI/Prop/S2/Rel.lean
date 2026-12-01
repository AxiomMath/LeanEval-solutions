module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.S2.Defs

set_option maxSynthPendingDepth 3

/-!
# Relatively bad primes (new proof of the generic fibre theorem for `(S₂)`)

For a Noetherian `D`-algebra `T` and a prime `Q` of `T` over `𝔭 = Q ∩ D`, `Q` is *relatively bad*
if `depth T_Q < min (dim D_𝔭 + 2, dim T_Q)`.  When `T_Q` is flat over `D_𝔭` and `D_𝔭` is
Cohen–Macaulay this says exactly that the fibre ring `T_Q / 𝔭 T_Q` violates `(S₂)`
(`depth T_Q = depth D_𝔭 + depth (T_Q/𝔭T_Q)`, same for `dim`).
-/

@[expose] public noncomputable section

namespace KLOS.Bertini.SmoothCI.S2

/-- `Q` is a relatively bad prime of the `D`-algebra `T`. -/
def RelBad (D T : Type*) [CommRing D] [CommRing T] [Algebra D T] (Q : Ideal T) [Q.IsPrime] :
    Prop :=
  (Module.depth (Localization.AtPrime Q) (IsLocalRing.maximalIdeal (Localization.AtPrime Q))
      (Localization.AtPrime Q) : WithBot ℕ∞) <
    min (ringKrullDim (Localization.AtPrime (Q.under D)) + 2)
      (ringKrullDim (Localization.AtPrime Q))

end KLOS.Bertini.SmoothCI.S2

end
