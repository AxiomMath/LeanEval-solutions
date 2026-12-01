module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Tate.SSEnd
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Bridge.Basic

set_option maxSynthPendingDepth 3

/-!
# `End_F(E)` as a commutative ring for `a_E² < 4q` (the supersingular twin of `TauCeti.OrdinaryEnd`)
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The hypothesis `a_E² < 4q` on the short curve `x`. -/
def SSHyp (x : F × F) [(shortW x.1 x.2).IsElliptic] : Prop :=
  (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)

/-- The endomorphism ring of `E_x` (type synonym carrying the commutative ring structure). -/
def SSEnd (x : F × F) [(shortW x.1 x.2).IsElliptic] (_h : SSHyp x) : Type _ :=
  Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine

namespace SSEnd

variable (x : F × F) [(shortW x.1 x.2).IsElliptic] (h : SSHyp x)

instance : CommRing (SSEnd x h) where
  toRing := inferInstanceAs (Ring (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))
  mul_comm := by
    dsimp only [SSEnd]
    exact SS.hom_mul_comm _ (SS.frobenius_notMem_range_of_sq_lt _ h)

instance : IsDomain (SSEnd x h) :=
  inferInstanceAs (IsDomain (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))

instance : CharZero (SSEnd x h) :=
  inferInstanceAs (CharZero (Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine))

/-- The identification with the original endomorphisms. -/
def ringEquiv : SSEnd x h ≃+* Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
  RingEquiv.refl _

end SSEnd

end RamanujanPetersson
