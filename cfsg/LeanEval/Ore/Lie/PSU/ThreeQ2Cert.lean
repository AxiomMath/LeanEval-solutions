module

public import CFSG.Open.StatedDefs

public section

namespace CFSG.LeanEval.Ore

open Matrix

lemma poly_cert5 (K : Type) [Field K] (t : K) (h2 : (2 : K) = 0) (ht : t ^ 4 = t) :
    (Polynomial.X + 1 : Polynomial K) =
      ((Polynomial.C t)^6 + (Polynomial.C t)^5*(Polynomial.X) + (Polynomial.C t)^5 + (Polynomial.C t)^4*(Polynomial.X)^4 + (Polynomial.C t)^4*(Polynomial.X) + (Polynomial.C t)^3*(Polynomial.X)^4 + (Polynomial.C t)^3*(Polynomial.X)^3 + (Polynomial.C t)^2*(Polynomial.X)^4 + (Polynomial.C t)^2*(Polynomial.X) + (Polynomial.C t)*(Polynomial.X)^3 + (Polynomial.C t)*(Polynomial.X) + (Polynomial.X)^4 + (Polynomial.X)^2 + (Polynomial.X)) * ((Polynomial.X) ^ 3 + (Polynomial.C t) * (Polynomial.X) ^ 2 + (Polynomial.C t) ^ 2 * (Polynomial.X) + 1)
      + ((Polynomial.C t)^6 + (Polynomial.C t)^5*(Polynomial.X) + (Polynomial.C t)^5 + (Polynomial.C t)^4*(Polynomial.X)^2 + (Polynomial.C t)^4*(Polynomial.X) + (Polynomial.C t)^3*(Polynomial.X)^2 + (Polynomial.C t)^2*(Polynomial.X)^2 + (Polynomial.X)^2 + 1) * ((Polynomial.X) ^ 5 + 1) := by
  have h2' : (2 : Polynomial K) = 0 := by
    rw [show (2 : Polynomial K) = Polynomial.C 2 from (map_ofNat _ 2).symm, h2, map_zero]
  have ht' : (Polynomial.C t) ^ 4 - (Polynomial.C t) = (0 : Polynomial K) := by
    have := congrArg (Polynomial.C : K →+* Polynomial K) ht
    rw [map_pow] at this
    rw [this]; ring
  linear_combination ((Polynomial.C t)^4*(Polynomial.X) + (Polynomial.C t)^3*(Polynomial.X) + (Polynomial.C t)*(Polynomial.X) + (Polynomial.X)) * ht' + (-(Polynomial.C t)^8*(Polynomial.X) - (Polynomial.C t)^7*(Polynomial.X)^2 - (Polynomial.C t)^7*(Polynomial.X) - (Polynomial.C t)^6*(Polynomial.X)^5 - (Polynomial.C t)^6*(Polynomial.X)^3 - (Polynomial.C t)^6*(Polynomial.X)^2 - (Polynomial.C t)^6 - (Polynomial.C t)^5*(Polynomial.X)^6 - (Polynomial.C t)^5*(Polynomial.X)^5 - (Polynomial.C t)^5*(Polynomial.X)^4 - (Polynomial.C t)^5*(Polynomial.X)^3 - (Polynomial.C t)^5*(Polynomial.X) - (Polynomial.C t)^5 - (Polynomial.C t)^4*(Polynomial.X)^7 - (Polynomial.C t)^4*(Polynomial.X)^6 - (Polynomial.C t)^4*(Polynomial.X)^5 - (Polynomial.C t)^4*(Polynomial.X)^4 - (Polynomial.C t)^4*(Polynomial.X)^2 - (Polynomial.C t)^4*(Polynomial.X) - (Polynomial.C t)^3*(Polynomial.X)^7 - (Polynomial.C t)^3*(Polynomial.X)^6 - (Polynomial.C t)^3*(Polynomial.X)^4 - (Polynomial.C t)^3*(Polynomial.X)^3 - (Polynomial.C t)^3*(Polynomial.X)^2 - (Polynomial.C t)^2*(Polynomial.X)^7 - (Polynomial.C t)^2*(Polynomial.X)^5 - (Polynomial.C t)^2*(Polynomial.X)^4 - (Polynomial.C t)^2*(Polynomial.X)^3 - (Polynomial.C t)^2*(Polynomial.X)^2 - (Polynomial.C t)*(Polynomial.X)^6 - (Polynomial.C t)*(Polynomial.X)^4 - (Polynomial.C t)*(Polynomial.X)^3 - (Polynomial.X)^7 - (Polynomial.X)^5 - (Polynomial.X)^4 - (Polynomial.X)^2) * h2'

lemma poly_cert7 (K : Type) [Field K] (t : K) (h2 : (2 : K) = 0) (ht : t ^ 4 = t) :
    (Polynomial.X + 1 : Polynomial K) =
      ((Polynomial.C t)^6*(Polynomial.X) + (Polynomial.C t)^6 + (Polynomial.C t)^5*(Polynomial.X)^2 + (Polynomial.C t)^5*(Polynomial.X) + (Polynomial.C t)^5 + (Polynomial.C t)^4 + (Polynomial.C t)^3*(Polynomial.X)^4 + (Polynomial.C t)^3*(Polynomial.X)^3 + (Polynomial.C t)^3*(Polynomial.X)^2 + (Polynomial.C t)^3 + (Polynomial.C t)^2*(Polynomial.X)^5 + (Polynomial.C t)^2*(Polynomial.X)^4 + (Polynomial.C t)^2*(Polynomial.X)^3 + (Polynomial.C t)^2*(Polynomial.X)^2 + (Polynomial.C t)^2*(Polynomial.X) + (Polynomial.C t)^2 + (Polynomial.C t)*(Polynomial.X)^2 + (Polynomial.C t)*(Polynomial.X) + (Polynomial.X)^6 + (Polynomial.X)^5 + (Polynomial.X)^3 + (Polynomial.X)^2 + 1) * ((Polynomial.X) ^ 3 + (Polynomial.C t) * (Polynomial.X) ^ 2 + (Polynomial.C t) ^ 2 * (Polynomial.X) + 1)
      + ((Polynomial.C t)^2*(Polynomial.X) + (Polynomial.C t)*(Polynomial.X) + (Polynomial.C t) + (Polynomial.X)^2 + (Polynomial.X)) * ((Polynomial.X) ^ 7 + 1) := by
  have h2' : (2 : Polynomial K) = 0 := by
    rw [show (2 : Polynomial K) = Polynomial.C 2 from (map_ofNat _ 2).symm, h2, map_zero]
  have ht' : (Polynomial.C t) ^ 4 - (Polynomial.C t) = (0 : Polynomial K) := by
    have := congrArg (Polynomial.C : K →+* Polynomial K) ht
    rw [map_pow] at this
    rw [this]; ring
  linear_combination ((Polynomial.C t)^4*(Polynomial.X)^2 + (Polynomial.C t)^4*(Polynomial.X) + (Polynomial.C t)^3*(Polynomial.X) + (Polynomial.C t)^2*(Polynomial.X)^2 + (Polynomial.C t)^2 + (Polynomial.C t)*(Polynomial.X)^2 + (Polynomial.C t)*(Polynomial.X) + (Polynomial.C t) + 1) * ht' + (-(Polynomial.C t)^8*(Polynomial.X)^2 - (Polynomial.C t)^8*(Polynomial.X) - (Polynomial.C t)^7*(Polynomial.X)^3 - (Polynomial.C t)^7*(Polynomial.X)^2 - (Polynomial.C t)^7*(Polynomial.X) - (Polynomial.C t)^6*(Polynomial.X)^4 - (Polynomial.C t)^6*(Polynomial.X)^3 - (Polynomial.C t)^6*(Polynomial.X)^2 - (Polynomial.C t)^6*(Polynomial.X) - (Polynomial.C t)^6 - (Polynomial.C t)^5*(Polynomial.X)^5 - (Polynomial.C t)^5*(Polynomial.X)^4 - (Polynomial.C t)^5*(Polynomial.X)^3 - (Polynomial.C t)^5*(Polynomial.X)^2 - (Polynomial.C t)^5*(Polynomial.X) - (Polynomial.C t)^5 - (Polynomial.C t)^4*(Polynomial.X)^6 - (Polynomial.C t)^4*(Polynomial.X)^5 - (Polynomial.C t)^4*(Polynomial.X)^4 - (Polynomial.C t)^4*(Polynomial.X)^3 - (Polynomial.C t)^4*(Polynomial.X)^2 - (Polynomial.C t)^4 - (Polynomial.C t)^3*(Polynomial.X)^7 - (Polynomial.C t)^3*(Polynomial.X)^6 - (Polynomial.C t)^3*(Polynomial.X)^5 - (Polynomial.C t)^3*(Polynomial.X)^4 - 2*(Polynomial.C t)^3*(Polynomial.X)^3 - (Polynomial.C t)^3*(Polynomial.X)^2 - (Polynomial.C t)^2*(Polynomial.X)^8 - (Polynomial.C t)^2*(Polynomial.X)^7 - (Polynomial.C t)^2*(Polynomial.X)^6 - (Polynomial.C t)^2*(Polynomial.X)^5 - 2*(Polynomial.C t)^2*(Polynomial.X)^4 - 2*(Polynomial.C t)^2*(Polynomial.X)^3 - (Polynomial.C t)^2*(Polynomial.X) - (Polynomial.C t)*(Polynomial.X)^8 - (Polynomial.C t)*(Polynomial.X)^7 - (Polynomial.C t)*(Polynomial.X)^5 - (Polynomial.C t)*(Polynomial.X)^4 - (Polynomial.C t)*(Polynomial.X)^2 - (Polynomial.C t)*(Polynomial.X) - (Polynomial.X)^9 - (Polynomial.X)^8 - (Polynomial.X)^6 - (Polynomial.X)^5 - (Polynomial.X)^3 - (Polynomial.X)^2) * h2'

end CFSG.LeanEval.Ore
