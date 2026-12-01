module

public import LeanEval.Ore.Sporadic.B.P5A.HS2Main
public import LeanEval.Ore.Sporadic.B.P5A.HS2TransFinal

/-!
# The outer-coset class cover of `hs100R` (`HS:2`), unconditional

`hs100R_outer_cert_final` has the shape of `HS2Cert` (B/P5A/HS2Iface.lean): eight representatives
(classes `2c 2d 4d 4e 4f 8c 8d 14a`) of orders `2,2,4,4,4,8,8,14` outside `hs100P` such that every
outer element of order prime to `15` is `hs100R`-conjugate (with exponent `n = 1`) to one of them.
-/

public section

namespace CFSG.LeanEval.Ore.P5A

open CFSG.RankThree.Native

theorem hs100R_outer_cert_final :
    ∃ repR : Fin 8 → hs100R,
      (∀ k, (repR k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
      (∀ k, orderOf (repR k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
      ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
        ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = repR k ^ n :=
  hs100R_outer_cert (fun c hc => hs100R_not_conj_20c_20d c hc)

/-- the explicit statement for `repRfin` (packed constants `Xtab` at indices 0,1,2,3,4,8,9,13) -/
theorem hs100R_outer_cert_explicit_final :
    (∀ k, (repRfin k : Equiv.Perm (Fin 100)) ∉ hs100P) ∧
    (∀ k, orderOf (repRfin k) = ![2, 2, 4, 4, 4, 8, 8, 14] k) ∧
    ∀ r : hs100R, (r : Equiv.Perm (Fin 100)) ∉ hs100P → ¬ 3 ∣ orderOf r → ¬ 5 ∣ orderOf r →
      ∃ (k : Fin 8) (c : hs100R) (n : ℕ), c * r * c⁻¹ = repRfin k ^ n :=
  hs100R_outer_cert_explicit (fun c hc => hs100R_not_conj_20c_20d c hc)

end CFSG.LeanEval.Ore.P5A
