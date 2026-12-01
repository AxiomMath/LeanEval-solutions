module

public import Certificates.Kernel.J4Count.FixCEEltBase1

/-!
# J4-3A: generators of `C(cE)` as short products of the Goldschmidt generators

`c1 = (gE 12)⁻¹`, `c2 = (gE 15)⁻¹ gE 4 gE 19 (gE 31)⁻¹` (found by random search in GAP,
`numerics/spor-J4-3A/t24c.g`); they commute with `cE = ⁅gE 12, gE 13⁆` and generate `C(cE)`.
Everything is checked in the corpus' Nat-encoded matrix pipeline (`PR g m`).
-/

public section

set_option maxRecDepth 400000

namespace CFSG.LeanEval.Ore.J4C

open CFSG.Sporadic.J4 CFSG.Sporadic.J4.Native CFSG.Sporadic.J4.QT CFSG.Sporadic.J4.QT2A
open CFSG.Quasithin.J4M2 CFSG.KC.J4Q CFSG.KD.J4Q CFSG.KC.J4FixCE CFSG.KD.J4FixCE
open CertificateChecks.KernelJ4Q CertificateChecks.KernelJ4Count.FixCE

@[expose] noncomputable def c1 : J := gE 12 * gE 12
@[expose] noncomputable def c1i : J := gE 12
@[expose] noncomputable def c2 : J := gE 15 ^ 6 * gE 4 * gE 19 * gE 31
@[expose] noncomputable def c2i : J := gE 31 * gE 19 * gE 4 * gE 15

theorem PR_c1 : PR c1 (mulJ c rm (getN one GL32 12) (getN one GL32 12)) :=
  PR_mul (PR_gE (by norm_num)) (PR_gE (by norm_num))

theorem PR_c1i : PR c1i (getN one GL32 12) := PR_gE (by norm_num)

theorem PR_c2 : PR c2 (mulJ c rm (mulJ c rm (mulJ c rm (powJ c rm one (getN one GL32 15) 6)
    (getN one GL32 4)) (getN one GL32 19)) (getN one GL32 31)) :=
  PR_mul (PR_mul (PR_mul (PR_pow (PR_gE (by norm_num)) 6) (PR_gE (by norm_num)))
    (PR_gE (by norm_num))) (PR_gE (by norm_num))

theorem PR_c2i : PR c2i (mulJ c rm (mulJ c rm (mulJ c rm (getN one GL32 31) (getN one GL32 19))
    (getN one GL32 4)) (getN one GL32 15)) :=
  PR_mul (PR_mul (PR_mul (PR_gE (by norm_num)) (PR_gE (by norm_num))) (PR_gE (by norm_num)))
    (PR_gE (by norm_num))

theorem c1_mul_c1i : c1 * c1i = 1 :=
  PR_eq_of_beq (PR_mul PR_c1 PR_c1i) PR_one (by quickRfl)

theorem c2_mul_c2i : c2 * c2i = 1 :=
  PR_eq_of_beq (PR_mul PR_c2 PR_c2i) PR_one (by quickRfl)

theorem c1_comm : c1 * cE = cE * c1 :=
  PR_eq_of_beq (PR_mul PR_c1 PR_cE) (PR_mul PR_cE PR_c1) (by quickRfl)

theorem c2_comm : c2 * cE = cE * c2 :=
  PR_eq_of_beq (PR_mul PR_c2 PR_cE) (PR_mul PR_cE PR_c2) (by quickRfl)

end CFSG.LeanEval.Ore.J4C
