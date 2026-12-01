module

public import LeanEval.Ore.Sporadic.Fi22b.Basic
public import CFSG.Monster.B.Fischer.Fi22Graph
public import Certificates.Kernel.Sporadic.Fi22.X2069Final

/-!
# Fi22:2: the packed code of the outer involution `fi22U`

`cU` is the corpus's packed (12 bits per point) code `Fi22X.GO` of `fi22GraphOuterArr`;
`cU_pr : PR cU fi22U`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Monster.B.Fischer CFSG.KS.Raw CFSG.KS.Raw.Orb

/-- Packed code of `fi22U`. -/
@[expose] noncomputable def cU : ℕ := CertificateChecks.KernelSpor.Fi22X.GO

theorem cU_pr : PR cU fi22U :=
  prep_of_rep (by
    have := CertificateChecks.KernelSpor.Fi22X.go_eq
    unfold cU; rw [← this]; exact rep_fi22U)

end CFSG.LeanEval.Ore.Fi22S
