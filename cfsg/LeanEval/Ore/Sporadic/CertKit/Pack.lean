module

public import LeanEval.Ore.Sporadic.CertKit.Search
public import CFSG.Certificates.Kernel.Spor.RawOrbHead

/-!
# CertKit: packed-bit permutation codes

The corpus's packed codes (`pg`, `pcomp`, `pidn`; `w` bits per point) as an `Enc`.  Kernel
products are more than 10 times faster than the base-`n` digit codes of `Enc.digit`.
Requires `n < 2^24` and `n + 1 < 2^w`.
-/

public section

namespace CFSG.LeanEval.Ore.CertKit

open Equiv CFSG.KC.Enum CFSG.KS CFSG.KS.Raw CFSG.KS.Raw.Orb

/-- The packed-integer encoding of permutations of `Fin n` (`w` bits per digit) as an `Enc n`. -/
@[expose] noncomputable def Enc.pack (n w : ℕ) (hn : n < 16777216) (hw : n + 1 < 2 ^ w) :
    Enc n where
  dg := pg w (mask w)
  mc := pcomp n w (mask w)
  idC := pidn n w
  PR x σ := PRep n w x σ
  dg_pr := by
    intro x σ h k hk
    have := h ⟨k, hk⟩
    simpa [app, hk] using this
  mc_pr := by
    intro x y σ τ hx hy
    exact prep_pcomp (by omega) hx hy
  idC_pr := prep_pidn hn hw
  pr_unique := by
    intro x σ τ h1 h2
    exact Equiv.ext fun i => Fin.ext ((h1 i).symm.trans (h2 i))

end CFSG.LeanEval.Ore.CertKit
