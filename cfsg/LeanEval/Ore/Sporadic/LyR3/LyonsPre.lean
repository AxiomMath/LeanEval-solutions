module

public import CFSG.Sporadic.Schreier.LyOuter
public import CFSG.Sporadic.Schreier.LyR3EFusion

/-!
# Ly: centraliser of the central involution contains the Sylow subgroup

Preliminary facts on `lyz` and `lySylow` in the Lyons group model `J`: the Sylow subgroup commutes with `lyz` (ATLAS of Finite Groups).
-/

public section

set_option maxRecDepth 100000

namespace CFSG.LeanEval.Ore.LyR3

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier

theorem lyS_le_centralizer : lyS ≤ Subgroup.centralizer ({lyz} : Set J) :=
  le_trans lyS_le_lyC (le_of_eq lyC_eq_centralizer)

theorem lySylow_comm_lyz : ∀ s ∈ (lySylow : Subgroup J), s * lyz = lyz * s := by
  intro s hs
  have h1 : s ∈ lyS := by rwa [lySylow_coe] at hs
  have h2 := lyS_le_centralizer h1
  rw [Subgroup.mem_centralizer_iff] at h2
  exact (h2 lyz rfl).symm

end CFSG.LeanEval.Ore.LyR3
