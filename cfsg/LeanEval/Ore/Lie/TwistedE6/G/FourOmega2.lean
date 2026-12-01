module

public import LeanEval.Ore.Lie.TwistedE6.G.FourOmega1
public import LeanEval.Ore.Lie.TwistedE6.G.Z0Torus

/-!
# ²E₆(4): `ω_β` inverts the node-0 central torus element `z = HL (levList0 ν)` (`ν³ = 1`)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts CFSG.LeanEval.Ore.TwistedE6G
open scoped MatrixGroups

variable {k : Type} [Field k]

theorem endo_HL_single (l : List (Fin (Tag.rank .E6) × kˣ)) (a : Fin e6Data.d) :
    e6Data_valid.endo k (HL l) (Finsupp.single a 1) =
      (((l.map fun p => p.2 ^ e6Data.wt a p.1).prod : kˣ) : k) • Finsupp.single a 1 := by
  induction l with
  | nil => simp [HL, e6Data_valid.endo_one]
  | cons p l ih =>
    have e : HL (p :: l) = e6Data_valid.hm k p.1 p.2 * HL l := by simp [HL]
    rw [e, e6Data_valid.endo_mul, Module.End.mul_apply, ih, map_smul, e6Data_valid.endo_hm,
      e6Data.hDiag_single]
    simp [smul_smul, mul_comm]

/-- the exponent of `ν` by which `z` acts on the weight `a` -/
@[expose] def Lz (a : Fin e6Data.d) : ℤ :=
  2 * e6Data.wt a (nd 1) + 3 * e6Data.wt a (nd 3) + 2 * e6Data.wt a (nd 2) + 2 * e6Data.wt a (nd 4) +
    e6Data.wt a (nd 0) + e6Data.wt a (nd 5)

theorem endo_z_single (ν : kˣ) (a : Fin e6Data.d) :
    e6Data_valid.endo k (HL (levList0 ν)) (Finsupp.single a 1) =
      ((ν ^ Lz a : kˣ) : k) • Finsupp.single a 1 := by
  rw [endo_HL_single]
  congr 2
  simp only [levList0, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← zpow_mul, ← zpow_add, Lz]
  congr 1
  ring

theorem lz_inv_mod : ∀ a : Fin e6Data.d, (Lz a + Lz (spW sbE a).1) % 3 = 0 := by
  unfold Lz; decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
