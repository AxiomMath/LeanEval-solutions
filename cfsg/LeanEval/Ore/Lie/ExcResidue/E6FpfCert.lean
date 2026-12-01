module

public import LeanEval.Ore.Lie.ExcResidue.E6FpfData

/-!
# E6(4): the GF4 certificates `Lft * (layProdK − μ) = 1`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

@[expose] def L1negE6 : List (Fin Tag.E6.rank → ℤ) := L1E6.map fun v => -v
@[expose] def L2negE6 : List (Fin Tag.E6.rank → ℤ) := L2E6.map fun v => -v

@[expose] def LftPos : GF4 → GF4 → Matrix (Fin L1E6.length) (Fin L1E6.length) GF4
  | .w, .w => mkM _ Lft_pos_ww
  | .w, .v => mkM _ Lft_pos_wv
  | .v, .w => mkM _ Lft_pos_vw
  | .v, .v => mkM _ Lft_pos_vv
  | _, _ => 0

@[expose] def LftNeg : GF4 → GF4 → Matrix (Fin L1negE6.length) (Fin L1negE6.length) GF4
  | .w, .w => mkM _ Lft_neg_ww
  | .w, .v => mkM _ Lft_neg_wv
  | .v, .w => mkM _ Lft_neg_vw
  | .v, .v => mkM _ Lft_neg_vv
  | _, _ => 0

theorem cert_pos : ∀ a μ : GF4, a * a + a + 1 = 0 → μ * μ + μ + 1 = 0 →
    LftPos a μ * (layProdK Tag.E6 GF4 L1E6 (e6ds GF4 (a * a)) - μ • 1) = 1 := by
  decide +kernel

theorem cert_neg : ∀ a μ : GF4, a * a + a + 1 = 0 → μ * μ + μ + 1 = 0 →
    LftNeg a μ * (layProdK Tag.E6 GF4 L1negE6 (e6ds GF4 (a * a)) - μ • 1) = 1 := by
  decide +kernel


@[expose] def Lft2 (m : GF4) (n : ℕ) : Matrix (Fin n) (Fin n) GF4 := Matrix.of fun _ _ => m

theorem cert_pos2 : ∀ a μ : GF4, a * a + a + 1 = 0 → μ * μ + μ + 1 = 0 →
    Lft2 μ L2E6.length * (layProdK Tag.E6 GF4 L2E6 (e6ds GF4 (a * a)) - μ • 1) = 1 := by
  decide +kernel

theorem cert_neg2 : ∀ a μ : GF4, a * a + a + 1 = 0 → μ * μ + μ + 1 = 0 →
    Lft2 μ L2negE6.length * (layProdK Tag.E6 GF4 L2negE6 (e6ds GF4 (a * a)) - μ • 1) = 1 := by
  decide +kernel

end CFSG.LeanEval.Ore.ExcResidue
