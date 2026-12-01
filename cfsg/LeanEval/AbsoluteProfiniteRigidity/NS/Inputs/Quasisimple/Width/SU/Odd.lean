module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Odd.Transport

/-!
# Odd-dimensional `SU` (node `wSU-odd`)

Every element of the corpus `SU σ (2m+1)`, `m ≥ 3`, is a product of `43` commutators, uniformly in the
field (`σ` any unitary involution).  Proof: `Odd/` (Siegel parabolic with Heisenberg radical;
Bruhat via rank-one descent; Levi torus by Whitehead in the `SU_3`-plane).
-/

public section

namespace NikolovSegal.Quasisimple.Width.SU

open CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F}

/-- (`wSU-odd`) -/
theorem su_odd_isCommProd (hσ : IsUnitaryInvolution σ) {m : ℕ} (hm : 3 ≤ m)
    (g : CFSG.LieType.Universal.Unitary.SU σ (m + 1 + m)) : Width.IsCommProd 43 g :=
  su_odd_isCommProd_aux hσ hm g

end NikolovSegal.Quasisimple.Width.SU
