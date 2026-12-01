module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthOddMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthPlusMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthMinusMain
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.OrthImage

/-!
# Aut-forms for `PΩ_n(q)`: odd `B_r`, `D_r`, `²D_r` (node `lf-autform`)

Carrier: `matrixProjectiveDerived Q` (= `Ω(Q)/Z`, `Q` = `coordinateQuadOdd/Plus/Minus`).

Re-exports `af_pOmegaOdd_std_form` (`OrthOddMain`), `af_pOmegaPlus_std_form` (`OrthPlusMain`, `n ≥ 5`;
`n = 4` is `D4.lean`) and `af_pOmegaMinus_std_form` (`OrthMinusMain`, `n ≥ 4`).

Method: the corpus gives `matrixProjectiveImage Q = ⊤` (every automorphism is conjugation by a
semilinear similarity); then `O/Ω` is covered by `≤ 4` explicit representatives
(`1, s_t, h, s_t h`; reflection generation in even characteristic), the multiplier is realised by an
explicit similitude, and the field twist by `σ` (for minus: an isometry `q_{b,c} ∘ M = q_{σb,σc}` of
the anisotropic plane).
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.AutForm

open CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
open CFSG.ComponentClassification.CatalogueBOrthogonalPointData

variable {K : Type} [Field K]

end NikolovSegal.Quasisimple.LargeField.AutForm
