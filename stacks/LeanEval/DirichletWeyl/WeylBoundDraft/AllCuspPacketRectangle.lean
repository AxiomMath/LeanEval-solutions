module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspResidueOne
public import LeanEval.DirichletWeyl.WeylBoundDraft.FiniteRectangleResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketRectangle
open Complex Filter Set Topology AllCuspLogPackets AllCuspComplexLogPackets
open AllCuspMeromorphicPacket AllCuspScatteringPole FiniteRectangleResidue
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- Center the true analytic regularization at its possible pole one. -/
def centered (i j : SingularCusp χ) (g h : Test) (z : ℂ) : ℂ :=
  kernelCompleted χ i j g h (z+1)

lemma differentiableOn_centered (i j : SingularCusp χ) (g h : Test) {c : ℝ} (hc : 0<c)
    (hc' : c<1/2) : DifferentiableOn ℂ (centered χ i j g h) {z | z.re ∈ uIcc (-c) c} := by
  intro z hz
  have hz' : -(1/2:ℝ)<z.re := by
    rw [uIcc_of_le (by linarith : -c≤c)] at hz
    linarith [hz.1]
  exact ((analyticAt_kernelCompleted χ i j g h (s:=z+1) (by simp; linarith)).differentiableAt.comp z
    (differentiableAt_id.add_const 1)).differentiableWithinAt

lemma centered_quotient (i j : SingularCusp χ) (g h : Test) {z : ℂ} (hz : z ≠ 0) :
    kernel χ i j g h (z+1)=centered χ i j g h z/z := by
  have hne : z+1 ≠ 1 := by simpa using hz
  apply (eq_div_iff hz).mpr
  rw [centered,kernelCompleted_eq χ i j g h hne]
  ring

/-- Exact finite rectangle transport for the actual kernel, with every horizontal edge retained.
The strip stays strictly right of the explicit threshold pole one-half. -/
lemma boundary_eq_residue (i j : SingularCusp χ) (g h : Test) {c T : ℝ}
    (hc : 0<c) (hc' : c<1/2) (hT : T ≠ 0) :
    boundary (fun z=>kernel χ i j g h (z+1)) c T=
      AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 *
        boundary (fun z : ℂ=>z⁻¹) c T := by
  rw [boundary_congr hc hT (fun z hz=>centered_quotient χ i j g h hz),
    boundary_quotient _ hc hT (differentiableOn_centered χ i j g h hc hc'),
    AllCuspResidueOne.residue_eq]
  simp [centered]

/-- The total finite boundary tends to the actual residue; no horizontal-edge vanishing is inferred. -/
lemma tendsto_boundary (i j : SingularCusp χ) (g h : Test) {c : ℝ}
    (hc : 0<c) (hc' : c<1/2) :
    Tendsto (fun T=>boundary (fun z=>kernel χ i j g h (z+1)) c T) atTop
      (𝓝 (AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1*(I*(2*Real.pi:ℂ)))) := by
  apply ((tendsto_const_nhds (x:=AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1)).mul
    (tendsto_boundary_inverse c hc)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (boundary_eq_residue χ i j g h hc hc' hT.ne').symm

end DirichletWeylBound.AllCuspPacketRectangle
