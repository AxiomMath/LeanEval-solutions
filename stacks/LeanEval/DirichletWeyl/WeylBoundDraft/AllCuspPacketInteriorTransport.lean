module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketRectangle
public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspPacketGrowth
public import LeanEval.DirichletWeyl.WeylBoundDraft.StripDecayResidue

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspPacketInteriorTransport
open Complex MeasureTheory Filter Set Topology VerticalContour
open AllCuspLogPackets AllCuspComplexLogPackets AllCuspMeromorphicPacket AllCuspPacketRectangle
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

lemma centered_decay (i j : SingularCusp χ) (g h : Test) :
    ∃ C : ℝ, 0<C ∧ ∀ x ∈ uIcc (-(1/4:ℝ)) (1/4), ∀ t : ℝ,
      ‖centered χ i j g h ((x:ℂ)+(t:ℂ)*I)‖≤C/(1+|t|)^2 := by
  obtain ⟨C,hC,hb⟩ := AllCuspPacketGrowth.exists_kernelCompleted_decay χ i j g h 2
  refine ⟨C,hC,?_⟩
  intro x hx t
  rw [uIcc_of_le (by norm_num)] at hx
  have hs : x+1 ∈ Icc (3/4:ℝ) (5/4) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have he : ((x:ℂ)+(t:ℂ)*I)+1=((x+1:ℝ):ℂ)+I*(t:ℂ) := by push_cast; ring
  rw [centered,he]
  apply (le_div_iff₀ (by positivity : (0:ℝ)<(1+|t|)^2)).mpr
  simpa only [mul_comm] using hb (x+1) hs t

lemma vertical_centered (i j : SingularCusp χ) (g h : Test) {a : ℝ} (ha : a ≠ 0) :
    verticalIntegral (fun z=>centered χ i j g h z/z) a=
      ∫ t : ℝ,kernel χ i j g h (((a+1:ℝ):ℂ)+I*(t:ℂ)) := by
  unfold verticalIntegral
  apply integral_congr_ae
  filter_upwards [] with t
  have hn : (a:ℂ)+(t:ℂ)*I ≠ 0 := by
    intro he
    exact ha (by simpa using congrArg Complex.re he)
  rw [←centered_quotient χ i j g h hn]
  congr 1
  push_cast
  ring

/-- First genuine infinite contour shift for the actual all-cusp kernel.
Both integrability and horizontal-edge disappearance are supplied by proved growth/decay. -/
lemma integral_shift (i j : SingularCusp χ) (g h : Test) :
    (∫ t : ℝ,kernel χ i j g h ((5/4:ℂ)+I*(t:ℂ)))-
      (∫ t : ℝ,kernel χ i j g h ((3/4:ℂ)+I*(t:ℂ)))=
      (2*Real.pi:ℂ)*AllCuspPacketPrincipalParts.residueCoefficient χ i j g h 1 := by
  have H := StripDecayResidue.vertical_residue_of_decay (centered χ i j g h)
    (by norm_num : (0:ℝ)<1/4) (differentiableOn_centered χ i j g h (by norm_num) (by norm_num))
    (centered_decay χ i j g h)
  rw [vertical_centered χ i j g h (by norm_num : (1/4:ℝ)≠0),
    vertical_centered χ i j g h (by norm_num : -(1/4:ℝ)≠0)] at H
  norm_num only [show (1/4:ℝ)+1=5/4 by norm_num,show -(1/4:ℝ)+1=3/4 by norm_num,
    Complex.ofReal_div,Complex.ofReal_ofNat] at H
  simpa only [centered,zero_add,AllCuspResidueOne.residue_eq] using H

end DirichletWeylBound.AllCuspPacketInteriorTransport
