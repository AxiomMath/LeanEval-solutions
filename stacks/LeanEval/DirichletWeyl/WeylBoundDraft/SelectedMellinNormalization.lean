module
public import LeanEval.DirichletWeyl.WeylBoundDraft.SelectedGammaUncompletion
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinNormalization
import all LeanEval.DirichletWeyl.WeylBoundDraft.MaassMellinNormalization

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.SelectedMellinNormalization
open Complex SelectedGammaUncompletion MaassMellinNormalization

/-- Even selected Gamma pair at arbitrary complex spectral order. -/
theorem even_pair (s ν : ℂ) : gammaPair false ν s=
    (Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2) := by
  simpa only [gammaPair,shift,Bool.false_eq_true,ite_false,add_zero] using
    MaassGammaPair.gammaReal_pair s ν

/-- Odd selected Gamma pair; the extra inverse pi is part of its exact normalization. -/
theorem odd_pair (s ν : ℂ) : gammaPair true ν s=
    (Real.pi:ℂ)^(-(s+1))*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2) := by
  simpa only [gammaPair,shift,ite_true] using MaassGammaPair.gammaReal_pair (s+1) ν

/-- Even Mellin normalization for the true selected pair, independent of character parity. -/
theorem even_constant {Q : ℝ} (hQ : 0<Q) {ρ : ℂ} (hρ : ρ≠0) (s ν L : ℂ) :
    evenScale Q ρ*((Q:ℂ)^(s-1/2)*((ρ/2)*(Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*L))=
      (Q:ℂ)^s*gammaPair false ν s*L := by
  rw [even_pair]
  unfold evenScale
  calc
    _ = ((Real.sqrt Q:ℂ)*(Q:ℂ)^(s-1/2))*((Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*L) := by
      field_simp
    _ = _ := by rw [MaassGammaPair.conductor_shift hQ]; ring

/-- Odd Mellin normalization for the true selected pair, independent of character parity. -/
theorem odd_constant {Q : ℝ} (hQ : 0<Q) {ρ : ℂ} (hρ : ρ≠0) (s ν L : ℂ) :
    oddScale Q ρ*((Q:ℂ)^(s-1/2)*((I*ρ)*(Real.pi:ℂ)^(-s)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*L))=
      (Q:ℂ)^s*gammaPair true ν s*L := by
  rw [odd_pair]
  unfold oddScale
  calc
    _ = ((Real.sqrt Q:ℂ)*(Q:ℂ)^(s-1/2))*((Real.pi:ℂ)^(-s)/(Real.pi:ℂ)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*L) := by
      field_simp
    _ = _ := by rw [MaassGammaPair.conductor_shift hQ,MaassGammaPair.pi_shift]; ring

end DirichletWeylBound.SelectedMellinNormalization
