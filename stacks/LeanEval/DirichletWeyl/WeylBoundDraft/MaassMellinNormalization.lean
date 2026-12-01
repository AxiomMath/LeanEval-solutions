module
public import LeanEval.DirichletWeyl.WeylBoundDraft.MaassGammaPair

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace DirichletWeylBound.MaassMellinNormalization
open Complex
variable {q : ℕ}

/-- Scalar converting the even axis Mellin normalization to the GL2 completion. -/
def evenScale (Q : ℝ) (ρ : ℂ) : ℂ := 2*(Real.sqrt Q:ℂ)/ρ

/-- Scalar converting the odd weighted horizontal derivative to the GL2 completion. -/
def oddScale (Q : ℝ) (ρ : ℂ) : ℂ := (Real.sqrt Q:ℂ)/(I*(Real.pi:ℂ)*ρ)

lemma evenScale_ne_zero {Q : ℝ} (hQ : 0<Q) {ρ : ℂ} (hρ : ρ≠0) : evenScale Q ρ≠0 := by
  unfold evenScale
  exact div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ).ne')) hρ

lemma oddScale_ne_zero {Q : ℝ} (hQ : 0<Q) {ρ : ℂ} (hρ : ρ≠0) : oddScale Q ρ≠0 := by
  unfold oddScale
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hQ).ne')
    (mul_ne_zero (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) hρ)

/-- Exact conversion of arithmetic's even Mellin constant rho1/2, with no hidden conductor factor. -/
theorem even_constant (χ : DirichletCharacter ℂ q) (hχ : χ.Even) {Q : ℝ} (hQ : 0<Q)
    {ρ : ℂ} (hρ : ρ≠0) (s ν L : ℂ) :
    evenScale Q ρ*((Q:ℂ)^(s-1/2)*((ρ/2)*(Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*L))=
      (Q:ℂ)^s*(χ.gammaFactor (s+ν)*χ.gammaFactor (s-ν))*L := by
  rw [MaassGammaPair.even_pair χ hχ]
  unfold evenScale
  calc
    _ = ((Real.sqrt Q:ℂ)*(Q:ℂ)^(s-1/2))*((Real.pi:ℂ)^(-s)*Gamma ((s+ν)/2)*Gamma ((s-ν)/2)*L) := by
      field_simp
    _ = _ := by rw [MaassGammaPair.conductor_shift hQ]; ring

/-- Exact conversion of arithmetic's odd Mellin constant I*rho1, including the necessary inverse pi. -/
theorem odd_constant (χ : DirichletCharacter ℂ q) (hχ : χ.Odd) {Q : ℝ} (hQ : 0<Q)
    {ρ : ℂ} (hρ : ρ≠0) (s ν L : ℂ) :
    oddScale Q ρ*((Q:ℂ)^(s-1/2)*((I*ρ)*(Real.pi:ℂ)^(-s)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*L))=
      (Q:ℂ)^s*(χ.gammaFactor (s+ν)*χ.gammaFactor (s-ν))*L := by
  rw [MaassGammaPair.odd_pair χ hχ]
  unfold oddScale
  calc
    _ = ((Real.sqrt Q:ℂ)*(Q:ℂ)^(s-1/2))*((Real.pi:ℂ)^(-s)/(Real.pi:ℂ)*Gamma ((s+1+ν)/2)*Gamma ((s+1-ν)/2)*L) := by
      field_simp
    _ = _ := by rw [MaassGammaPair.conductor_shift hQ,MaassGammaPair.pi_shift]; ring

end DirichletWeylBound.MaassMellinNormalization
