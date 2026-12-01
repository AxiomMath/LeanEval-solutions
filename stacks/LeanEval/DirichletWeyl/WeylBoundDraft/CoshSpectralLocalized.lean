module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshSpectralSigns
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoshLocalizedPlus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real MeasureTheory Set
open scoped ContDiff FourierTransform ComplexConjugate
namespace DirichletWeylBound.CoshSpectralLocalized
open CoshNormalForm CoshLocalizedAmplitude CoshLocalizedPlus CoshSpectralSigns

/-- Actual even derivatives of the localized normal-form spectral amplitude. -/
def coefficient {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    (T y₁ y₂ : ℝ) (j : ℕ) : ℂ :=
  iteratedDeriv (2*j) (localized (normalizedAmplitude χ l m T y₁ y₂)) 0

def profile {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    (T y₁ y₂ s x : ℝ) : ℂ :=
  ∑ j∈Finset.range N, CoshSpectralOperator.coefficient s x j*coefficient χ l m T y₁ y₂ j

def signedMain {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    (T y₁ y₂ s x : ℝ) : ℂ :=
  Complex.exp (I*((s*x : ℝ) : ℂ))*(prefactor s x*profile χ N l m T y₁ y₂ s x)

def signedRemainder {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    (T y₁ y₂ s x : ℝ) : ℂ :=
  localizedIntegral χ l m T y₁ y₂ (s*x)-signedMain χ N l m T y₁ y₂ s x

/-- Both signs, with every finite correction retained. -/
def main {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ :=
  (1/(Real.pi : ℂ))*(T : ℂ)^2*
    (signedMain χ N l m T y₁ y₂ 1 x+signedMain χ N l m T y₁ y₂ (-1) x)

def remainder {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    (T y₁ y₂ x : ℝ) : ℂ :=
  localizedPlus χ l m T y₁ y₂ x-main χ N l m T y₁ y₂ x

lemma profile_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (s x : ℝ) :
    profile χ N l m T y₁ y₂ s x=
      CoshSpectralOperator.expansion N s x (actualSchwartz χ l m hT hy₁ hy₂) 0 := by
  rw [CoshSpectralOperator.expansion_apply]
  rfl

/-- The remainder equals the concrete signed Fourier Taylor remainder, including its phases. -/
lemma signedRemainder_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    {T y₁ y₂ s x : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (hs : s^2=1) (hx : 0<x) :
    signedRemainder χ N l m T y₁ y₂ s x=
      Complex.exp (I*((s*x : ℝ) : ℂ))*prefactor s x*
        CoshSpectralSigns.signedRemainder N s x (actualSchwartz χ l m hT hy₁ hy₂) := by
  rw [signedRemainder,localizedIntegral_normal_form χ l m hT hy₁ hy₂,
    CoshSpectralSigns.signed_expansion N hs hx,signedMain,profile_eq χ N l m hT hy₁ hy₂]
  ring

lemma exists_signed_bound (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ s x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → s^2=1 → 0<x →
      ‖signedRemainder χ N l m T y₁ y₂ s x‖≤C*T^(2*N+2)*x^(-1/2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := CoshSpectralSigns.exists_bound N
  obtain ⟨D,hD,hDb⟩ := CoshSpectralMoments.exists_actual_masses (2*N+2) l m
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro q χ T y₁ y₂ s x hT hy₁ hy₂ hs hx
  rw [signedRemainder,localizedIntegral_normal_form χ l m hT hy₁ hy₂,signedMain,
    profile_eq χ N l m hT hy₁ hy₂,← mul_sub,norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
  exact (hCb _ (D*T^(2*N+2)) (by positivity) (hDb χ hT hy₁ hy₂) s x hs hx).trans_eq (by ring)

lemma localizedPlus_eq_signed {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    localizedPlus χ l m T y₁ y₂ x=(1/(Real.pi : ℂ))*(T : ℂ)^2*
      (localizedIntegral χ l m T y₁ y₂ x+localizedIntegral χ l m T y₁ y₂ (-x)) := by
  rw [localizedPlus_eq_full χ l m hT hy₁ hy₂,
    CoshLocalizedCosine.cosine_eq _ (contDiff_normalizedAmplitude χ l m hT hy₁ hy₂).continuous]
  change (2/(Real.pi : ℂ))*(T : ℂ)^2*((1/2 : ℂ)*(localizedIntegral χ l m T y₁ y₂ x+localizedIntegral χ l m T y₁ y₂ (-x)))=_
  ring

lemma remainder_eq_signed {q : ℕ} (χ : DirichletCharacter ℂ q) (N l m : ℕ)
    {T y₁ y₂ : ℝ} (hT : 1≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (x : ℝ) :
    remainder χ N l m T y₁ y₂ x=(1/(Real.pi : ℂ))*(T : ℂ)^2*
      (signedRemainder χ N l m T y₁ y₂ 1 x+signedRemainder χ N l m T y₁ y₂ (-1) x) := by
  rw [remainder,localizedPlus_eq_signed χ l m hT hy₁ hy₂]
  simp only [main,signedRemainder,one_mul,neg_one_mul]
  ring

/-- Genuine arbitrary finite spectral expansion, with its order-dependent T power explicit. -/
theorem exists_remainder_bound (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T y₁ y₂ x : ℝ),
      1≤T → 0<y₁ → 0<y₂ → 0<x →
      ‖remainder χ N l m T y₁ y₂ x‖≤C*T^(2*N+4)*x^(-1/2-(N : ℝ)) := by
  obtain ⟨C,hC,hCb⟩ := exists_signed_bound N l m
  refine ⟨2*C/Real.pi,by positivity,?_⟩
  intro q χ T y₁ y₂ x hT hy₁ hy₂ hx
  rw [remainder_eq_signed χ N l m hT hy₁ hy₂,norm_mul,norm_mul,norm_div,norm_one,
    norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_nonneg (by linarith : 0≤T)]
  have hp := hCb χ T y₁ y₂ 1 x hT hy₁ hy₂ (by norm_num) hx
  have hm := hCb χ T y₁ y₂ (-1) x hT hy₁ hy₂ (by norm_num) hx
  calc
    _ ≤ (1/Real.pi)*T^2*(2*(C*T^(2*N+2)*x^(-1/2-(N : ℝ)))) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (by positivity)
    _ = _ := by rw [show 2*N+4=(2*N+2)+2 by omega,pow_add];ring

lemma coefficient_zero {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ : ℝ) :
    coefficient χ l m T y₁ y₂ 0=normalizedAmplitude χ l m T y₁ y₂ 0 := by
  simp [coefficient,localized_zero]

lemma signedMain_one {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ s x : ℝ) :
    signedMain χ 1 l m T y₁ y₂ s x=
      Complex.exp (I*((s*x : ℝ) : ℂ))*prefactor s x*normalizedAmplitude χ l m T y₁ y₂ 0 := by
  simp [signedMain,profile,CoshSpectralOperator.coefficient,coefficient_zero,mul_assoc]

/-- J=1 agrees exactly with the preexisting leading signed-cosh amplitude. -/
lemma main_one {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T y₁ y₂ x : ℝ) :
    main χ 1 l m T y₁ y₂ x=stationaryMain χ l m T y₁ y₂ x := by
  rw [main,signedMain_one,signedMain_one]
  have hp : Complex.exp (I*(((1 : ℝ)*x : ℝ) : ℂ))*prefactor 1 x=CoshLocalizedCosine.phaseFactor x := by
    rw [CoshLocalizedCosine.phaseFactor_eq,prefactor_one]
    simp
  have hm : Complex.exp (I*(((-1 : ℝ)*x : ℝ) : ℂ))*prefactor (-1) x=conj (CoshLocalizedCosine.phaseFactor x) := by
    rw [← hp,map_mul,prefactor_conj,← Complex.exp_conj]
    simp
  rw [hp,hm,← add_mul,CoshLocalizedCosine.phaseFactor_add_conj]
  unfold stationaryMain
  ring

end DirichletWeylBound.CoshSpectralLocalized
