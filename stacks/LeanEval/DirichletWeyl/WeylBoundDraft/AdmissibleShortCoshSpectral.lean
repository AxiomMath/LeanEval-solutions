module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTest
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortJetPowers

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortCoshSpectral
open Complex MeasureTheory Set Filter
open scoped Topology ContDiff

/-- The literal corrected test in the original normalized cosh density. -/
def spectralBase (T Δ : ℝ)(w : ℂ) : ℂ :=
  -w*Complex.tan ((Real.pi:ℂ)*w)*AdmissibleShortTest.test T Δ (-I*w)/((Δ:ℂ)*(T:ℂ))

def spectral {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(T Δ y₁ y₂ v : ℝ)(w : ℂ) : ℂ :=
  (-2*w)^j*spectralBase T Δ w*GL2ComplexWeight.scaledJet χ 1 l (-I*w) y₁*
    GL2ComplexWeight.scaledJet χ 2 m (-I*w) y₂*Complex.exp (-2*w*(v:ℂ))

lemma factor_eq (T : ℝ)(w : ℂ) :
    ((-I*w)^2+1/4)/((T:ℂ)^2+1/4)=(1-(-2*w)^2)/(4*(T:ℂ)^2+1) := by
  have hd : (T:ℂ)^2+1/4≠0 := by
    have h : (T:ℂ)^2+1/4=Complex.ofReal (T^2+1/4) := by push_cast;rfl
    rw [h]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have he : 4*(T:ℂ)^2+1≠0 := by
    have h : 4*(T:ℂ)^2+1=Complex.ofReal (4*T^2+1) := by push_cast;rfl
    rw [h]
    exact Complex.ofReal_ne_zero.mpr (AdmissibleShortJetPowers.denominator_pos T).ne'
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma spectralBase_eq (T Δ : ℝ)(w : ℂ) : spectralBase T Δ w=
    ((1-(-2*w)^2)/(4*(T:ℂ)^2+1))*ShortCoshSpectral.spectralBase T Δ w := by
  unfold spectralBase AdmissibleShortTest.test ShortCoshSpectral.spectralBase
  rw [factor_eq]
  ring

/-- Exact jet decomposition, with the original polynomial test factor retained. -/
lemma spectral_decomposition {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (T Δ y₁ y₂ v : ℝ)(w : ℂ) :
    spectral χ j l m T Δ y₁ y₂ v w=
      (ShortCoshSpectral.spectral χ j l m T Δ y₁ y₂ v w-
       ShortCoshSpectral.spectral χ (j+2) l m T Δ y₁ y₂ v w)/(4*(T:ℂ)^2+1) := by
  simp only [spectral,spectralBase_eq,ShortCoshSpectral.spectral,pow_add]
  ring

lemma spectralBase_real (T Δ t : ℝ) : spectralBase T Δ ((t:ℂ)*I)=
    ((Δ:ℂ)*(T:ℂ))⁻¹*(t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ) := by
  have ht : -I*((t:ℂ)*I)=(t:ℂ) := by ring_nf;simp [I_sq]
  rw [spectralBase,ht,Complex.tan_eq_sin_div_cos,
    show (Real.pi:ℂ)*((t:ℂ)*I)=((Real.pi*t:ℝ):ℂ)*I by push_cast;ring,
    Complex.sin_mul_I,Complex.cos_mul_I]
  simp only [←Complex.ofReal_sinh,←Complex.ofReal_cosh,Real.tanh_eq_sinh_div_cosh,Complex.ofReal_div]
  ring_nf
  simp only [I_sq]
  ring

lemma spectral_zero_real {q : ℕ}(χ : DirichletCharacter ℂ q)(T Δ y₁ y₂ v t : ℝ) :
    spectral χ 0 0 0 T Δ y₁ y₂ v ((t:ℂ)*I)=
      ((Δ:ℂ)*(T:ℂ))⁻¹*((t:ℂ)*(Real.tanh (Real.pi*t):ℂ)*AdmissibleShortTest.test T Δ (t:ℂ)*
        GL2AFEWeight.weight χ 1 t y₁*GL2AFEWeight.weight χ 2 t y₂)*Complex.exp (-2*((t:ℂ)*I)*(v:ℂ)) := by
  have ht : -I*((t:ℂ)*I)=(t:ℂ) := by ring_nf;simp [I_sq]
  simp only [spectral,pow_zero,one_mul,spectralBase_real,ht]
  rw [←GL2ComplexWeight.weight,←GL2ComplexWeight.weight,GL2ComplexWeight.weight_real,GL2ComplexWeight.weight_real]
  ring

lemma differentiableOn_spectral {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (T v : ℝ){Δ y₁ y₂ : ℝ}(hΔ : 1≤Δ)(hy₁ : 0<y₁)(hy₂ : 0<y₂) :
    DifferentiableOn ℂ (spectral χ j l m T Δ y₁ y₂ v) {w | w.re∈Icc (0:ℝ) (1/4)} := by
  simp_rw [show spectral χ j l m T Δ y₁ y₂ v=fun w =>
    (ShortCoshSpectral.spectral χ j l m T Δ y₁ y₂ v w-
      ShortCoshSpectral.spectral χ (j+2) l m T Δ y₁ y₂ v w)/(4*(T:ℂ)^2+1) from
    funext (spectral_decomposition χ j l m T Δ y₁ y₂ v)]
  exact ((ShortCoshSpectral.differentiableOn_spectral χ j l m T v hΔ hy₁ hy₂).sub
    (ShortCoshSpectral.differentiableOn_spectral χ (j+2) l m T v hΔ hy₁ hy₂)).div_const _

lemma integrable_spectral_line {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    {T Δ y₁ y₂ : ℝ}(hΔ : 1≤Δ)(hDT : Δ≤T)(hy₁ : 0<y₁)(hy₂ : 0<y₂)(v : ℝ) :
    Integrable (fun t : ℝ => spectral χ j l m T Δ y₁ y₂ v ((t:ℂ)*I)) := by
  simp_rw [spectral_decomposition]
  exact ((ShortCoshAmplitude.integrable_spectral_line χ j l m hΔ hDT hy₁ hy₂ v).sub
    (ShortCoshAmplitude.integrable_spectral_line χ (j+2) l m hΔ hDT hy₁ hy₂ v)).div_const _

lemma spectral_neg {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(T Δ y₁ y₂ v : ℝ)(w : ℂ) :
    spectral χ j l m T Δ y₁ y₂ (-v) (-w)=(-1:ℂ)^j*spectral χ j l m T Δ y₁ y₂ v w := by
  simp only [spectral_decomposition,ShortCoshSpectral.spectral_neg,pow_add]
  norm_num
  ring

end DirichletWeylBound.AdmissibleShortCoshSpectral
