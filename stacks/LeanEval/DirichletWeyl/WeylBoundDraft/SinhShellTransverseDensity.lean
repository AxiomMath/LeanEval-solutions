module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortSinhVectorLocalization
public import LeanEval.DirichletWeyl.WeylBoundDraft.UniformSupportIntegralJet

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellTransverseDensity
open AdmissibleShortSinhTransverseRetained AdmissibleShortSinhShellSupport GaussianTransverseChart

/-- Globally smooth phase multiplier agreeing with the exact original multiplier on the shell. -/
def osc (b y r w : ℝ) : ℂ :=
  Complex.exp (((-2*y*Real.log r:ℝ):ℂ)*I)*
    Complex.exp ((SinhShellSignedPhase.phase b y r w:ℂ)*I)

lemma smooth_osc (b y r : ℝ) : ContDiff ℝ ∞ (osc b y r) :=
  contDiff_const.mul (((Complex.ofRealCLM.contDiff.comp
    (SinhShellSignedPhase.smooth b y r)).mul contDiff_const).cexp)

lemma osc_original {r : ℝ}(hr : 0<r)(b y : ℝ){w : ℝ}(hw : w∈Icc (1/2:ℝ) 2) :
    osc b y r w=Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) := by
  rw [osc,←Complex.exp_add,SinhShellSignedPhase.original hr (by linarith only [hw.1] : 1/4≤w)]
  congr 1
  push_cast
  ring

/-- The true original shell spectral density, before broad H-prefactors or arithmetic assembly. -/
def density {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R y : ℝ)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) : ℂ :=
  ∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I)*
    retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)

lemma regularized {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u R y : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) :
    density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z=
      ∫w : ℝ,osc b y r w*retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w) := by
  unfold density
  congr 1
  funext w
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · rw [osc_original hr b y hw]
  · have hz : retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 := by
      by_contra hn
      exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2
    simp only [hz,mul_zero]

lemma smooth {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R y : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) := by
  have he : density χ j l m σ s T Δ b Y₁ Y₂ u r R y a=
      fun z=>∫w : ℝ,osc b y r w*retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w) :=
    funext (regularized χ j l m σ s T Δ b Y₁ Y₂ u R y hr a)
  rw [he]
  apply JointSmoothIntegral.contDiff_integral_uniform_support volume
    (F:=fun p : ProductMellin.Space 4×ℝ=>osc b y r p.2*retained χ j l m σ s T Δ b Y₁ Y₂ u r R a p)
    (((smooth_osc b y r).comp contDiff_snd).mul
      (AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a)) isCompact_Icc
  intro z w hw
  have hz : retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 := by
    by_contra hn
    exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2
  simp only [hz,mul_zero]

/-- Every genuine transverse derivative commutes with the exact original shell integral. -/
lemma jet_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)
    (Y₁ Y₂ u R y : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(z : ProductMellin.Space 4) :
    iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z=
      ∫w : ℝ,Complex.exp ((SinhResidualPhase.phase (-b) y (r*w):ℂ)*I) •
        AdmissibleShortSinhVectorLocalization.jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z w := by
  let F := retained χ j l m σ s T Δ b Y₁ Y₂ u r R a
  have hF := AdmissibleShortSinhTransverseRetained.smooth χ j l m σ hs hΔ hDT hb Y₁ Y₂ u r R a
  let G : ProductMellin.Space 4×ℝ→ℂ := fun p=>osc b y r p.2*F p
  have hG : ContDiff ℝ ∞ G := ((smooth_osc b y r).comp contDiff_snd).mul hF
  have hz (z : ProductMellin.Space 4)(w : ℝ)(hw : w∉Icc (1/2:ℝ) 2) : G (z,w)=0 := by
    have hh : F (z,w)=0 := by
      by_contra hn
      exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2
    simp only [G,hh,mul_zero]
  have he : density χ j l m σ s T Δ b Y₁ Y₂ u r R y a=fun z=>∫w : ℝ,G (z,w) :=
    funext (regularized χ j l m σ s T Δ b Y₁ Y₂ u R y hr a)
  rw [he,UniformSupportIntegralJet.jet_eq volume hG isCompact_Icc hz]
  congr 1
  funext w
  have hsmooth := hF.comp (contDiff_id.prodMk (contDiff_const (c:=w)))
  have hj := iteratedFDeriv_const_smul_apply' (x:=z) (a:=osc b y r w)
    (hsmooth.contDiffAt.of_le (by simp : (J:ℕ∞ω)≤∞))
  change iteratedFDeriv ℝ J (fun z=>G (z,w)) z=osc b y r w •
    AdmissibleShortSinhVectorLocalization.jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z w at hj
  rw [hj]
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · rw [osc_original hr b y hw]
  · have hjz : AdmissibleShortSinhVectorLocalization.jet χ J j l m σ s T Δ b Y₁ Y₂ u r R a z w=0 := by
      by_contra hn
      exact hw (AdmissibleShortSinhVectorLocalization.support χ J j l m σ s T Δ b Y₁ Y₂ u r R a z hn)
    rw [hjz]
    ext v
    simp

/-- Uniform nonstationary bounds for actual derivatives of the original shell density. -/
theorem exists_bound : ∃K : ℝ,1≤K ∧ ∀M N J j l m : ℕ,∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R y : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤Real.exp (u+z 3) →
      0<r → r≤1/2 → scaled a z∈parameterBox →
      (K*|y|≤T*r ∨ 4*K*T*r≤|y| ∨ 0≤b*y) →
      ‖iteratedFDeriv ℝ J (density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M/(T*r+|y|)^N := by
  obtain ⟨K,hK,hb⟩ := AdmissibleShortSinhVectorLocalization.exists_bound
  refine ⟨K,hK,?_⟩
  intro M N J j l m
  obtain ⟨C,hC,hb⟩ := hb M N J j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hout
  rw [jet_eq χ J j l m σ hs hΔ (by nlinarith only [hΔ,hDT] : Δ≤T) hbt.le Y₁ Y₂ u R y hr a z]
  exact hb χ σ s T Δ b Y₁ Y₂ u r R y a z hσ hs hΔ hDT hbt hL hr hr1 ha hout

end DirichletWeylBound.SinhShellTransverseDensity
