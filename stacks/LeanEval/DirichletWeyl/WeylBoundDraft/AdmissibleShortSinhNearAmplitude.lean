module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortCoshAmplitude
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallNear
public import LeanEval.DirichletWeyl.WeylBoundDraft.GrowingPacketFiniteJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhNearScale
public import LeanEval.DirichletWeyl.WeylBoundDraft.ShortSmallProductJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AdmissibleShortSinhNearAmplitude
open Complex Real Set
open scoped ContDiff

/-- Original mixed AFE jets are smooth in the physical sinh variable. -/
lemma smooth_jet {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) :
    ContDiff ℝ ∞ (fun v=>AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ v) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro j _ v
  rw [AdmissibleShortCoshAmplitude.iteratedDeriv_jet_v χ j l m hΔ hDT hy₁ hy₂]
  exact (AdmissibleShortCoshAmplitude.hasDerivAt_jet_v χ j l m hΔ hDT hy₁ hy₂ v).differentiableAt

/-- Fixed-support original nearzero AFE amplitude, with literal physical argument Rw/X. -/
def amplitude {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) (T Δ y₁ y₂ X R w : ℝ) : ℂ :=
  ShortSmallCutoff.cutoff w*AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ ((R/X)*w)

lemma smooth {q : ℕ} (χ : DirichletCharacter ℂ q) (l m : ℕ) {T Δ y₁ y₂ : ℝ}
    (hΔ : 1≤Δ) (hDT : Δ≤T) (hy₁ : 0<y₁) (hy₂ : 0<y₂) (X R : ℝ) :
    ContDiff ℝ ∞ (amplitude χ l m T Δ y₁ y₂ X R) :=
  ShortSmallCutoff.smooth.mul ((smooth_jet χ l m hΔ hDT hy₁ hy₂).comp (by fun_prop))

/-- The exact rescaled AFE jets cost only (1+TR/X)^j. All mixed AFE orders are retained. -/
theorem exists_bound (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ X R : ℝ),
      1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<X → 0<R → ∀j≤N,∀w : ℝ,
      ‖iteratedDeriv j (amplitude χ l m T Δ y₁ y₂ X R) w‖≤C*(1+T*R/X)^j := by
  choose c hc hb using fun j=>AdmissibleShortCoshAmplitude.exists_jet_bound j l m
  obtain ⟨A,hA,ha⟩ := GrowingPacketFiniteJets.exists_initial_segment_constant c N
  obtain ⟨D,hD,hd⟩ := ShortSmallCutoff.exists_derivative_bound N
  obtain ⟨L,hL,hl⟩ := ShortSmallProductJets.exists_product_constant N
  refine ⟨L*D*A,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR j hj w
  have hT : 0<T := by linarith
  let P : ℝ := 1+T*R/X
  have hP : 1≤P := le_add_of_nonneg_right (by positivity)
  have hs := smooth_jet χ l m hΔ hDT hy₁ hy₂
  have hcut (i : ℕ) (hi : i≤N) : ‖iteratedDeriv i ShortSmallCutoff.cutoff w‖≤D*P^i :=
    (hd i hi w).trans (le_mul_of_one_le_right hD.le (one_le_pow₀ hP))
  have hscale (i : ℕ) (hi : i≤N) :
      ‖iteratedDeriv i (fun v=>AdmissibleShortCoshAmplitude.jet χ 0 l m T Δ y₁ y₂ ((R/X)*v)) w‖≤A*P^i := by
    rw [iteratedDeriv_comp_const_smul (hs.of_le (by simp)) (R/X),norm_smul,Real.norm_eq_abs,
      abs_pow,abs_of_pos (div_pos hR hX),AdmissibleShortCoshAmplitude.iteratedDeriv_jet_v χ i l m hΔ hDT hy₁ hy₂]
    have hci : 0≤c i := (hc i).le
    have he : Real.exp (-|R/X*w|/2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (R/X*w)])
    calc
      _ ≤ (R/X)^i*(c i*T^i*Real.exp (-|R/X*w|/2)) := mul_le_mul_of_nonneg_left
        (hb i χ T Δ y₁ y₂ (R/X*w) hΔ hDT hy₁ hy₂) (by positivity)
      _ ≤ (R/X)^i*(c i*T^i) := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) he) (by positivity)
      _ ≤ (R/X)^i*(A*T^i) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ha i hi) (by positivity)) (by positivity)
      _ = A*(T*R/X)^i := by simp only [div_pow,mul_pow];ring
      _ ≤ A*P^i := by gcongr;dsimp [P];linarith
  exact (hl _ _ ShortSmallCutoff.smooth (hs.comp (by fun_prop)) w D A P hD.le hA.le hP hcut hscale j hj).trans_eq (by rfl)

/-- On the genuine original resonance band, every fixed-support AFE jet costs at most
C(1+R)^j; the Gaussian center T has canceled against the actual spatial scale X. -/
theorem exists_middle_bound (N l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (T Δ y₁ y₂ X R : ℝ),
      1≤Δ → Δ≤T → 0<y₁ → 0<y₂ → 0<X → 0<R → T/(64*Real.pi)≤X → ∀j≤N,∀w : ℝ,
      ‖iteratedDeriv j (amplitude χ l m T Δ y₁ y₂ X R) w‖≤C*(1+R)^j := by
  obtain ⟨A,hA,ha⟩ := exists_bound N l m
  refine ⟨A*(64*Real.pi)^N,by positivity,?_⟩
  intro q χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR hTX j hj w
  apply (ha χ T Δ y₁ y₂ X R hΔ hDT hy₁ hy₂ hX hR j hj w).trans
  have hb := SinhNearScale.jet_scale_bound (by linarith : 0≤T) hX hR.le hTX hj
  exact (mul_le_mul_of_nonneg_left hb hA.le).trans_eq (by ring)
end DirichletWeylBound.AdmissibleShortSinhNearAmplitude
