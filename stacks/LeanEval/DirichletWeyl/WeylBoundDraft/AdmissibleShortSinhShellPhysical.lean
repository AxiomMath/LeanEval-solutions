module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellPath

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortSinhShellPhysical
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity SinhShellPath
open AdmissibleShortSinhShellSupport TriplePhaseStationaryJets

lemma norm_zero_parameter_jet (F : ℝ→Param→ℂ)(p : Param)(u : ℝ)(J : ℕ) :
    ‖iteratedFDeriv ℝ J (fun u=>iteratedFDeriv ℝ 0 (F u) p) u‖=
      ‖iteratedFDeriv ℝ J (fun u=>F u p) u‖ :=
  (continuousMultilinearCurryFin0 ℝ Param ℂ).symm.norm_iteratedFDeriv_comp_left (fun u=>F u p) u J

lemma contDiff_packet {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(Y₁ Y₂ : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ×Param=>packet χ j l m σ s T Δ b Y₁ Y₂ x.1 x.2) :=
  TriplePhaseParameterJets.contDiff_family σ (contDiff_amplitude χ j l m hs hΔ hDT hb Y₁ Y₂)
    compact_commonSupport (amplitude_zero χ j l m s T Δ b Y₁ Y₂)

/-- The actual shell packet along its moving Gaussian scale and the true Delta-scaled coordinate. -/
def physical {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ L r : ℝ)(a : Fin 3→ℝ)(w : ℝ) : ℂ :=
  packet χ j l m σ s T Δ b Y₁ Y₂ (Real.log (L*scale (r,w))) (point r w a (Δ*r*w))

lemma physical_eq {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ X r w : ℝ)(a : Fin 3→ℝ)(hr : r≠0)(hw : 1/2≤w) :
    physical χ j l m σ s T Δ b Y₁ Y₂ (X*r) r a w=
      packet χ j l m σ s T Δ b Y₁ Y₂ (Real.log (X*Real.sinh (r*w))) (point r w a (Δ*(r*w))) := by
  rw [physical,physical_scale hr hw]
  congr 2
  ring

lemma contDiff_physical {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ : ℝ){s T Δ b L : ℝ}(hs : s^2=1)(hΔ : 1≤Δ)(hDT : Δ≤T)(hb : |b|≤T)(hL : 0<L)
    (Y₁ Y₂ r : ℝ)(a : Fin 3→ℝ) :
    ContDiff ℝ ∞ (physical χ j l m σ s T Δ b Y₁ Y₂ L r a) := by
  have hu : ContDiff ℝ ∞ (fun w=>Real.log (L*scale (r,w))) :=
    (contDiff_const.mul (contDiff_scale.comp (contDiff_const.prodMk contDiff_id))).log
      (fun w=>(mul_pos hL (scale_pos (r,w))).ne')
  have hp : ContDiff ℝ ∞ (fun w=>point r w a (Δ*r*w)) := by
    have he : (fun w=>point r w a (Δ*r*w))=(fun w=>w • velocity (Δ*r)+point r 0 a 0) :=
      funext (fun w=>point_affine r (Δ*r) w a)
    rw [he]
    exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hc := (contDiff_packet χ j l m σ hs hΔ hDT hb Y₁ Y₂).comp (hu.prodMk hp)
  change ContDiff ℝ ∞ (fun w=>packet χ j l m σ s T Δ b Y₁ Y₂
    (Real.log (L*scale (r,w))) (point r w a (Δ*r*w)))
  simpa only [Function.comp_def] using hc

/-- Genuine shell differentiation includes BOTH moving H and W. Packet decay absorbs its W velocity. -/
theorem exists_bound (M j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ L r : ℝ)(a : Fin 3→ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 2≤L → r∈Icc (0:ℝ) (1/2) → a∈parameterBox →
      ∀w∈Icc (1/2:ℝ) 2,
      ‖physical χ j l m σ s T Δ b Y₁ Y₂ L r a w‖≤C*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M ∧
      ‖deriv (physical χ j l m σ s T Δ b Y₁ Y₂ L r a) w‖≤C*(L/2)^(-3/2:ℝ)/(1+|Δ*r*w|)^M := by
  obtain ⟨C₀,hC₀,h₀⟩ := AdmissibleShortSinhShellSupport.exists_bound M 0 0 j l m
  obtain ⟨C₁,hC₁,h₁⟩ := AdmissibleShortSinhShellSupport.exists_bound M 1 0 j l m
  obtain ⟨C₂,hC₂,h₂⟩ := AdmissibleShortSinhShellSupport.exists_bound (M+1) 0 1 j l m
  obtain ⟨D,hD,hDb⟩ := exists_logVelocity_bound
  refine ⟨C₀+C₁*D+2*C₂,by positivity,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ L r a hσ hs hΔ hDT hbt hL hr ha w hw
  have hL0 : 0<L := by linarith
  have hΔ0 : 0<Δ := by linarith
  have hDT' : Δ≤T := by nlinarith only [hΔ,hDT]
  have hscale : L/2≤L*scale (r,w) := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (scale_lower (r:=r) hw.1) hL0.le
  have hH : 1≤L*scale (r,w) := by linarith
  have hrpow : (L*scale (r,w))^(-3/2:ℝ)≤(L/2)^(-3/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hscale (by norm_num)
  let F := packet χ j l m σ s T Δ b Y₁ Y₂
  let p := point r w a (Δ*r*w)
  let u := Real.log (L*scale (r,w))
  let E := (L/2)^(-3/2:ℝ)
  let Z := 1+|Δ*r*w|
  have hE : 0<E := Real.rpow_pos_of_pos (by positivity) _
  have hZ : 0<Z := by dsimp [Z];positivity
  have hb₀ := h₀ χ σ s T Δ b Y₁ Y₂ r w (Δ*r*w) a hσ hs hΔ hDT hbt hr hw ha _ hH
  have hb₁ := h₁ χ σ s T Δ b Y₁ Y₂ r w (Δ*r*w) a hσ hs hΔ hDT hbt hr hw ha _ hH
  have hb₂ := h₂ χ σ s T Δ b Y₁ Y₂ r w (Δ*r*w) a hσ hs hΔ hDT hbt hr hw ha _ hH
  simp only [norm_iteratedFDeriv_zero] at hb₀ hb₂
  rw [norm_zero_parameter_jet] at hb₁
  simp only [norm_iteratedFDeriv_one] at hb₁ hb₂
  have hb₁' : ‖fderiv ℝ (fun u=>F u p) u‖≤C₁*E/Z^M := hb₁.trans (by gcongr)
  have hb₂' : ‖fderiv ℝ (F u) p‖≤C₂*E/Z^(M+1) := hb₂.trans (by gcongr)
  have hV : 0≤Δ*r := mul_nonneg hΔ0.le hr.1
  have hvel : 1+Δ*r≤2*Z := by
    dsimp [Z]
    rw [abs_of_nonneg (mul_nonneg hV (by linarith [hw.1]))]
    nlinarith only [mul_le_mul_of_nonneg_left hw.1 hV]
  have hpowers : (C₂*E/Z^(M+1))*(1+Δ*r)≤(2*C₂)*E/Z^M := by
    calc
      _ ≤ (C₂*E/Z^(M+1))*(2*Z) := mul_le_mul_of_nonneg_left hvel (by positivity)
      _ = _ := by rw [pow_succ];field_simp
  constructor
  · have hb₀' : ‖physical χ j l m σ s T Δ b Y₁ Y₂ L r a w‖≤C₀*E/Z^M := hb₀.trans (by gcongr)
    exact hb₀'.trans (by gcongr;linarith only [mul_nonneg hC₁.le (by linarith only [hD] : 0≤D),hC₂])
  · have hF := contDiff_packet χ j l m σ hs hΔ hDT' hbt.le Y₁ Y₂
    have h := ProductDerivativeBound.norm_deriv_comp_le
      (hF.differentiable (by simp) (u,p)) (hasDerivAt_logPhysical hL0 r w) (hasDerivAt_point r (Δ*r) w a)
    change ‖deriv (physical χ j l m σ s T Δ b Y₁ Y₂ L r a) w‖≤_ at h
    apply h.trans
    calc
      _ ≤ (C₁*E/Z^M)*D+(C₂*E/Z^(M+1))*(1+Δ*r) :=
        add_le_add (mul_le_mul hb₁' (hDb r hr w hw) (abs_nonneg _) (by positivity))
          (mul_le_mul hb₂' (norm_velocity hV) (norm_nonneg _) (by positivity))
      _ ≤ (C₁*E/Z^M)*D+(2*C₂)*E/Z^M := add_le_add le_rfl hpowers
      _ = (C₁*D+2*C₂)*E/Z^M := by ring
      _ ≤ _ := by
        change _≤(C₀+C₁*D+2*C₂)*E/Z^M
        gcongr
        linarith only [hC₀]

end DirichletWeylBound.AdmissibleShortSinhShellPhysical
