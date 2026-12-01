module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellDensityMass

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellDensitySupport
open AdmissibleShortSinhShellGaussian AdmissibleShortSinhShellIdentity
open AdmissibleShortSinhShellSupport GaussianTransverseChart AdmissibleShortSinhTransverseRetained

/-- The actual Gaussian shell retains its original stationary theta factor. -/
lemma packet_zero_of_theta {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u W : ℝ){r w : ℝ}(hr : 0<r)(hw : 1/2≤w)(a : Fin 3→ℝ)
    (hθ : StationaryFrequencyCutoff.theta (AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w))=0) :
    packet χ j l m σ s T Δ b Y₁ Y₂ u (point r w a W)=0 := by
  have hz (v : TriplePhaseGeometry.Vector) : amplitude χ j l m s T Δ b Y₁ Y₂ (point r w a W,v)=0 := by
    unfold amplitude AdmissibleShortSinhShellPacket.packetJet
    rw [coordinates_point]
    unfold AdmissibleShortIndependentPacket.packetJet
    have hm : AdmissibleShortIndependentGeometry.multiplier (SinhShellGeometry.geometry ((r,w),((a,v),W)))=0 := by
      unfold AdmissibleShortIndependentGeometry.multiplier
      have he : (AdmissibleShortIndependentGeometry.movingConfig (SinhShellGeometry.geometry ((r,w),((a,v),W)))).1=
          AdmissibleShortSinhResidualPhase.moving (fun i=>r*a i) (r*w) :=
        SinhShellGeometry.moving_eq hr.ne' hw
      rw [he,hθ,Complex.ofReal_zero,zero_mul,zero_mul]
    rw [hm,zero_mul]
  simp only [packet,TriplePhaseParameterJets.family,hz,mul_zero,integral_zero]

/-- Nonzero original retained shell forces the true current stationary parameters into their fixed box. -/
lemma retained_zero_of_parameters {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u R : ℝ){r : ℝ}(hr : 0<r)(hr1 : r≤1/2)
    (a : Fin 3→ℝ)(z : ProductMellin.Space 4)(ha : scaled a z∉parameterBox)(w : ℝ) :
    retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 := by
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · have hθ : StationaryFrequencyCutoff.theta
        (AdmissibleShortSinhResidualPhase.moving (fun i=>r*scaled a z i) (r*w))=0 := by
      by_contra hn
      exact ha (theta_support hr hr1 hw (scaled a z) hn)
    rw [retained,AdmissibleShortSinhTransverseJets.physical_eq,
      packet_zero_of_theta χ j l m σ s T Δ b Y₁ Y₂ _ _ hr hw.1 (scaled a z) hθ,mul_zero]
  · by_contra hn
    exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2

lemma parameters_closed (a : Fin 3→ℝ) : IsClosed {z : ProductMellin.Space 4 | scaled a z∈parameterBox} := by
  apply compact_parameterBox.isClosed.preimage
  apply continuous_pi
  intro i
  exact continuous_const.mul (Real.continuous_exp.comp (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) i.castSucc).neg)

/-- Genuine density jets vanish off the original theta support; no parameter-box assumption is needed there. -/
lemma jet_zero_of_parameters {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u R y : ℝ){r : ℝ}(hr : 0<r)(hr1 : r≤1/2)
    (a : Fin 3→ℝ)(z : ProductMellin.Space 4)(ha : scaled a z∉parameterBox) :
    iteratedFDeriv ℝ J (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z=0 := by
  have hs : Function.support (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a)⊆
      {z : ProductMellin.Space 4 | scaled a z∈parameterBox} := by
    intro z hz
    by_contra hn
    apply hz
    simp only [SinhShellTransverseDensity.density,
      retained_zero_of_parameters χ j l m σ s T Δ b Y₁ Y₂ u R hr hr1 a z hn,mul_zero,integral_zero]
  by_contra hn
  exact ha (closure_minimal hs (parameters_closed a) (support_iteratedFDeriv_subset J hn))

/-- The literal moving original nearzero cutoff excludes Hscale<=R/2. -/
lemma retained_zero_of_height {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r : ℝ){R : ℝ}(hR : 0<R)(a : Fin 3→ℝ)
    (z : ProductMellin.Space 4)(hH : Real.exp (u+z 3)≤R/2)(w : ℝ) :
    retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 := by
  by_cases hw : w∈Icc (1/2:ℝ) 2
  · have harg : |w/(R/Real.exp (u+z 3))|≤1 := by
      have hw0 : 0≤w := by linarith only [hw.1]
      rw [abs_of_nonneg (div_nonneg hw0 (div_nonneg hR.le (Real.exp_pos _).le))]
      apply (div_le_one (div_pos hR (Real.exp_pos _))).mpr
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      nlinarith only [hH,hw.2,Real.exp_pos (u+z 3)]
    rw [retained,SinhShellTransverseCutoff.original u hR]
    simp only [SinhShellCutoff.cutoff,ShortSmallCutoff.one harg,sub_self,mul_zero,zero_mul]
  · by_contra hn
    exact hw (AdmissibleShortSinhTransverseRetained.support χ j l m σ s T Δ b Y₁ Y₂ u r R a (subset_closure hn)).2

/-- True density jets vanish outside the closed original Hscale support. -/
lemma jet_zero_of_height {q : ℕ}(χ : DirichletCharacter ℂ q)(J j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r y : ℝ){R : ℝ}(hR : 0<R)(a : Fin 3→ℝ)
    (z : ProductMellin.Space 4)(hH : Real.exp (u+z 3)<R/2) :
    iteratedFDeriv ℝ J (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z=0 := by
  have hc : IsClosed {z : ProductMellin.Space 4 | R/2≤Real.exp (u+z 3)} :=
    isClosed_le continuous_const (Real.continuous_exp.comp (continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 4=>ℝ) 3)))
  have hs : Function.support (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a)⊆
      {z : ProductMellin.Space 4 | R/2≤Real.exp (u+z 3)} := by
    intro z hz
    by_contra hn
    apply hz
    simp only [SinhShellTransverseDensity.density,
      retained_zero_of_height χ j l m σ s T Δ b Y₁ Y₂ u r hR a z (le_of_not_ge hn),mul_zero,integral_zero]
  by_contra hn
  exact hH.not_ge (closure_minimal hs hc (support_iteratedFDeriv_subset J hn))

/-- Actual theta and original nearzero support discharge the local height and stationary-box
hypotheses in the genuine spectral mass bound, globally in the transverse H coordinates. -/
theorem exists_global_mass (M J j l m : ℕ) : ∃C : ℝ,0<C ∧
    ∀{q : ℕ}(χ : DirichletCharacter ℂ q)(σ s T Δ b Y₁ Y₂ u r R : ℝ)
      (a : Fin 3→ℝ)(z : ProductMellin.Space 4),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 0<r → r≤1/2 → 4≤R → 1≤T*r →
      Integrable (fun y : ℝ=>iteratedFDeriv ℝ J
        (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z) ∧
      (∫y : ℝ,‖iteratedFDeriv ℝ J
        (SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a) z‖)≤
        C*(Real.exp (u+z 3)/2)^(-3/2:ℝ)/(1+Δ*r/2)^M*Real.sqrt (T*r) := by
  obtain ⟨C,hC,hb⟩ := SinhShellDensityMass.exists_bound M J j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt hr hr1 hR hTr
  by_cases ha : scaled a z∈parameterBox
  · by_cases hH : R/2≤Real.exp (u+z 3)
    · exact hb χ σ s T Δ b Y₁ Y₂ u r R a z hσ hs hΔ hDT hbt (by linarith only [hR,hH]) hr hr1 ha hTr
    · have he (y : ℝ) := jet_zero_of_height χ J j l m σ s T Δ b Y₁ Y₂ u r y
        (by linarith only [hR] : 0<R) a z (lt_of_not_ge hH)
      simp_rw [he,norm_zero,integral_zero]
      exact ⟨integrable_zero _ _ _,by positivity⟩
  · have he (y : ℝ) := jet_zero_of_parameters χ J j l m σ s T Δ b Y₁ Y₂ u R y hr hr1 a z ha
    simp_rw [he,norm_zero,integral_zero]
    exact ⟨integrable_zero _ _ _,by positivity⟩

end DirichletWeylBound.SinhShellDensitySupport
