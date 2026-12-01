module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianPhysicalCompact

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortFullPhysicalJets
open AdmissibleShortFullLogGaussianPhysical AdmissibleShortFullLogGaussianParameters

/-- Every genuine physical joint derivative retains the sharp Gaussian spatial saving,
with exactly one Delta per derivative and arbitrary decay in Delta*v. All logarithmic
AFE scales remain free, and the constant precedes every character and physical scale. -/
theorem exists_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b : ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀x : Space,
      0≤x 0 → x 1 ∈ Icc v₀ v₁ → stationary x∈A →
      ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b) x‖ ≤
        C*Δ^N*(Real.exp (x 0))^(-3/2 : ℝ)/(1+Δ*|x 1|)^M := by
  obtain ⟨C,hC,hF⟩ := AdmissibleShortFullJointJets.exists_bound v₀ v₁ hA M N j l m
  obtain ⟨D,hD,hg⟩ := GaussianPhysicalCompact.exists_bound v₀ v₁ hA N
  refine ⟨(N.factorial:ℝ)*C*D^N,by positivity,?_⟩
  intro q χ σ s T Δ b hσ hs hΔ hDT hbt x hx hv ha
  have hΔ0 : 0<Δ := by linarith
  have hX0 : 0<Real.exp (x 0) := Real.exp_pos _
  have hX : 1≤Real.exp (x 0) := Real.one_le_exp_iff.mpr hx
  have hXc : 1≤Real.exp (x 0)*Real.cosh (x 1) :=
    hX.trans (AdmissibleShortGaussianPath.cosh_scale_ge hX0.le (x 1))
  have hp : path Δ x=(Real.log (Real.exp (x 0)*Real.cosh (x 1)),
      parameters (x 1) (stationary x) (Δ*x 1) (x 5) (x 6)) := by
    rw [path,Real.log_mul hX0.ne' (Real.cosh_pos (x 1)).ne',Real.log_exp]
  have hf := AdmissibleShortFullLogGaussianBound.contDiff_packet χ j l m σ hs hΔ
    (by nlinarith : Δ≤T) hbt.le
  have hb (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun p : ℝ × AdmissibleShortFullLogGaussianAmplitude.Param =>
        AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b p.1 p.2) (path Δ x)‖ ≤
        C*(Real.exp (x 0)*Real.cosh (x 1))^(-3/2 : ℝ)/(1+Δ*|x 1|)^M := by
    rw [hp]
    simpa only [abs_mul,abs_of_pos hΔ0] using
      hF χ σ s T Δ b (x 1) (Δ*x 1) (x 5) (x 6) (stationary x)
        hσ hs hΔ hDT hbt hv ha (Real.exp (x 0)*Real.cosh (x 1)) hXc k hk
  have hcomp := norm_iteratedFDeriv_comp_le hf (contDiff_path Δ)
    (by simp : (N:ℕ∞ω)≤∞) x hb (fun k hk hkN => hg Δ hΔ k hk hkN x hv ha)
  change ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b) x‖ ≤ _ at hcomp
  have hpw : (Real.exp (x 0)*Real.cosh (x 1))^(-3/2 : ℝ) ≤ (Real.exp (x 0))^(-3/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hX0 (AdmissibleShortGaussianPath.cosh_scale_ge hX0.le _) (by norm_num)
  apply hcomp.trans
  calc
    _ = ((N.factorial:ℝ)*C*D^N)*Δ^N*(Real.exp (x 0)*Real.cosh (x 1))^(-3/2 : ℝ)/(1+Δ*|x 1|)^M := by
      rw [mul_pow]
      ring
    _ ≤ _ := by gcongr

/-- Exact specialization to the original physical scales; no logY bounds are introduced. -/
theorem exists_point_bound (v₀ v₁ : ℝ) {A : Set (Fin 3 → ℝ)} (hA : IsCompact A)
    (M N j l m : ℕ) : ∃ C : ℝ, 0<C ∧
    ∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (σ s T Δ b X Y₁ Y₂ v : ℝ) (a : Fin 3 → ℝ),
      σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → 1≤X → v∈Icc v₀ v₁ → a∈A →
      ‖iteratedFDeriv ℝ N (physical χ j l m σ s T Δ b) (point X v a Y₁ Y₂)‖ ≤
        C*Δ^N*X^(-3/2 : ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_bound v₀ v₁ hA M N j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b X Y₁ Y₂ v a hσ hs hΔ hDT hbt hX hv ha
  have he : stationary (point X v a Y₁ Y₂)=a := by
    ext i
    fin_cases i <;> rfl
  have hh := hb χ σ s T Δ b hσ hs hΔ hDT hbt (point X v a Y₁ Y₂)
    (Real.log_nonneg hX) hv (by simpa only [he] using ha)
  simpa only [point,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
    Real.exp_log (by linarith : 0<X)] using hh

end DirichletWeylBound.AdmissibleShortFullPhysicalJets
