module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GaussianTransverseIndependentChart
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortFullJointJets
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortTransverseJointJets

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set
open scoped ContDiff
namespace DirichletWeylBound.AdmissibleShortGlobalTransverseJets
open AdmissibleShortTransverseGeometry GaussianTransverseChart
open AdmissibleShortFullLogGaussianParameters GaussianTransverseIndependentChart

/-- Literal physical Gaussian compactification in the actual normalized logarithmic coordinates. -/
lemma body_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (j l m : ℕ)
    (σ s T Δ b u r₁ r₂ v : ℝ) (a : Fin 3 → ℝ) (z : Space) :
    AdmissibleShortTransverseJointJets.body χ j l m σ s T Δ b u r₁ r₂ a (z,v)=
    AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b
      (chart (u+Real.log (Real.cosh v)) (Δ*v) r₁ r₂ (AdmissibleShortResidualPhase.moving a v) z).1
      (chart (u+Real.log (Real.cosh v)) (Δ*v) r₁ r₂ (AdmissibleShortResidualPhase.moving a v) z).2 := by
  have hstationary : AdmissibleShortFullLogGaussianPhysical.stationary (coordinates u r₁ r₂ a (z,v))=scaled a z := by
    ext i
    fin_cases i <;> rfl
  unfold AdmissibleShortTransverseJointJets.body AdmissibleShortFullLogGaussianPhysical.physical
    AdmissibleShortFullLogGaussianPhysical.path
  rw [hstationary]
  change AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b
    (u+z 3+Real.log (Real.cosh v)) (parameters v (scaled a z) (Δ*v) r₁ r₂)=_
  rw [AdmissibleShortGlobalCompactification.packet_eq]
  congr 1
  · dsimp [chart];ring
  · apply congrArg (fun a => parameters 0 a (Δ*v) r₁ r₂)
    funext i
    simp [scaled,AdmissibleShortResidualPhase.moving]
    ring

/-- Genuine transverse jets of the independent Gaussian chart retain arbitrary w-decay. -/
theorem exists_independent_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),∀σ s T Δ b u w r₁ r₂ : ℝ,
    ∀a : Fin 3 → ℝ,σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space,
    0≤u+z 3 → scaled a z∈A →
    ‖iteratedFDeriv ℝ N (fun y => AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b
      (chart u w r₁ r₂ a y).1 (chart u w r₁ r₂ a y).2) z‖≤
      C*(Real.exp (u+z 3))^(-3/2:ℝ)/(1+|w|)^M := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortFullJointJets.exists_bound 0 0 hA M N j l m
  obtain ⟨D,hD,hd⟩ := GaussianTransverseIndependentChart.exists_bound hA N
  refine ⟨(N.factorial:ℝ)*C*D^N,by positivity,?_⟩
  intro q χ σ s T Δ b u w r₁ r₂ a hσ hs hΔ hDT hbt z hu ha
  have hf := AdmissibleShortFullLogGaussianBound.contDiff_packet χ j l m σ hs hΔ
    (by nlinarith : Δ≤T) hbt.le
  have hout (k : ℕ) (hk : k≤N) :
      ‖iteratedFDeriv ℝ k (fun x : Target => AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b x.1 x.2)
        (chart u w r₁ r₂ a z)‖≤C*(Real.exp (u+z 3))^(-3/2:ℝ)/(1+|w|)^M := by
    have hh := hb χ σ s T Δ b 0 w r₁ r₂ (scaled a z) hσ hs hΔ hDT hbt (by simp) ha
      (Real.exp (u+z 3)) (Real.one_le_exp_iff.mpr hu) k hk
    simpa only [Real.log_exp,chart] using hh
  have hh := norm_iteratedFDeriv_comp_le hf (contDiff_chart u w r₁ r₂ a)
    (by simp : (N:ℕ∞ω)≤∞) z hout (fun k hk hkN => hd k hk hkN u w r₁ r₂ a z ha)
  exact hh.trans_eq (by ring)

/-- All actual logarithmic transverse jets are globally controlled for every physical v.
This follows from exact compactification and keeps w=Delta*v; no global v-jet premise is used. -/
theorem exists_bound {A : Set (Fin 3 → ℝ)} (hA : IsCompact A) (M N j l m : ℕ) :
    ∃C : ℝ,0<C ∧ ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),∀σ s T Δ b u r₁ r₂ : ℝ,
    ∀a : Fin 3 → ℝ,σ^2=1 → s^2=1 → 1≤Δ → Δ^2≤T → |b|=T → ∀z : Space,∀v : ℝ,
    0≤u+z 3 → scaled a z∈A →
    ‖iteratedFDeriv ℝ N (fun y => AdmissibleShortTransverseJointJets.body χ j l m σ s T Δ b u r₁ r₂ a (y,v)) z‖≤
      C*(Real.exp (u+z 3))^(-3/2:ℝ)/(1+Δ*|v|)^M := by
  obtain ⟨C,hC,hb⟩ := exists_independent_bound (AdmissibleShortGlobalCompactification.compact_contracted hA) M N j l m
  refine ⟨C,hC,?_⟩
  intro q χ σ s T Δ b u r₁ r₂ a hσ hs hΔ hDT hbt z v hu ha
  have hl : 0≤Real.log (Real.cosh v) := Real.log_nonneg (Real.one_le_cosh v)
  have he : scaled (AdmissibleShortResidualPhase.moving a v) z=AdmissibleShortResidualPhase.moving (scaled a z) v := by
    funext i
    simp [scaled,AdmissibleShortResidualPhase.moving]
    ring
  have hh := hb χ σ s T Δ b (u+Real.log (Real.cosh v)) (Δ*v) r₁ r₂
    (AdmissibleShortResidualPhase.moving a v) hσ hs hΔ hDT hbt z (by linarith)
    (by rw [he];exact AdmissibleShortGlobalCompactification.moving_mem ha v)
  have hbody : (fun y => AdmissibleShortTransverseJointJets.body χ j l m σ s T Δ b u r₁ r₂ a (y,v))=
      (fun y => AdmissibleShortFullLogGaussianBound.packet χ j l m σ s T Δ b
        (chart (u+Real.log (Real.cosh v)) (Δ*v) r₁ r₂ (AdmissibleShortResidualPhase.moving a v) y).1
        (chart (u+Real.log (Real.cosh v)) (Δ*v) r₁ r₂ (AdmissibleShortResidualPhase.moving a v) y).2) :=
    funext (body_eq χ j l m σ s T Δ b u r₁ r₂ v a)
  rw [hbody]
  apply hh.trans
  rw [abs_mul,abs_of_pos (by linarith : 0<Δ)]
  have hp : (Real.exp (u+Real.log (Real.cosh v)+z 3))^(-3/2:ℝ)≤(Real.exp (u+z 3))^(-3/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC.le) (by positivity)

end DirichletWeylBound.AdmissibleShortGlobalTransverseJets
