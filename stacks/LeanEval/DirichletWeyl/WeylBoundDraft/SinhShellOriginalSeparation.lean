module

public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellResidualSeparation
public import LeanEval.DirichletWeyl.WeylBoundDraft.SinhShellScalarCutoff
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
open scoped ContDiff
namespace DirichletWeylBound.SinhShellOriginalSeparation
open ProductMellin CubicPhaseMellin ShortMellinSeparation

/-- The literal original residual integral, with no scalar Mellin cutoff inserted. -/
def original {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u r R x : ℝ)(a : Fin 3→ℝ)(z : Space 4) : ℂ :=
  (r:ℂ)*(F.value p z*(Real.exp (2*z 3):ℂ))*∫w : ℝ,
    SinhResidualPhase.factor (σ*x*ratio (expPoint z)) (r*w)*
      (ShortPacketIdentity.centerPhase (-1) b (r*w)*
        AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w))

/-- Exact change of variables back to the physical v-integral; the shell factor r is its
Lebesgue Jacobian, with no integrability assumption or suppressed normalization. -/
lemma physical_rescaling {P : Type*}(F : UniformLogProfileFamily P)(p : P)
    {q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)
    (σ s T Δ b Y₁ Y₂ u R x : ℝ){r : ℝ}(hr : 0<r)(a : Fin 3→ℝ)(z : Space 4) :
    original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a z=
      (F.value p z*(Real.exp (2*z 3):ℂ))*∫v : ℝ,
        SinhResidualPhase.factor (σ*x*ratio (expPoint z)) v*
          (ShortPacketIdentity.centerPhase (-1) b v*
            AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,v/r)) := by
  let g : ℝ→ℂ := fun v=>SinhResidualPhase.factor (σ*x*ratio (expPoint z)) v*
    (ShortPacketIdentity.centerPhase (-1) b v*
      AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,v/r))
  have he : (fun w=>g (r*w))=fun w=>SinhResidualPhase.factor (σ*x*ratio (expPoint z)) (r*w)*
      (ShortPacketIdentity.centerPhase (-1) b (r*w)*
        AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)) := by
    funext w
    simp [g,hr.ne']
  have h := Measure.integral_comp_mul_left g r
  rw [abs_of_pos (inv_pos.mpr hr),Complex.real_smul,Complex.ofReal_inv] at h
  unfold original
  rw [←he,h]
  change (r:ℂ)*(F.value p z*(Real.exp (2*z 3):ℂ))*((r:ℂ)⁻¹*(∫v : ℝ,g v))=
    (F.value p z*(Real.exp (2*z 3):ℂ))*(∫v : ℝ,g v)
  field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

/-- A fixed genuine scalar cutoff is inserted by equality on the actual broad H/shell support.
The exact normalization x=U*r² is retained as an explicit algebraic relation. -/
theorem exists_original_eq {P : Type*}(F : UniformLogProfileFamily P) : ∃C : ℝ,1≤C ∧
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ s T Δ b Y₁ Y₂ u r R x U : ℝ)
      (a : Fin 3→ℝ),0<r → r≤1/2 → U≠0 → x=U*r^2 → ∀z : Space 4,
      original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a z=
        SinhShellResidualSeparation.raw F p (PositiveIntervalCutoff.cutoff (1/C) C)
          χ j l m σ s T Δ b Y₁ Y₂ u r R x U a z := by
  obtain ⟨C,hC,hb⟩ := SinhShellScalarCutoff.exists_cutoff F.compact
  refine ⟨C,hC,?_⟩
  intro p q χ j l m σ s T Δ b Y₁ Y₂ u r R x U a hr hr1 hU hscale z
  by_cases hz : F.value p z=0
  · simp only [original,SinhShellResidualSeparation.raw,hz,zero_mul,mul_zero]
  · have hzK : z∈F.supportSet := F.support p (subset_closure hz)
    unfold original SinhShellResidualSeparation.raw
    congr 1
    apply integral_congr_ae
    filter_upwards [] with w
    rw [SinhShellResidualSeparation.cutoff_phase _ σ x r w hU z]
    by_cases hw : w∈Icc (1/2:ℝ) 2
    · have he : x/U=r^2 := by rw [hscale];field_simp
      rw [he,hb z hzK r hr hr1 w hw,one_mul]
    · have he : AdmissibleShortSinhTransverseRetained.retained χ j l m σ s T Δ b Y₁ Y₂ u r R a (z,w)=0 :=
        image_eq_zero_of_notMem_tsupport (fun hm=>hw (AdmissibleShortSinhTransverseRetained.support
          χ j l m σ s T Δ b Y₁ Y₂ u r R a hm).2)
      simp only [he,mul_zero]

/-- Exact reconstruction of the uncut original broad MINUS shell from its actual normalized
scalar Mellin kernel. The true coth² phase and both original signs remain. -/
theorem exists_synthesis {P : Type*}(F : UniformLogProfileFamily P) : ∃C : ℝ,1≤C ∧
    ∀p : P,∀{q : ℕ}(χ : DirichletCharacter ℂ q)(j l m : ℕ)(σ : ℝ){s T Δ b : ℝ},
      s^2=1 → 1≤Δ → Δ≤T → |b|≤T → ∀Y₁ Y₂ u r R x U : ℝ,∀a : Fin 3→ℝ,
      0<r → r≤1/2 → 0<x → 0<U → x=U*r^2 → ∀z : Space 4,
      original F p χ j l m σ s T Δ b Y₁ Y₂ u r R x a z=
        ∫y : ℝ,character ((x/U)*ratio (expPoint z)) y*
          ((r:ℂ)*ShortExponentialMultiplier.kernel (PositiveIntervalCutoff.cutoff (1/C) C) (-2*Real.pi*σ*U) y*
            (F.value p z*(Real.exp (2*z 3):ℂ)*
              SinhShellTransverseDensity.density χ j l m σ s T Δ b Y₁ Y₂ u r R y a z)) := by
  obtain ⟨C,hC,hb⟩ := exists_original_eq F
  refine ⟨C,hC,?_⟩
  intro p q χ j l m σ s T Δ b hs hΔ hDT hb' Y₁ Y₂ u r R x U a hr hr1 hx hU hscale z
  rw [hb p χ j l m σ s T Δ b Y₁ Y₂ u r R x U a hr hr1 hU.ne' hscale z]
  exact SinhShellResidualSeparation.raw_eq F p (PositiveIntervalCutoff.contDiff _ _)
    (by positivity : 0<(1/C)/2)
    (PositiveIntervalCutoff.support (by positivity) (by linarith only [hC]))
    χ j l m σ hs hΔ hDT hb' Y₁ Y₂ u r R hx hU a z

end DirichletWeylBound.SinhShellOriginalSeparation
