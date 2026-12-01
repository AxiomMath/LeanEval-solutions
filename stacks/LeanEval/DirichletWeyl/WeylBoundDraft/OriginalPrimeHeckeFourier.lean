module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHecke
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalInfinityZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.AffinePeriodicZeroMean

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalPrimeHeckeFourier
open MeasureTheory CompactQuotientL2 CuspidalZeroMode KloostermanCosets
open PrimeHeckeFourierPoints EffectiveNebentypus HyperbolicQuotient
variable {q : ℕ} [NeZero q]

lemma slice_one (F : UpperHalfPlane → ℂ) (y : ℝ) :
    CuspTailEnergy.slice (q := q) F 1 y=line F y := by
  funext x
  simp only [CuspTailEnergy.slice,line,OriginalInfinityZeroMode.scaling_one,one_smul]

lemma mode_eq (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (n : ℤ) (y : ℝ) :
    CuspFourierMode.mode χ f 1 n y=PrimeHeckeFourier.mode (representative χ f) n y := by
  simp only [CuspFourierMode.mode,CuspFourierMode.weightedPull,CuspBandRestriction.pull,
    OriginalInfinityZeroMode.scaling_one,one_smul,PrimeHeckeFourier.mode,
    PeriodicFourierTransfer.coeff,line]

omit [NeZero q] in
lemma representative_translation (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (n : ℤ)
    (z : UpperHalfPlane) : representative χ f (translation n • z)=representative χ f z := by
  have hh : ∀ g : CongruenceSubgroup.Gamma0 q, ∀ z, representative χ f (g.val • z)=
      nebentypus χ g*representative χ f z := by
    intro g z
    simpa only [gamma0Projection_smul,character_projection] using!
      representative_automorphic χ f (gamma0Projection q g) z
  simpa only [nebentypus_translation,one_mul] using! hh (translationGamma0 q n) z

/-- Globally equal genuine representatives have equal literal modes at almost every height. -/
lemma mode_ae {F G : UpperHalfPlane → ℂ} (hF : Measurable F) (hG : Measurable G)
    (he : F =ᵐ[volume] G) (n : ℤ) :
    PrimeHeckeFourier.mode F n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))] PrimeHeckeFourier.mode G n := by
  filter_upwards [CuspSliceAE.slice_ae (q := 1) hF hG he 1] with y hy
  rw [slice_one,slice_one] at hy
  apply integral_congr_ae
  filter_upwards [hy] with x hx
  exact congrArg (fun z : ℂ => CuspFourierPhase.phase (-n) x*z) hx

lemma mode_const_mul (F : UpperHalfPlane → ℂ) (c : ℂ) (n : ℤ) (y : ℝ) :
    PrimeHeckeFourier.mode (fun z => c*F z) n y=c*PrimeHeckeFourier.mode F n y :=
  PeriodicFourierTransfer.coeff_const_mul (line F y) c n

/-- Complex scalar multiplication acts on the actual original mode with the same scalar. -/
lemma mode_smul (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (c : ℂ) (n : ℤ) :
    CuspFourierMode.mode χ (c • f) 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => c*CuspFourierMode.mode χ f 1 n y) := by
  have hh := mode_ae (measurable_representative χ (c • f))
    (measurable_const.mul (measurable_representative χ f)) (representative_smul χ c f) n
  filter_upwards [hh] with y hy
  change PrimeHeckeFourier.mode (representative χ (c • f)) n y =
    PrimeHeckeFourier.mode (fun z => c*representative χ f z) n y at hy
  rw [mode_const_mul] at hy
  simpa only [mode_eq] using hy

lemma integrable_line_ae (χ : DirichletCharacter ℂ q) (f : DomainL2 q) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0:ℝ)), IntegrableOn (line (representative χ f) y) (Set.Ico (0:ℝ) 1) := by
  simpa only [slice_one] using CuspidalZeroModeClosed.slices_integrable_all χ f 1

/-- Exact prime Fourier recurrence for every ORIGINAL L² vector, at almost every positive height. -/
theorem operator_mode (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q)
    (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (n : ℤ) :
    CuspFourierMode.mode χ (PrimeHeckeL2.operator p hpq χ f) 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => (Real.sqrt p:ℂ)*CuspFourierMode.mode χ f 1 ((p:ℤ)*n) (y/p)+
        (Real.sqrt p:ℂ)⁻¹*(χ⁻¹ (p:ZMod q))^2*
          (if (p:ℤ) ∣ n then CuspFourierMode.mode χ f 1 (n/(p:ℤ)) ((p:ℝ)*y) else 0)) := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have he := mode_ae (measurable_representative χ _)
    (PrimeHeckeAction.measurable_apply p χ (measurable_representative χ f))
    (OriginalPrimeHecke.representative_operator p hpq χ f) n
  have h₁ := AffinePeriodicZeroMean.ae_mul (inv_pos.mpr hp) (integrable_line_ae χ f)
  have h₂ := AffinePeriodicZeroMean.ae_mul hp (integrable_line_ae χ f)
  filter_upwards [he,h₁,h₂,ae_restrict_mem measurableSet_Ioi] with y hy h₁ h₂ hyp
  simp only [mode_eq]
  rw [hy]
  apply PrimeHeckeFourier.apply_mode p χ (representative_translation χ f) n hyp
  · simpa only [div_eq_mul_inv,mul_comm y] using h₁
  · exact h₂

/-- A genuine original Hecke eigenvector satisfies the actual mode recurrence, without an eigenbasis premise. -/
theorem eigenvector_mode (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q)
    (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (a : ℂ)
    (he : PrimeHeckeL2.operator p hpq χ f=a • f) (n : ℤ) :
    (fun y => a*CuspFourierMode.mode χ f 1 n y) =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => (Real.sqrt p:ℂ)*CuspFourierMode.mode χ f 1 ((p:ℤ)*n) (y/p)+
        (Real.sqrt p:ℂ)⁻¹*(χ⁻¹ (p:ZMod q))^2*
          (if (p:ℤ) ∣ n then CuspFourierMode.mode χ f 1 (n/(p:ℤ)) ((p:ℝ)*y) else 0)) := by
  have hh := operator_mode p hpq χ f n
  rw [he] at hh
  exact (mode_smul χ f a n).symm.trans hh

end DirichletWeylBound.OriginalPrimeHeckeFourier
