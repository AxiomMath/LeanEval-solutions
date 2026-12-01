module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactOrbitMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import Mathlib.MeasureTheory.Function.L2Space

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CompactOrbitL2
open MeasureTheory CompactOrbitMass CuspidalZeroMode CompactQuotientL2 HyperbolicQuotient
open EffectiveNebentypus
open scoped ENNReal
variable {q : ℕ}

/-- The actual equivariant L² representative has uniformly bounded compact mass. -/
theorem local_mass_le (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (K : Set UpperHalfPlane) (hK : IsCompact K) :
    (∫⁻ z in K, ENNReal.ofReal (‖representative χ f z‖^2)) ≤
      (transporters (q := q) K hK).card * ∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖f z‖^2) := by
  have hm : Measurable (fun z => ENNReal.ofReal (‖representative χ f z‖^2)) :=
    ((measurable_representative χ f).norm.pow_const 2).ennreal_ofReal
  have hp := compact_lintegral_le K hK _ hm (fun g z => by
    rw [representative_automorphic,norm_mul,norm_character,one_mul])
  have he : (∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖representative χ f z‖^2)) =
      ∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖f z‖^2) := by
    apply lintegral_congr_ae
    filter_upwards [representative_ae_domain χ f] with z hz
    rw [hz]
  rwa [he] at hp

/-- Genuine local L² membership follows from quotient L² and proved finite orbit multiplicity. -/
theorem memLp_compact (χ : DirichletCharacter ℂ q) (f : DomainL2 q)
    (K : Set UpperHalfPlane) (hK : IsCompact K) :
    MemLp (representative χ f) 2 (volume.restrict K) := by
  have hf : Integrable (fun z => ‖f z‖^2) (volume.restrict (gamma0Domain q)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hfin : (∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖f z‖^2)) ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hf.1
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mpr hf
  have hm := (measurable_representative χ f).aestronglyMeasurable (μ := volume.restrict K)
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (lintegral_ofReal_ne_top_iff_integrable (hm.norm.pow 2)
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).mp
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hfin) (local_mass_le χ f K hK)

end DirichletWeylBound.CompactOrbitL2
