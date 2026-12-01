module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrimeHeckeAction
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrimeHeckeSection
open MeasureTheory PrimeHeckeRepresentatives PrimeHeckeCovariance PrimeHeckeAction
open CompactQuotientL2 CuspidalZeroMode HyperbolicQuotient
variable (p : ℕ) [Fact p.Prime] {q : ℕ}

lemma apply_add (χ : DirichletCharacter ℂ q) (F G : UpperHalfPlane → ℂ) :
    PrimeHeckeAction.apply p χ (F+G)=PrimeHeckeAction.apply p χ F+PrimeHeckeAction.apply p χ G := by
  funext z
  simp [PrimeHeckeAction.apply,PrimeHeckeAction.sum,mul_add,Finset.sum_add_distrib]

lemma apply_smul (χ : DirichletCharacter ℂ q) (c : ℂ) (F : UpperHalfPlane → ℂ) :
    PrimeHeckeAction.apply p χ (c • F)=c • PrimeHeckeAction.apply p χ F := by
  funext z
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm (weight p χ _) c]
  rw [← Finset.mul_sum]
  ring

/-- Rational branch actions preserve hyperbolic null sets, so the finite sum respects global AE equality. -/
lemma apply_ae_congr (χ : DirichletCharacter ℂ q) {F G : UpperHalfPlane → ℂ}
    (h : F =ᵐ[volume] G) : PrimeHeckeAction.apply p χ F =ᵐ[volume] PrimeHeckeAction.apply p χ G := by
  have hi (i : Index p) : (fun z : UpperHalfPlane => F (real p i • z)) =ᵐ[volume]
      (fun z => G (real p i • z)) :=
    (measurePreserving_smul (real p i) volume).quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Filter.eventually_all.mpr hi] with z hz
  simp only [PrimeHeckeAction.apply,PrimeHeckeAction.sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => congrArg (weight p χ i * ·) (hz i))

/-- The literal Hecke transform of the original canonical representative. -/
def transformed (χ : DirichletCharacter ℂ q) (F : DomainL2 q) : UpperHalfPlane → ℂ :=
  PrimeHeckeAction.apply p χ (representative χ F)

lemma measurable_transformed (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    Measurable (transformed p χ F) := measurable_apply p χ (measurable_representative χ F)

lemma transformed_automorphic (hpq : p.Coprime q) (χ : DirichletCharacter ℂ q)
    (F : DomainL2 q) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    transformed p χ F (g • z)=EffectiveNebentypus.character χ g*transformed p χ F z := by
  apply EffectiveNebentypus.automorphic χ (fun a w => ?_) g z
  apply apply_automorphic p hpq χ
  intro a w
  simpa only [gamma0Projection_smul,EffectiveNebentypus.character_projection] using!
    representative_automorphic χ F (gamma0Projection q a) w

lemma transformed_add (χ : DirichletCharacter ℂ q) (F G : DomainL2 q) :
    transformed p χ (F+G) =ᵐ[volume] transformed p χ F+transformed p χ G := by
  exact (apply_ae_congr p χ (representative_add χ F G)).trans
    (Filter.EventuallyEq.of_eq (apply_add p χ _ _))

lemma transformed_smul (χ : DirichletCharacter ℂ q) (c : ℂ) (F : DomainL2 q) :
    transformed p χ (c • F) =ᵐ[volume] c • transformed p χ F := by
  exact (apply_ae_congr p χ (representative_smul χ c F)).trans
    (Filter.EventuallyEq.of_eq (apply_smul p χ c _))

end DirichletWeylBound.PrimeHeckeSection
