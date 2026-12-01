module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeGamma0
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FrickeDomainMass
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus FrickeMatrix FrickeGamma0
open MeasureTheory CompactQuotientL2 CuspidalZeroMode
open scoped Pointwise ENNReal

/-- Fricke sends the true original domain to another fundamental domain of the same group. -/
lemma fundamental (q : ℕ) [NeZero q] :
    IsFundamentalDomain (effectiveGamma0 q) (W q • gamma0Domain q) volume := by
  apply (gamma0Domain_fundamental q).image_of_equiv (MulAction.toPerm (W q))
    (measurePreserving_smul (W q)⁻¹ volume).quasiMeasurePreserving (FrickeGamma0.equiv (q := q))
  intro g z
  change (W q) • (effective g • z)=g • (W q • z)
  rw [effective_smul,effective_involutive]

/-- Exact mass preservation on the full original domain for actual invariant nonnegative functions. -/
lemma lintegral (q : ℕ) [NeZero q] (f : UpperHalfPlane → ℝ≥0∞)
    (hf : ∀ g : effectiveGamma0 q, ∀ z, f (g • z)=f z) :
    (∫⁻ z in gamma0Domain q, f (W q • z))=∫⁻ z in gamma0Domain q, f z := by
  calc
    _ = ∫⁻ z in (W q) • gamma0Domain q, f z :=
      (measurePreserving_smul (W q) volume).setLIntegral_comp_emb (measurableEmbedding_const_smul (W q)) f _
    _ = _ := (fundamental q).setLIntegral_eq (gamma0Domain_fundamental q) f hf

/-- The literal Fricke-transformed canonical representative. -/
def transformed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q) (z : UpperHalfPlane) : ℂ :=
  representative χ F (W q • z)

lemma measurable_transformed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    Measurable (transformed χ F) :=
  (measurable_representative χ F).comp (measurable_const_smul (W q))

lemma transformed_automorphic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    transformed χ F (g • z)=character (χ⁻¹) g*transformed χ F z :=
  FrickeGamma0.automorphic χ (representative_automorphic χ F) g z

/-- The actual quotient squared norm is unchanged, with no norm or integrability premise. -/
lemma mass {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    (∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖transformed χ F z‖^2))=ENNReal.ofReal (‖F‖^2) := by
  unfold transformed
  rw [lintegral q (fun z => ENNReal.ofReal (‖representative χ F z‖^2)) (fun g z => by
    rw [representative_automorphic,norm_mul,norm_character,one_mul])]
  rw [← L2MassControl.lintegral_sq_norm F]
  exact lintegral_congr_ae ((representative_ae_domain χ F).fun_comp
    (fun w : ℂ => ENNReal.ofReal (‖w‖^2)))

lemma memLp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    MemLp (transformed χ F) 2 (volume.restrict (gamma0Domain q)) :=
  L2MassControl.memLp_of_mass_le (measurable_transformed χ F).aestronglyMeasurable (mass χ F).le

lemma norm_toLp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (F : DomainL2 q) :
    ‖(memLp χ F).toLp (transformed χ F)‖=‖F‖ := by
  have he := lintegral_congr_ae ((memLp χ F).coeFn_toLp.fun_comp
    (fun w : ℂ => ENNReal.ofReal (‖w‖^2)))
  have hn : ‖(memLp χ F).toLp (transformed χ F)‖^2=‖F‖^2 := by
    apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
    rw [← L2MassControl.lintegral_sq_norm]
    exact he.trans (mass χ F)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

end DirichletWeylBound.FrickeDomainMass
