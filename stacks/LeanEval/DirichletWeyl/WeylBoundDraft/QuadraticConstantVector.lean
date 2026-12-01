module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticConstantVector
open Complex MeasureTheory HyperbolicQuotient CompactQuotientL2
open CuspidalZeroMode EffectiveNebentypus
variable {q : ℕ} [NeZero q]

/-- The actual hyperbolic covolume of the chosen original fundamental domain. -/
def covolume (q : ℕ) : ℝ := (volume (gamma0Domain q)).toReal

lemma covolume_pos (q : ℕ) [NeZero q] : 0<covolume q :=
  ENNReal.toReal_pos (gamma0Domain_finite_positive_volume q).1.ne'
    (gamma0Domain_finite_positive_volume q).2.ne

lemma one_memLp (q : ℕ) [NeZero q] :
    MemLp (fun _ : UpperHalfPlane => (1:ℂ)) 2 (volume.restrict (gamma0Domain q)) := by
  let : IsFiniteMeasure (volume.restrict (gamma0Domain q)) :=
    ⟨by simpa using (gamma0Domain_finite_positive_volume q).2⟩
  exact memLp_const 1

/-- Literal constant one in the original quotient L2 space. -/
def oneVector (q : ℕ) [NeZero q] : DomainL2 q :=
  (one_memLp q).toLp (fun _ => (1:ℂ))

lemma oneVector_ae (q : ℕ) [NeZero q] :
    (oneVector q : UpperHalfPlane → ℂ)=ᵐ[volume.restrict (gamma0Domain q)] fun _ => 1 :=
  (one_memLp q).coeFn_toLp

lemma inner_self (q : ℕ) [NeZero q] : inner ℂ (oneVector q) (oneVector q)=(covolume q:ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ z in gamma0Domain q, (1:ℂ) := by
      apply integral_congr_ae
      filter_upwards [oneVector_ae q] with z hz
      simp [hz]
    _ = _ := by simp [covolume,Measure.real]

lemma norm_sq (q : ℕ) [NeZero q] : ‖oneVector q‖^2=covolume q := by
  rw [←inner_self_eq_norm_sq (𝕜:=ℂ),inner_self]
  rfl

lemma nebentypus_one (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (g : CongruenceSubgroup.Gamma0 q) :
    KloostermanCosets.nebentypus χ g=1 := by
  change ((χ⁻¹)^2) (CongruenceSubgroup.Gamma0Map q g)=1
  rw [inv_pow,hχ,inv_one]
  exact MulChar.one_apply (KloostermanCosets.Gamma0Map_isUnit g)

lemma character_one (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) (g : effectiveGamma0 q) :
    character χ g=1 := by
  obtain ⟨a,rfl⟩ := gamma0Projection_surjective q g
  rw [character_projection,nebentypus_one χ hχ]

/-- The genuine equivariant representative of the constant class is globally one almost everywhere. -/
lemma representative_one (χ : DirichletCharacter ℂ q) (hχ : χ^2=1) :
    representative χ (oneVector q)=ᵐ[volume] fun _ => (1:ℂ) := by
  apply (EquivariantDomainL2.ae_domain_iff (character χ)
    (representative_automorphic χ (oneVector q)) (fun g z => by rw [character_one χ hχ g,one_mul])).mp
  exact (representative_ae_domain χ (oneVector q)).trans (oneVector_ae q)

end DirichletWeylBound.QuadraticConstantVector
