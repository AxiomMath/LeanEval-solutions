module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientL2
public import Mathlib.MeasureTheory.Group.Action

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.EquivariantDomainL2
open HyperbolicQuotient WeightedCompactPoincare CompactQuotientL2 MeasureTheory Function Filter

/-- Extend a domain representative to the actual orbit by the exact character multiplier. -/
def extension {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (f : UpperHalfPlane → ℂ)
    (z : UpperHalfPlane) : ℂ :=
  ∑' g : effectiveGamma0 q, (ρ g)⁻¹ * (gamma0Domain q).indicator f (g • z)

/-- Disjointness makes this explicit extension a right inverse to restriction. -/
theorem extension_on_domain {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (f : UpperHalfPlane → ℂ) {z : UpperHalfPlane} (hz : z ∈ gamma0Domain q) :
    extension ρ f z = f z := by
  classical
  rw [extension, tsum_eq_single (1 : effectiveGamma0 q)]
  · simp [hz]
  · intro g hg
    have hn : g • z ∉ gamma0Domain q := fun h => hg (eq_one_of_subgroupDomain _ g hz h)
    simp [Set.indicator_of_notMem hn]

/-- Exact equivariance holds pointwise, including off the conull covered orbit set. -/
theorem extension_smul {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (f : UpperHalfPlane → ℂ) (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    extension ρ f (g • z) = ρ g * extension ρ f z := by
  have he (a : effectiveGamma0 q) :
      (ρ a)⁻¹ * (gamma0Domain q).indicator f (a • (g • z)) =
        ρ g * ((ρ (a*g))⁻¹ * (gamma0Domain q).indicator f ((a*g) • z)) := by
    simp only [map_mul, mul_smul]
    field_simp [character_ne_zero ρ g, character_ne_zero ρ a]
  simp only [extension, he, tsum_mul_left]
  congr 1
  exact (Equiv.mulRight g).tsum_eq (fun a : effectiveGamma0 q =>
    (ρ a)⁻¹ * (gamma0Domain q).indicator f (a • z))

theorem measurable_extension {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    {f : UpperHalfPlane → ℂ} (hf : Measurable f) : Measurable (extension ρ f) := by
  apply Measurable.tsum
  intro g
  exact measurable_const.mul ((hf.indicator (measurableSet_gamma0Domain q)).comp
    (measurable_const_smul g))

theorem extension_ae_domain {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (f : UpperHalfPlane → ℂ) : extension ρ f =ᵐ[volume.restrict (gamma0Domain q)] f := by
  filter_upwards [ae_restrict_mem (measurableSet_gamma0Domain q)] with z hz
  exact extension_on_domain ρ f hz

/-- The domain norm is the actual hyperbolic quotient norm of the extension. -/
theorem memLp_extension_iff {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    (f : UpperHalfPlane → ℂ) :
    MemLp (extension ρ f) 2 (volume.restrict (gamma0Domain q)) ↔
      MemLp f 2 (volume.restrict (gamma0Domain q)) :=
  memLp_congr_ae (extension_ae_domain ρ f)

/-- Every Hilbert class has a genuinely measurable equivariant representative. -/
theorem equivariant_representative {q : ℕ} (ρ : effectiveGamma0 q →* ℂ) (f : DomainL2 q) :
    ∃ F : UpperHalfPlane → ℂ, Measurable F ∧
      (∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z) ∧
      ∃ hF : MemLp F 2 (volume.restrict (gamma0Domain q)), hF.toLp F = f := by
  refine ⟨extension ρ f, measurable_extension ρ (Lp.stronglyMeasurable f).measurable,
    extension_smul ρ f, (memLp_extension_iff ρ f).mpr (Lp.memLp f), ?_⟩
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (extension_ae_domain ρ f)

/-- For actual equivariant functions equality in quotient norm means global a.e. equality. -/
theorem ae_domain_iff {q : ℕ} (ρ : effectiveGamma0 q →* ℂ)
    {F G : UpperHalfPlane → ℂ}
    (hF : ∀ g : effectiveGamma0 q, ∀ z, F (g • z) = ρ g * F z)
    (hG : ∀ g : effectiveGamma0 q, ∀ z, G (g • z) = ρ g * G z) :
    F =ᵐ[volume.restrict (gamma0Domain q)] G ↔ F =ᵐ[volume] G := by
  constructor
  · intro h
    have hh : ∀ᵐ z : UpperHalfPlane, z ∈ gamma0Domain q → F z = G z :=
      (ae_restrict_iff' (measurableSet_gamma0Domain q)).mp h
    have ht : ∀ᵐ z : UpperHalfPlane, ∀ g : effectiveGamma0 q,
        g • z ∈ gamma0Domain q → F (g • z) = G (g • z) := by
      rw [ae_all_iff]
      intro g
      exact (tendsto_smul_ae volume g).eventually hh
    filter_upwards [ht, ae_covers_subgroupDomain (effectiveGamma0 q)] with z hz hc
    obtain ⟨g, hg⟩ := hc
    have he := hz g hg
    rw [hF, hG] at he
    exact mul_left_cancel₀ (character_ne_zero ρ g) he
  · exact fun h => h.filter_mono (ae_mono Measure.restrict_le_self)

end DirichletWeylBound.EquivariantDomainL2
