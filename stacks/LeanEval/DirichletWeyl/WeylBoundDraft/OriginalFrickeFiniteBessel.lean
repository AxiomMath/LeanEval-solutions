module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalFrickeBesselTransform
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalEisensteinFiniteGeometry

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalFrickeFiniteBessel
open Complex MeasureTheory Set CompactQuotientL2 PoincareDomainL2 OriginalPoincareBessel
open OriginalEisensteinFiniteGram EisensteinCriticalDomain
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1)

lemma standard_sum {κ : Type*} (s : Finset κ) (a : κ → ℂ) (F : κ → DomainL2 q) :
    OriginalFrickeChannel.standardTransform χ hχ (∑i∈s,a i • F i) =ᵐ[volume]
      fun t => ∑i∈s,a i*OriginalFrickeChannel.standardTransform χ hχ (F i) t := by
  have h := OriginalEisensteinFiniteGram.standard_sum (χ⁻¹)
    (OriginalFrickeChannel.inverse_nonquadratic χ hχ) s a (fun i => OriginalFricke.operator χ (F i))
  change OriginalChannelStandardDensity.standardTransform (χ⁻¹)
    (OriginalFrickeChannel.inverse_nonquadratic χ hχ) (OriginalFricke.operator χ (∑i∈s,a i • F i)) =ᵐ[volume] _
  simpa only [OriginalFrickeChannel.standardTransform,map_sum,map_smul] using h

variable {κ : Type*} (s : Finset κ) (a : κ → ℂ) (n : κ → ℕ) (φ : κ → ℝ → ℂ)
  (hφ : ∀i,Continuous (φ i)) {l u : ℝ} (hl : 0<l)
  (hs : ∀i,Function.support (φ i)⊆Icc l u)

/-- The actual finite selected-Eisenstein Hecke/K-transform polynomial. -/
def polynomial (t : ℝ) : ℂ := ∑i∈s,a i*conj (EisensteinHecke.coefficient q χ (-t) (n i))*
  transform (I*(t:ℂ)) (n i:ℤ) (φ i)

/-- Exact finite original vector, twisted by the genuine character without dividing by its values. -/
def twistedVector : DomainL2 q := vector χ s (fun i => a i*conj (χ (n i:ZMod q)))
  (fun i => (n i:ℤ)) φ hφ hl hs

include hχ in
lemma standard_vector (hn : ∀i∈s,0<n i) :
    OriginalFrickeChannel.standardTransform χ hχ (twistedVector χ s a n φ hφ hl hs) =ᵐ[volume]
      fun t => conj (FrickeEisensteinCoefficient.prefactor χ (criticalPoint t))*polynomial χ s a n φ t := by
  have h := standard_sum χ hχ s (fun i => a i*conj (χ (n i:ZMod q)))
    (fun i => value χ (n i:ℤ) (φ i) (hφ i) hl (hs i))
  have he := ae_all_iff.mpr (fun i : {i // i∈s} =>
    OriginalFrickeBesselTransform.standardTransform_ae χ hχ (n i) (hn i i.property)
      (φ i) (hφ i) hl (hs i))
  filter_upwards [h,he] with t ht he
  change OriginalFrickeChannel.standardTransform χ hχ (∑i∈s,(a i*conj (χ (n i:ZMod q))) •
    value χ (n i:ℤ) (φ i) (hφ i) hl (hs i)) t = _
  rw [ht,polynomial,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [he ⟨i,hi⟩]
  have hc := congrArg (starRingEnd ℂ) (OriginalFrickeSelectedProduct.twisted_scalar χ t (n i))
  simp only [map_mul] at hc
  calc
    _ = a i*(conj (χ (n i:ZMod q))*conj (OriginalFrickeSelectedProduct.scalar χ t (n i)))*
        transform (I*(t:ℂ)) (n i:ℤ) (φ i) := by ring
    _ = _ := by rw [hc];ring

include hχ hφ hl hs in
lemma integrable_density (hn : ∀i∈s,0<n i) :
    Integrable (fun t : ℝ => ‖FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)‖^2*
      ‖polynomial χ s a n φ t‖^2) := by
  apply (OriginalFrickeChannel.integrable_norm_sq χ hχ (twistedVector χ s a n φ hφ hl hs)).congr
  filter_upwards [standard_vector χ hχ s a n φ hφ hl hs hn] with t ht
  rw [ht,norm_mul,norm_conj,mul_pow]

include hχ in
/-- Exact finite selected density is the norm of the genuine original channel projection. -/
theorem projected_norm_sq (hn : ∀i∈s,0<n i) :
    ‖OriginalFrickeChannel.projection χ hχ (twistedVector χ s a n φ hφ hl hs)‖^2 =
      (2*Real.pi)⁻¹*(∫ t : ℝ, ‖FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)‖^2*
        ‖polynomial χ s a n φ t‖^2) := by
  rw [OriginalFrickeChannel.integral_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [standard_vector χ hχ s a n φ hφ hl hs hn] with t ht
  rw [ht,norm_mul,norm_conj,mul_pow]

include hχ hφ hs in
/-- The actual finite Hecke polynomial density is bounded by the literal finite Kloosterman matrix. -/
theorem geometric_bound (hn : ∀i∈s,0<n i) :
    (2*Real.pi)⁻¹*(∫ t : ℝ, ‖FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)‖^2*
      ‖polynomial χ s a n φ t‖^2) ≤
      (OriginalEisensteinFiniteGeometry.geometricMatrix χ s
        (fun i => a i*conj (χ (n i:ZMod q))) (fun i => (n i:ℤ)) φ hl).re := by
  rw [← projected_norm_sq χ hχ s a n φ hφ hl hs hn,
    ← OriginalEisensteinFiniteGeometry.norm_sq_eq χ s _ _ φ hφ hl hs]
  have h := IsometricChannelDecomposition.norm_sq_identity (OriginalFrickeChannel.channel χ hχ)
    (twistedVector χ s a n φ hφ hl hs)
  change ‖twistedVector χ s a n φ hφ hl hs‖^2=
    ‖OriginalFrickeChannel.projection χ hχ (twistedVector χ s a n φ hφ hl hs)‖^2+_ at h
  change _ ≤ ‖twistedVector χ s a n φ hφ hl hs‖^2
  rw [h]
  exact le_add_of_nonneg_right (sq_nonneg _)

end DirichletWeylBound.OriginalFrickeFiniteBessel
