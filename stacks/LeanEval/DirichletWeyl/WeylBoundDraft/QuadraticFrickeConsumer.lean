module

public import LeanEval.DirichletWeyl.WeylBoundDraft.QuadraticFrickeFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.FrickeEisensteinPairing
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareDomainL2

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.QuadraticFrickeConsumer
open Complex MeasureTheory Set PoincareUnfolding HyperbolicQuotient
open EisensteinContinuation EisensteinCriticalDomain
open scoped ComplexConjugate
variable {q : ℕ} [NeZero q]

lemma critical_automorphic (χ : DirichletCharacter ℂ q) (t : ℝ) (ht : t≠0) :
    IsAutomorphic χ (FrickeEisensteinContinuation.value χ (criticalPoint t)) := by
  apply FrickeEisensteinPairing.pull_automorphic χ
    (F:=fun z => continuedE (χ⁻¹) (criticalPoint t) (z.re,z.im))
  intro g z
  exact EisensteinCriticalLine.critical_automorphy (χ⁻¹) t (.inl ht) g z

/-- Absolute integrability of the actual original-domain compact-seed pairing. -/
theorem integrable_pair (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) (t : ℝ) (ht : t≠0) :
    IntegrableOn (fun z : UpperHalfPlane => conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
      PoincareDomainL2.value χ n φ hφ ha hs z) (gamma0Domain q) := by
  have hu := compact_seed_poincare_unfolding χ n φ
    (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z)
    (critical_automorphic χ t ht) hφ (FrickeEisensteinPairing.continuous_spatial χ (criticalPoint t)) ha hs
  apply hu.1.congr
  filter_upwards [PoincareDomainL2.value_ae χ n φ hφ ha hs] with z hz
  rw [hz]
  exact mul_comm _ _

/-- The exact Hermitian unfolding identity for the same actual original pairing. -/
theorem conj_pair_eq_integral (χ : DirichletCharacter ℂ q) (n : ℤ) (φ : ℝ → ℂ) (hφ : Continuous φ)
    {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b) (t : ℝ) (ht : t≠0) :
    conj (FrickeEisensteinPairing.pair χ n φ (criticalPoint t)) =
      ∫ z in gamma0Domain q, conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
        PoincareDomainL2.value χ n φ hφ ha hs z := by
  have hu := poincare_unfold_cuspStrip χ n φ
    (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z)
    (critical_automorphic χ t ht)
    (seedPair_integrable_cuspStrip n φ _ hφ
      (FrickeEisensteinPairing.continuous_spatial χ (criticalPoint t)) ha hs)
  calc
    _ = ∫ z in cuspStrip, seedPair n φ
        (fun z : UpperHalfPlane => FrickeEisensteinContinuation.value χ (criticalPoint t) z) z := by
      unfold FrickeEisensteinPairing.pair
      rw [← integral_conj]
      apply integral_congr_ae
      exact ae_of_all _ (fun z => by simp [seedPair])
    _ = ∫ z in gamma0Domain q, PoincareSeries.series χ n φ z*
        conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z) := hu.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [PoincareDomainL2.value_ae χ n φ hφ ha hs] with z hz
      rw [hz]
      exact mul_comm _ _

/-- One actual index-one Fourier identity and original integrability theorem, with no quadratic spectral isometry assumption. -/
theorem actual_coefficient_and_pair (χ : DirichletCharacter ℂ q) (hq : q≠1)
    (φ : ℝ → ℂ) (hφ : Continuous φ) {a b : ℝ} (ha : 0<a) (hs : Function.support φ ⊆ Icc a b)
    (y : ℝ) (hy : 0<y) (t : ℝ) (ht : t≠0) :
    (FrickeEisensteinContinuation.coefficient χ 1 y hy (criticalPoint t)=
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)*(Real.sqrt y:ℂ)*
        BesselK.K (criticalPoint t-1/2) (2*Real.pi*y) ∧
      FrickeEisensteinCoefficient.prefactor χ (criticalPoint t)≠0) ∧
    IntegrableOn (fun z : UpperHalfPlane => conj (FrickeEisensteinContinuation.value χ (criticalPoint t) z)*
      PoincareDomainL2.value χ 1 φ hφ ha hs z) (gamma0Domain q) :=
  ⟨QuadraticFrickeFourier.coefficient_one χ hq y hy t ht,integrable_pair χ 1 φ hφ ha hs t ht⟩

end DirichletWeylBound.QuadraticFrickeConsumer
