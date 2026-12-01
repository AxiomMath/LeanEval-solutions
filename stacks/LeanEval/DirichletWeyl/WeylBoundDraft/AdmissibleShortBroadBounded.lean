module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadPolynomial
public import LeanEval.DirichletWeyl.WeylBoundDraft.AdmissibleShortBroadHReplacement
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalContourRadius

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
open Complex Real Set MeasureTheory
namespace DirichletWeylBound.AdmissibleShortBroadBounded
open ProductMellin PhysicalProfileDyadic HOctantPoisson AdmissibleShortBroadPhysicalMassBound

/-- The full literal broad H family, before any principal projection, has a uniform
coarse polynomial bound for both original Boolean branches. -/
theorem exists_polynomial_bound (M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive → ∀b : Bool,∀T Δ : ℝ,
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T →
      ‖AdmissibleShortBroadHReplacement.broad χ b T Δ M‖≤
        C*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.modulusOrder M+9+loss M) := by
  obtain ⟨C,hC,hb⟩ := AdmissibleShortBroadPolynomial.exists_term_bound M
  obtain ⟨D,hD,hd⟩ := AdmissibleShortBroadPhysicalMassBound.exists_bound
  refine ⟨D*C,by positivity,?_⟩
  intro q iq χ hχ b T Δ hΔ hDT hQ
  have hΔ0 : 0<Δ := by linarith
  have hQ0 : 0<(q:ℝ)*T := by linarith
  obtain ⟨K,hK⟩ := AdmissibleShortBroadPhysicalProfile.exists_cutoff q T M
  have he : AdmissibleShortBroadHReplacement.broad χ b T Δ M=
      family q T M (fun _=>packets 4 K) (fun v e z=>AdmissibleShortDyadicPoisson.positiveTerm χ T Δ
        ((v.1+1:ℕ):ℝ) v.2 b z.2.2 (octant e (HActualMellin.frequency z))) := by
    unfold AdmissibleShortBroadHReplacement.broad
    simp_rw [←AdmissibleShortBroadPhysicalSpectrum.sum_series χ b T hΔ0 M K hK]
    exact original_eq χ hχ b T Δ M (fun _=>packets 4 K)
  rw [he]
  have hh := hd q T M K (fun _=>packets 4 K)
    (fun v e z=>AdmissibleShortDyadicPoisson.positiveTerm χ T Δ ((v.1+1:ℕ):ℝ) v.2 b z.2.2
      (octant e (HActualMellin.frequency z)))
    (C*((q:ℝ)*T)^(AdmissibleShortFiniteRestriction.modulusOrder M+9)) hQ (by positivity)
    (fun _=>Finset.Subset.refl _) hK (fun v hv e z hz _=>hb q χ T Δ hΔ hDT hQ v hv b z (octant e (HActualMellin.frequency z)) hz)
  exact hh.trans_eq (by rw [Real.rpow_add hQ0 (AdmissibleShortFiniteRestriction.modulusOrder M+9) (loss M)];ring)

/-- Bounded original radius Q^theta means the entire broad family is bounded by
one constant before q, chi and T. No change to the original cutoff radius is needed. -/
theorem exists_bounded_bound (θ : ℝ)(hθ : 0<θ)(R₀ : ℝ)(M : ℕ) : ∃C : ℝ,0<C ∧
    ∀(q : ℕ)[NeZero q](χ : DirichletCharacter ℂ q),χ.IsPrimitive → ∀b : Bool,∀T Δ : ℝ,
      1≤Δ → Δ^2≤T → 2≤(q:ℝ)*T → ((q:ℝ)*T)^θ≤R₀ →
      ‖AdmissibleShortBroadHReplacement.broad χ b T Δ M‖≤C := by
  obtain ⟨C,hC,hb⟩ := exists_polynomial_bound M
  let P := AdmissibleShortFiniteRestriction.modulusOrder M+9+loss M
  refine ⟨C*(max 1 R₀)^(max 0 P/θ),by positivity,?_⟩
  intro q iq χ hχ b T Δ hΔ hDT hQ hR
  exact (hb q χ hχ b T Δ hΔ hDT hQ).trans (mul_le_mul_of_nonneg_left
    (PrincipalContourRadius.bounded_conductor (by linarith : 1≤(q:ℝ)*T) hθ (hR.trans (le_max_right _ _)) P) hC.le)

end DirichletWeylBound.AdmissibleShortBroadBounded
