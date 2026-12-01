module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.ReflectionKernel
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaReflectionDomain
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaAffineProjectedLifts

set_option maxSynthPendingDepth 3

/-!
# EQ-R2: reflection law for the projected vector lifts (POS-EQUIV)

`L(F ∘ J)_r = ± L(F)_{π r}` for every `Γ₀(N)`-invariant `F` (no regularity needed: the integrals are
compared via `TernaryThetaReflectionDomain.integral_reflection`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS
open UpperHalfPlane TernaryThetaAffineCoordinates TernaryThetaRectangularDiscriminant
    ReflectionMatrix
open MeasureTheory CongruenceSubgroup TernaryThetaPrincipalDomain

private theorem lift_reflection_aux (N : ℕ) [NeZero N] (F : ℍ → ℂ) (ε : ℂ)
    (K : Residues (width N) (period N) → ℍ → ℂ)
    (hK : ∀ g : Gamma0 N, ∀ r z, K r (g.val • z) = K r z)
    (hJ : ∀ r z, K r (J • z) = ε * K (resRefl N r) z)
    (hε : ε * ε = 1)
    (hF : ∀ g : Gamma0 N, ∀ z, F (g.val • z) = F z) (r : Residues (width N) (period N)) :
    ∫ z in domain N, star (F (J • z)) * K r z = ε * ∫ z in domain N, star (F z) * K (resRefl N r) z
        := by
  have h := TernaryThetaReflectionDomain.integral_reflection N
    (fun z => star (F z) * K (resRefl N r) z) (by
      intro g z
      obtain ⟨a, ha, he⟩ := g.property
      have hg : g • z = a • z := by
        change g.val • z = HyperbolicQuotient.effectiveProjection a • z
        rw [he]
      rw [hg]
      have h1 := hF (TernaryThetaDualAction.principal ⟨a, ha⟩) z
      have h2 := hK (TernaryThetaDualAction.principal ⟨a, ha⟩) (resRefl N r) z
      exact (congrArg₂ (fun x y => star x * y) h1 h2))
  rw [← h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have e := hJ (resRefl N r) z
  simp only [resRefl_involutive] at e
  simp only [e]
  linear_combination -(star (F (J • z)) * K r z) * hε

/-- **EQ-R2 (even)**: `L^{even}(F ∘ J)_r = L^{even}(F)_{π r}` for `Γ₀(N)`-invariant `F`. -/
theorem lift_reflection_even (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : ∀ g : Gamma0 N, ∀ z, F (g.val • z) = F z) (r : Residues (width N) (period N)) (τ : ℍ) :
    TernaryThetaAffineProjectedLifts.even N (fun z => F (J • z)) r τ =
      TernaryThetaAffineProjectedLifts.even N F (resRefl N r) τ := by
  unfold TernaryThetaAffineProjectedLifts.even
  have := lift_reflection_aux N F 1
    (fun r z => TernaryThetaAffineProjectedKernels.even N r z τ)
    (fun g r z => TernaryThetaAffineProjectedKernels.even_invariant g r z τ)
    (fun r z => by simpa using even_reflection N r z τ) (by simp) hF r
  rw [this, one_mul]

/-- **EQ-R2 (odd)**: `L^{odd}(F ∘ J)_r = L^{odd}(F)_{π r}` for `Γ₀(N)`-invariant `F`. -/
theorem lift_reflection_odd (N : ℕ) [NeZero N] (F : ℍ → ℂ)
    (hF : ∀ g : Gamma0 N, ∀ z, F (g.val • z) = F z) (r : Residues (width N) (period N)) (τ : ℍ) :
    TernaryThetaAffineProjectedLifts.odd N (fun z => F (J • z)) r τ =
      TernaryThetaAffineProjectedLifts.odd N F (resRefl N r) τ := by
  unfold TernaryThetaAffineProjectedLifts.odd
  have := lift_reflection_aux N F 1
    (fun r z => TernaryThetaAffineProjectedKernels.odd N r z τ)
    (fun g r z => TernaryThetaAffineProjectedKernels.odd_invariant g r z τ)
    (fun r z => by simpa using odd_reflection N r z τ) (by simp) hF r
  rw [this, one_mul]

end DirichletWeylBound.POS
