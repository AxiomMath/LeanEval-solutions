module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeBesselCoefficientRelation

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalHeckeCoefficients
open MeasureTheory EffectiveNebentypus AutomorphicLaplacian CuspFourierMode
variable {q : ℕ} [NeZero q]
variable (χ : DirichletCharacter ℂ q) (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
  (he : laplacian (character χ) (norm_character χ) u=(lam:ℂ) • u.val)

include he in
/-- Actual canonical-order K classification at literal infinity, independent of the chosen cusp atlas. -/
theorem classify (n : ℤ) (hn : n≠0) :
    ∃ C : ℂ, mode χ u.val 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => C*OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y) :=
  OriginalCuspModeClassification.classify χ u lam he 1 (OriginalInfinityZeroMode.singular_one χ)
    n hn _ (by exact Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ) ≠ 0))

/-- Chosen genuine literal-infinity K coefficient; the zero-index convention is fixed explicitly. -/
def coefficient (n : ℤ) : ℂ :=
  if hn : n=0 then 0 else Classical.choose (classify χ u lam he n hn)

lemma coefficient_zero : coefficient χ u lam he 0=0 := by simp [coefficient]

lemma coefficient_spec (n : ℤ) (hn : n≠0) :
    mode χ u.val 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => coefficient χ u lam he n*OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y) := by
  simp only [coefficient,dite_eq_right hn]
  exact Classical.choose_spec (classify χ u lam he n hn)

/-- Actual K coefficients are unique, so the choice introduces no normalization freedom. -/
lemma coefficient_unique (n : ℤ) (hn : n≠0) (c : ℂ)
    (hc : mode χ u.val 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => c*OriginalPoincareBessel.profile (Complex.sqrt (1/4-(lam:ℂ))) n y)) :
    coefficient χ u lam he n=c :=
  HeckeBesselProfiles.cancel_profile _ hn ((coefficient_spec χ u lam he n hn).symm.trans hc)

/-- Genuine simultaneous original Laplacian/Hecke eigenvectors satisfy the exact prime coefficient relation. -/
theorem recurrence (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q) (a : ℂ)
    (hT : PrimeHeckeL2.operator p hpq χ u.val=a • u.val) (n : ℤ) (hn : n≠0) :
    a*coefficient χ u lam he n=coefficient χ u lam he ((p:ℤ)*n)+
      (χ⁻¹ (p:ZMod q))^2*(if (p:ℤ) ∣ n then coefficient χ u lam he (n/(p:ℤ)) else 0) :=
  HeckeBesselCoefficientRelation.of_modes p hpq χ u.val a _ hT
    (coefficient χ u lam he) (coefficient_spec χ u lam he) n hn

theorem recurrence_not_dvd (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q) (a : ℂ)
    (hT : PrimeHeckeL2.operator p hpq χ u.val=a • u.val) (n : ℤ) (hn : n≠0)
    (hd : ¬ (p:ℤ) ∣ n) :
    a*coefficient χ u lam he n=coefficient χ u lam he ((p:ℤ)*n) := by
  simpa only [ite_eq_right hd,mul_zero,add_zero] using recurrence χ u lam he p hpq a hT n hn

theorem recurrence_dvd (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q) (a : ℂ)
    (hT : PrimeHeckeL2.operator p hpq χ u.val=a • u.val) (n : ℤ) (hn : n≠0)
    (hd : (p:ℤ) ∣ n) :
    a*coefficient χ u lam he n=coefficient χ u lam he ((p:ℤ)*n)+
      (χ⁻¹ (p:ZMod q))^2*coefficient χ u lam he (n/(p:ℤ)) := by
  simpa only [ite_eq_left hd] using recurrence χ u lam he p hpq a hT n hn

end DirichletWeylBound.OriginalHeckeCoefficients
