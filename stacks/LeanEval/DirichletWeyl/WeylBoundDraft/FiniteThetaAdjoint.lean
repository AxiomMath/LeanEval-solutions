module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaPrincipalDomain
public import Mathlib.MeasureTheory.Integral.Prod

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteThetaAdjoint
open UpperHalfPlane Complex MeasureTheory Set
open TernaryThetaPrincipalDomain
variable {R : Type*} [Fintype R]

def double (ω : ℍ → ℝ) (κ : R → ℍ → ℍ → ℂ) (F : ℍ → ℂ) (G : R → ℍ → ℂ)
    (p : ℍ × ℍ) : ℂ := star (F p.2)*((ω p.1:ℂ)*∑ r, star (G r p.1)*κ r p.2 p.1)

lemma source_integral (N : ℕ) (ω : ℍ → ℝ) (κ : R → ℍ → ℍ → ℂ) (F : ℍ → ℂ) (G : R → ℍ → ℂ)
    (τ : ℍ) (hκ : ∀ r, IntegrableOn (fun z => star (F z)*κ r z τ) (domain N)) :
    (∫ z in domain N, double ω κ F G (τ,z)) =
      (ω τ:ℂ)*∑ r, (∫ z in domain N, star (F z)*κ r z τ)*star (G r τ) := by
  have he : (fun z => double ω κ F G (τ,z)) =
      fun z => ∑ r, ((ω τ:ℂ)*star (G r τ))*(star (F z)*κ r z τ) := by
    funext z
    simp only [double,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  rw [he,integral_finsetSum _ (fun r _ => (hκ r).const_mul _)]
  simp_rw [integral_const_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma target_integral (ω : ℍ → ℝ) (κ : R → ℍ → ℍ → ℂ) (F : ℍ → ℂ) (G : R → ℍ → ℂ) (z : ℍ) :
    (∫ τ in ModularGroup.fdo, double ω κ F G (τ,z)) =
      star (F z)*(∫ τ in ModularGroup.fdo, (ω τ:ℂ)*∑ r, star (G r τ)*κ r z τ) :=
by
  change (∫ τ in ModularGroup.fdo, star (F z)*((ω τ:ℂ)*∑ r, star (G r τ)*κ r z τ)) = _
  exact integral_const_mul _ _

/-- Exact finite-vector adjoint Fubini. All normalization is the one supplied source coefficient c. -/
lemma adjoint (N : ℕ) (c : ℂ) (ω : ℍ → ℝ) (κ : R → ℍ → ℍ → ℂ) (F : ℍ → ℂ) (G : R → ℍ → ℂ)
    (hκ : ∀ r τ, IntegrableOn (fun z => star (F z)*κ r z τ) (domain N))
    (ht : Integrable (double ω κ F G)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N)))) :
    (∫ τ in ModularGroup.fdo, (ω τ:ℂ)*∑ r,
      (c*(∫ z in domain N, star (F z)*κ r z τ))*star (G r τ)) =
      c*∫ z in domain N, star (F z)*(∫ τ in ModularGroup.fdo, (ω τ:ℂ)*∑ r, star (G r τ)*κ r z τ) := by
  have he (τ : ℍ) : (ω τ:ℂ)*∑ r, (c*(∫ z in domain N, star (F z)*κ r z τ))*star (G r τ) =
      c*(∫ z in domain N, double ω κ F G (τ,z)) := by
    rw [source_integral N ω κ F G τ (fun r => hκ r τ)]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp_rw [he]
  have hu : Integrable (Function.uncurry (fun τ z => double ω κ F G (τ,z)))
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N))) := ht
  rw [integral_const_mul,integral_integral_swap hu]
  simp_rw [target_integral]

lemma integrable_source_adjoint (N : ℕ) (ω : ℍ → ℝ) (κ : R → ℍ → ℍ → ℂ) (F : ℍ → ℂ) (G : R → ℍ → ℂ)
    (ht : Integrable (double ω κ F G)
      ((volume.restrict ModularGroup.fdo).prod (volume.restrict (domain N)))) :
    IntegrableOn (fun z => star (F z)*(∫ τ in ModularGroup.fdo, (ω τ:ℂ)*∑ r, star (G r τ)*κ r z τ)) (domain N) := by
  change Integrable (fun z => star (F z)*(∫ τ in ModularGroup.fdo, (ω τ:ℂ)*∑ r, star (G r τ)*κ r z τ)) (volume.restrict (domain N))
  have h := ht.integral_prod_right
  simpa only [target_integral] using h

end DirichletWeylBound.FiniteThetaAdjoint
