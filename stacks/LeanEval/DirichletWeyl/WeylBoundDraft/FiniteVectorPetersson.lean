module

public import LeanEval.DirichletWeyl.WeylBoundDraft.RapidPeterssonPairing
public import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FiniteVectorPetersson
open UpperHalfPlane Complex MeasureTheory HalfPlaneRapidDecay RapidPeterssonPairing
variable {R : Type*} [Fintype R]

/-- Literal finite contraction on the genuine full modular fundamental domain, linear in the first vector. -/
def pair (odd : Bool) (F G : R → ℍ → ℂ) : ℂ :=
  ∫ τ in ModularGroup.fdo, (weight odd τ : ℂ)*∑ r, F r τ*star (G r τ)

def mass (odd : Bool) (F : R → ℍ → ℂ) : ℝ :=
  ∫ τ in ModularGroup.fdo, weight odd τ*∑ r, ‖F r τ‖^2

lemma integrable_contraction (odd : Bool) (F G : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hG : ∀ r, Continuous (G r))
    (hdF : ∀ r, Rapid (F r)) (hdG : ∀ r, Rapid (G r)) :
    IntegrableOn (fun τ => (weight odd τ : ℂ)*∑ r, F r τ*star (G r τ)) ModularGroup.fdo := by
  simp_rw [Finset.mul_sum,←mul_assoc]
  exact integrable_finsetSum _ (fun r _ => integrable_density odd (hF r) (hG r) (hdF r) (hdG r))

lemma integrable_mass (odd : Bool) (F : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hdF : ∀ r, Rapid (F r)) :
    IntegrableOn (fun τ => weight odd τ*∑ r, ‖F r τ‖^2) ModularGroup.fdo := by
  simp_rw [Finset.mul_sum]
  exact integrable_finsetSum _ (fun r _ => integrable_massDensity odd (hF r) (hdF r))

lemma pair_sum (odd : Bool) (F G : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hG : ∀ r, Continuous (G r))
    (hdF : ∀ r, Rapid (F r)) (hdG : ∀ r, Rapid (G r)) :
    pair odd F G = ∑ r, ∫ τ in ModularGroup.fdo, density odd (F r) (G r) τ := by
  unfold pair
  simp_rw [Finset.mul_sum,←mul_assoc]
  exact integral_finsetSum _ (fun r _ => integrable_density odd (hF r) (hG r) (hdF r) (hdG r))

lemma mass_sum (odd : Bool) (F : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hdF : ∀ r, Rapid (F r)) :
    mass odd F = ∑ r, ∫ τ in ModularGroup.fdo, massDensity odd (F r) τ := by
  unfold mass
  simp_rw [Finset.mul_sum]
  exact integral_finsetSum _ (fun r _ => integrable_massDensity odd (hF r) (hdF r))

lemma mass_nonneg (odd : Bool) (F : R → ℍ → ℂ) : 0 ≤ mass odd F :=
  integral_nonneg (fun τ => mul_nonneg (weight_pos odd τ).le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma pair_self (odd : Bool) (F : R → ℍ → ℂ) : pair odd F F = (mass odd F : ℂ) := by
  rw [pair,mass,←integral_complex_ofReal]
  apply integral_congr_ae
  exact ae_of_all _ (fun τ => by
    dsimp only
    rw [Complex.ofReal_mul,Complex.ofReal_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    simp only [Complex.star_def,Complex.ofReal_pow,Complex.mul_conj'])

lemma component_mass_le (odd : Bool) (F : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hdF : ∀ r, Rapid (F r)) (r : R) :
    (∫ τ in ModularGroup.fdo, massDensity odd (F r) τ) ≤ mass odd F := by
  rw [mass_sum odd F hF hdF]
  have hh (s : R) : (0:ℝ) ≤ ∫ τ in ModularGroup.fdo, massDensity odd (F s) τ :=
    integral_nonneg (massDensity_nonneg odd (F s))
  exact Finset.single_le_sum (fun s _ => hh s) (Finset.mem_univ r)

lemma mass_pos_of_component (odd : Bool) (F : R → ℍ → ℂ)
    (hF : ∀ r, Continuous (F r)) (hdF : ∀ r, Rapid (F r)) (r : R)
    (hr : 0 < ∫ τ in ModularGroup.fdo, massDensity odd (F r) τ) : 0 < mass odd F :=
  hr.trans_le (component_mass_le odd F hF hdF r)

lemma nonzero_of_mass_pos (odd : Bool) (F : R → ℍ → ℂ) (h : 0 < mass odd F) : F ≠ 0 := by
  intro he
  subst F
  simp [mass] at h

end DirichletWeylBound.FiniteVectorPetersson
