module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalPrimeHeckeFourier
public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeBesselProfiles

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.HeckeBesselCoefficientRelation
open MeasureTheory CompactQuotientL2 OriginalPoincareBessel CuspFourierMode
open HeckeBesselProfiles
variable {q : ℕ} [NeZero q]

/-- The actual original mode identity forces the coefficient relation for every genuine K expansion. -/
theorem of_modes (p : ℕ) [Fact p.Prime] (hpq : p.Coprime q)
    (χ : DirichletCharacter ℂ q) (f : DomainL2 q) (a ν : ℂ)
    (he : PrimeHeckeL2.operator p hpq χ f=a • f) (ρ : ℤ → ℂ)
    (hρ : ∀ n : ℤ, n≠0 → mode χ f 1 n =ᵐ[volume.restrict (Set.Ioi (0:ℝ))]
      (fun y => ρ n*profile ν n y)) (n : ℤ) (hn : n≠0) :
    a*ρ n=ρ ((p:ℤ)*n)+(χ⁻¹ (p:ZMod q))^2*(if (p:ℤ) ∣ n then ρ (n/(p:ℤ)) else 0) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hpZ : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpn : (p:ℤ)*n ≠ 0 := mul_ne_zero hpZ hn
  have hm := OriginalPrimeHeckeFourier.eigenvector_mode p hpq χ f a he n
  have hs := AffinePeriodicZeroMean.ae_mul (inv_pos.mpr hpR) (hρ ((p:ℤ)*n) hpn)
  apply cancel_profile ν hn
  by_cases hd : (p:ℤ) ∣ n
  · have hediv : (p:ℤ)*(n/(p:ℤ))=n := Int.mul_ediv_cancel' hd
    have hnd : n/(p:ℤ) ≠ 0 := by
      intro h
      rw [h,mul_zero] at hediv
      exact hn hediv.symm
    have hb := AffinePeriodicZeroMean.ae_mul hpR (hρ (n/(p:ℤ)) hnd)
    filter_upwards [hm,hρ n hn,hs,hb,ae_restrict_mem measurableSet_Ioi] with y hm hn₁ hs hb hyp
    have hs' : mode χ f 1 ((p:ℤ)*n) (y/p)=ρ ((p:ℤ)*n)*profile ν ((p:ℤ)*n) (y/p) := by
      simpa only [div_eq_mul_inv,mul_comm y] using hs
    rw [hn₁,hs',ite_eq_left hd,hb] at hm
    have hf := finite_profile ν p hp n hyp
    have hi := infinite_profile ν p hp (n/(p:ℤ)) y
    rw [hediv] at hi
    simp only [ite_eq_left hd]
    linear_combination hm + ρ ((p:ℤ)*n)*hf + (χ⁻¹ (p:ZMod q))^2*ρ (n/(p:ℤ))*hi
  · filter_upwards [hm,hρ n hn,hs,ae_restrict_mem measurableSet_Ioi] with y hm hn₁ hs hyp
    have hs' : mode χ f 1 ((p:ℤ)*n) (y/p)=ρ ((p:ℤ)*n)*profile ν ((p:ℤ)*n) (y/p) := by
      simpa only [div_eq_mul_inv,mul_comm y] using hs
    rw [hn₁,hs',ite_eq_right hd,mul_zero,add_zero] at hm
    have hf := finite_profile ν p hp n hyp
    simp only [ite_eq_right hd,mul_zero,add_zero]
    linear_combination hm + ρ ((p:ℤ)*n)*hf

end DirichletWeylBound.HeckeBesselCoefficientRelation
