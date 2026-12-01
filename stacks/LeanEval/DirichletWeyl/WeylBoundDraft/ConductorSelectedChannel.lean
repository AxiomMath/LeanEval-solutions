module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OddSquareConductor
public import LeanEval.DirichletWeyl.WeylBoundDraft.MixedInducingPair
public import LeanEval.DirichletWeyl.WeylBoundDraft.RootNumber

set_option maxSynthPendingDepth 3

@[expose] public section

namespace DirichletWeylBound.ConductorSelectedChannel
open CharacterCRT MixedInducingPair

lemma split {q : ℕ} [NeZero q] (hq : q.IsCubeFree') (hodd : Odd q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∃ b : ℕ,q=(χ^2).conductor*b ∧ (χ^2).conductor.Coprime b :=
  ⟨q/(χ^2).conductor,(Nat.mul_div_cancel' (χ^2).conductor_dvd_level).symm,
    OddSquareConductor.square_unitary hq hodd χ hχ⟩

lemma conductor_gt_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ^2≠1) :
    1<(χ^2).conductor := by
  have hp := Nat.pos_of_ne_zero (χ^2).conductor_ne_zero
  have hn : (χ^2).conductor≠1 := mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hχ
  omega

/-- The conductor-selected decomposition forces a principal transverse square and primitive axis square. -/
lemma factors {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) :
    (axisCharacter h χ).IsPrimitive ∧ transverseCharacter h χ=1 := by
  have H := OddSquareConductor.inverse_square_crt h χ
  rw [inv_pow,DirichletCharacter.conductor_inv,ha] at H
  change a=(axisCharacter h χ).conductor*(transverseCharacter h χ).conductor at H
  have hd : (transverseCharacter h χ).conductor∣a := by
    exact (dvd_mul_left (transverseCharacter h χ).conductor (axisCharacter h χ).conductor).trans
      (dvd_of_eq H.symm)
  have hd1 : (transverseCharacter h χ).conductor=1 := by
    have HH := Nat.dvd_gcd hd (transverseCharacter h χ).conductor_dvd_level
    rw [h.gcd_eq_one] at HH
    exact Nat.dvd_one.mp HH
  refine ⟨?_,DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd1⟩
  change (axisCharacter h χ).conductor=a
  simpa only [hd1,mul_one] using H.symm

lemma mu_eq_one {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) : mu h χ=1 := by
  rw [←transverse_inverse,(factors h χ ha).2,inv_one,map_one]

lemma nu_eq_square {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) : nu h χ=χ^2 := by
  have H := pair h χ
  simpa only [mu_eq_one h χ ha,one_mul] using H

lemma twist {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) : χ*(mu h χ)⁻¹=χ := by
  rw [mu_eq_one h χ ha,inv_one,mul_one]

lemma scalar_character {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) : psi h χ=(χ⁻¹)^2 := by
  rw [psi,mu_eq_one h χ ha,nu_eq_square h χ ha,one_mul,inv_pow]

lemma gauss_norm_sq {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (χ : DirichletCharacter ℂ (a*b)) (ha : (χ^2).conductor=a) :
    ‖gaussSum (axisCharacter h χ) ZMod.stdAddChar‖^2=(a:ℝ) :=
  norm_gaussSum_sq _ (factors h χ ha).1

end DirichletWeylBound.ConductorSelectedChannel
