module

public import LeanEval.DirichletWeyl.WeylBoundDraft.FourTensorChannelFactor

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.FourGroupedChannelWeight
open Complex FourTensorChannelFactor
variable {m : ℕ} [NeZero m]

omit [NeZero m] in
/-- The exact middle-row scalar has norm one-half on the conjugate critical line. -/
theorem middle_norm (h : (4:ℕ).Coprime m) (ψ : DirichletCharacter ℂ m) (t : ℝ) :
    ‖(-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψ (2:ZMod m)‖=(1/2:ℝ) := by
  have hc : Nat.Coprime 2 m := Nat.Coprime.of_dvd_left (by decide) h
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime 2 m).mpr hc
  have hψ : ‖ψ (2:ZMod m)‖=1 := by
    change ‖ψ ((2:ℕ):ZMod m)‖=1
    rw [←hu]
    exact DirichletCharacter.unit_norm_eq_one ψ u
  rw [norm_mul,hψ,mul_one,norm_neg]
  change ‖((2:ℕ):ℂ)^(-2*(1/2-I*(t:ℂ)))‖=1/2
  rw [Complex.norm_natCast_cpow_of_pos (by decide : 0<2)]
  norm_num

/-- Sum all three genuine four-strata with their actual masses before normalization. -/
theorem sum (h : (4:ℕ).Coprime m) (ψq : DirichletCharacter ℂ (4*m))
    (ψm : DirichletCharacter ℂ m) (S : ℂ) (t : ℝ) :
    (∑ r : Fin 3,‖scalar ψq ψm S t r‖^2/FourBoundaryBasisCore.mass r)=
      ‖S/ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2/4 := by
  have he : ((-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψm (2:ZMod m)*S)/
      ψq.LFunction (2*(1/2-I*(t:ℂ)))=
      ((-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψm (2:ZMod m))*
        (S/ψq.LFunction (2*(1/2-I*(t:ℂ)))) := by ring
  rw [Fin.sum_univ_three]
  change ‖(0:ℂ)‖^2/2+‖S/ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2/8+
    ‖((-(2:ℂ)^(-2*(1/2-I*(t:ℂ))))*ψm (2:ZMod m)*S)/
      ψq.LFunction (2*(1/2-I*(t:ℂ)))‖^2/2=_
  simp only [norm_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_div,zero_add]
  rw [he,norm_mul,middle_norm h ψm t]
  ring

end DirichletWeylBound.FourGroupedChannelWeight
