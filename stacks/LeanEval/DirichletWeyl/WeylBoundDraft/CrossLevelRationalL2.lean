module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CrossLevelRationalMass
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspidalZeroMode
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus
public import LeanEval.DirichletWeyl.WeylBoundDraft.L2MassControl

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.CrossLevelRationalL2
open MeasureTheory HyperbolicQuotient CompactQuotientL2 CuspidalZeroMode EffectiveNebentypus
open CrossLevelRationalSubgroup CrossLevelRationalMass
open scoped MatrixGroups ENNReal
variable {q N : ℕ} [NeZero q] [NeZero N]

/-- The actual original representative pulled along a rational matrix, on the original full domain. -/
def pullback (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F : DomainL2 q)
    (z : UpperHalfPlane) : ℂ := representative χ F (real g • z)

omit [NeZero q] in
theorem measurable_pullback (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F : DomainL2 q) :
    Measurable (pullback χ g F) :=
  (measurable_representative χ F).comp (measurable_const_smul (real g))

/-- Genuine squared-mass bound, uniform in both the original vector and its character. -/
theorem mass_le (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F : DomainL2 q) :
    (∫⁻ z in gamma0Domain N, ENNReal.ofReal (‖pullback χ g F z‖^2)) ≤
      ENNReal.ofReal ((coefficient q N g : ℝ)*‖F‖^2) := by
  have h := CrossLevelRationalMass.pullback_le (q:=q) (N:=N) g
    (fun z => ENNReal.ofReal (‖representative χ F z‖^2))
    (((measurable_representative χ F).norm.pow_const 2).ennreal_ofReal)
    (fun γ z => by rw [representative_automorphic,norm_mul,norm_character,one_mul])
  have he : (∫⁻ z in gamma0Domain q, ENNReal.ofReal (‖representative χ F z‖^2)) =
      ENNReal.ofReal (‖F‖^2) := by
    rw [← L2MassControl.lintegral_sq_norm F]
    exact lintegral_congr_ae ((representative_ae_domain χ F).fun_comp (fun w : ℂ => ENNReal.ofReal (‖w‖^2)))
  rw [he] at h
  simpa only [pullback,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast] using h

/-- No global L² premise is added: rational pullback L² membership follows from finite index. -/
theorem memLp (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F : DomainL2 q) :
    MemLp (pullback χ g F) 2 (volume.restrict (gamma0Domain N)) :=
  L2MassControl.memLp_of_mass_le (measurable_pullback χ g F).aestronglyMeasurable (mass_le χ g F)

/-- A coarse norm estimate on the original domain, retaining the actual pullback representative. -/
theorem norm_toLp_le (χ : DirichletCharacter ℂ q) (g : GL (Fin 2) ℚ) (F : DomainL2 q) :
    ‖(memLp (N:=N) χ g F).toLp (pullback χ g F)‖ ≤ ((coefficient q N g:ℝ)+1)*‖F‖ :=
  L2MassControl.norm_le_of_mass_le (memLp (N:=N) χ g F) (Nat.cast_nonneg _) (norm_nonneg F) (mass_le χ g F)

end DirichletWeylBound.CrossLevelRationalL2
