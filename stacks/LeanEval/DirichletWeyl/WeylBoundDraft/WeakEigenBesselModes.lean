module

public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakEigenFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalBesselFourierModes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.WeakEigenBesselModes
open Complex MeasureTheory CompactQuotientL2 CuspidalZeroMode CuspFourierMode
open CuspNebentypus Set
open scoped ENNReal ContDiff
variable {q : ℕ} [NeZero q]

theorem classify (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
    (n : ℤ) (hn : n ≠ 0) (ν : ℂ) (hν : ν^2 = 1/4-(lam:ℂ)) :
    ∃ C : ℂ, mode χ f (RationalCuspAtlas.matrix i) n =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => C*((Real.sqrt y:ℂ)*BesselK.K ν (2*Real.pi*|(n:ℝ)| * y))) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : 0 < 2*Real.pi*|(n:ℝ)| := mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hnr)
  apply WeakBesselClassification.weak ν ha (locallyIntegrableOn_mode χ f _ n)
  · rw [OriginalBesselFourierModes.potential_eq lam n ν hν]
    exact WeakEigenFourierModes.weak_real χ f lam hw _ hs n
  · exact (CuspFourierTail.tail_le_norm χ f i n le_rfl).trans_lt ENNReal.ofReal_lt_top

/-- A canonical order may be chosen using the genuine complex square root of 1/4−λ. -/
theorem classify_sqrt (χ : DirichletCharacter ℂ q)
    (f : DomainL2 q) (lam : ℝ)
    (hw : ClassicalSeedEigenEquation.Equation χ f lam)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
    (n : ℤ) (hn : n ≠ 0) :
    ∃ C : ℂ, mode χ f (RationalCuspAtlas.matrix i) n =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => C*((Real.sqrt y:ℂ)*BesselK.K (Complex.sqrt (1/4-(lam:ℂ)))
        (2*Real.pi*|(n:ℝ)| * y))) :=
  classify χ f lam hw i hs n hn _ (by exact Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ) ≠ 0))

end DirichletWeylBound.WeakEigenBesselModes
