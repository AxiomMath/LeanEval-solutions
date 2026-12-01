module

public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalRegularFourierModes
public import LeanEval.DirichletWeyl.WeylBoundDraft.WeakBesselClassification
public import Mathlib.Analysis.RCLike.Sqrt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.OriginalBesselFourierModes
open Complex MeasureTheory CompactQuotientL2 EffectiveNebentypus AutomorphicLaplacian
open CuspNebentypus CuspFourierMode Set
open scoped ENNReal
variable {q : ℕ} [NeZero q]

/-- Exact frequency and spectral-parameter matching, with the original mode convention. -/
theorem potential_eq (lam : ℝ) (n : ℤ) (ν : ℂ) (hν : ν^2 = 1/4-(lam:ℂ)) :
    BesselKGrowingCompanion.potential ν (2*Real.pi*|(n:ℝ)|) =
      OriginalRegularFourierModes.potential lam n := by
  have ha2 : ((2*Real.pi*|(n:ℝ)|:ℝ):ℂ)^2 = ((4*Real.pi^2*(n:ℝ)^2:ℝ):ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    rw [mul_pow,mul_pow,sq_abs]
    ring
  funext y
  unfold BesselKGrowingCompanion.potential OriginalRegularFourierModes.potential
  rw [ha2,hν]
  push_cast
  ring

/-- The literal Fourier coefficient of every original eigenvector is an original K profile AE. -/
theorem classify (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
    (n : ℤ) (hn : n ≠ 0) (ν : ℂ) (hν : ν^2 = 1/4-(lam:ℂ)) :
    ∃ C : ℂ, mode χ u.val (RationalCuspAtlas.matrix i) n =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => C*((Real.sqrt y:ℂ)*BesselK.K ν (2*Real.pi*|(n:ℝ)| * y))) := by
  have hnr : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  have ha : 0 < 2*Real.pi*|(n:ℝ)| := mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hnr)
  apply WeakBesselClassification.weak ν ha (locallyIntegrableOn_mode χ u.val _ n)
  · rw [potential_eq lam n ν hν]
    exact OriginalRegularFourierModes.weak_real χ u lam he _ hs n
  · exact (CuspFourierTail.tail_le_norm χ u.val i n le_rfl).trans_lt ENNReal.ofReal_lt_top

/-- A canonical order may be chosen using the genuine complex square root of 1/4−λ. -/
theorem classify_sqrt (χ : DirichletCharacter ℂ q)
    (u : Domain (character χ) (norm_character χ)) (lam : ℝ)
    (he : laplacian (character χ) (norm_character χ) u = (lam : ℂ) • u.val)
    (i : RationalCuspAtlas.Orbits q) (hs : Singular χ (RationalCuspAtlas.matrix i))
    (n : ℤ) (hn : n ≠ 0) :
    ∃ C : ℂ, mode χ u.val (RationalCuspAtlas.matrix i) n =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => C*((Real.sqrt y:ℂ)*BesselK.K (Complex.sqrt (1/4-(lam:ℂ)))
        (2*Real.pi*|(n:ℝ)| * y))) :=
  classify χ u lam he i hs n hn _ (by exact Complex.cpow_nat_inv_pow _ (by norm_num : (2:ℕ) ≠ 0))

end DirichletWeylBound.OriginalBesselFourierModes
