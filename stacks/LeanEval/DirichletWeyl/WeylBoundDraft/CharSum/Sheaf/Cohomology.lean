module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.TraceFormula
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.DeligneFinite
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
public import StacksFrontier.AlgebraicGeometry.Scheme.ProjectiveGeneralLinearTwoDimension
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF (S3, S4): the cohomology groups `H^i_c(X'_k̄, ℱ_ρ)` and their Frobenius

* `finiteDim_cohH`: finite dimensionality (trace formula, part 1);
* `frobEquiv`: the Frobenius `F_i` as a linear automorphism (S4, `CanonicalFrobeniusIso`);
* `subsingleton_cohH_of_notMem`: `H^i_c = 0` outside `[0, 4]` (trace formula part 2 and
  `dim X' = 2`, sorried `topologicalKrullDim_arrangement`);
* `norm_le_of_isRoot_charpoly` (S3): Weil II weights from `HasDeligneConclusions`
  (`Kummer/DeligneFinite.lean`) via `LAdicSheaf.weightBound`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology

namespace DirichletWeylBound.CharSum.Sheaf

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]
  (ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ])
  (hρ : Continuous ρ)

/-- `H^i_c(X'_{k̄}, ℱ_ρ)`. -/
abbrev cohH (i : ℤ) : ModuleCat.{1} ℚ_[ℓ] :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology (xSite p) (xObj p) ℓ
    (arrangementStructure (ZMod p)) (xComp p) (AlgebraicClosure (ZMod p))
    (LAdicSheaf.representationSheaf (xSite p) (xObj p) (xBase p) ρ hρ) i

variable {ℓ ρ hρ}

/-- `H^i_c` is finite dimensional. -/
theorem finiteDim_cohH (hℓ : ℓ ≠ p) (i : ℤ) : FiniteDimensional ℚ_[ℓ] (cohH ℓ ρ hρ i) :=
  LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology (xSite p) ℓ
    (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ (xObj p) (arrangementStructure (ZMod p))
    (xComp p) _ i

/-- **(S4)** The Frobenius `F_i` on `H^i_c(X'_k̄, ℱ_ρ)` is a linear automorphism. -/
def frobEquiv (i : ℤ) : cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] cohH ℓ ρ hρ i :=
  (asIso (frobH ℓ ρ hρ i)).toLinearEquiv

theorem frobEquiv_coe (i : ℤ) :
    ((frobEquiv i : cohH ℓ ρ hρ i ≃ₗ[ℚ_[ℓ]] cohH ℓ ρ hρ i) : cohH ℓ ρ hρ i →ₗ[ℚ_[ℓ]] cohH ℓ ρ hρ i)
        =
      (frobH ℓ ρ hρ i).hom := rfl

variable (p) in
/-- `dim X' = 2`: the arrangement complement is an open subscheme of `𝔸²`; the Krull dimension of
`𝔽_p[r,w][1/Δ]` is that of `𝔽_p[r,w]`, namely `2`, since `Δ ≠ 0`
(`AlgebraicGeometry.ringKrullDim_localization_away_eq`). -/
theorem topologicalKrullDim_arrangement :
    topologicalKrullDim (arrangementScheme (ZMod p)) = 2 := by
  change topologicalKrullDim (PrimeSpectrum (arrangementRing (ZMod p))) = 2
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  rw [AlgebraicGeometry.ringKrullDim_localization_away_eq (ZMod p) (MvPolynomial (Fin 2) (ZMod p))
    (arrangementPoly_ne_zero (ZMod p))]
  simp

/-- `H^i_c(X'_k̄, ℱ_ρ) = 0` for `i ∉ [0, 4]`. -/
theorem subsingleton_cohH_of_notMem (hℓ : ℓ ≠ p) (i : ℤ) (hi : i ∉ Finset.Icc (0 : ℤ) 4) :
    Subsingleton (cohH ℓ ρ hρ i) := by
  by_contra hne
  rw [not_subsingleton_iff_nontrivial] at hne
  have hconn : ConnectedSpace (xObj p).obj :=
    inferInstanceAs (ConnectedSpace (arrangementScheme (ZMod p)))
  have := (LAdicSheaf.traceFormula (xSite p) (xObj p) ℓ (arrangementStructure (ZMod p)) (xComp p)
    (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ
    (LAdicSheaf.representationSheaf (xSite p) (xObj p) (xBase p) ρ hρ)).2.1 i hne
  obtain ⟨h0, d, hd, hid⟩ := this
  have h2 := topologicalKrullDim_arrangement p
  have hd2 : (d : ℕ) = 2 := by
    have : ((d : ℕ) : WithBot ℕ∞) = 2 := hd.symm.trans h2
    exact_mod_cast this
  subst hd2
  exact hi (Finset.mem_Icc.2 ⟨h0, by omega⟩)

/-- **(S3)** Weil II: the eigenvalues of `F_i` on `H^i_c(X'_k̄, ℱ_ρ)` (read along `ι`) have absolute
value `≤ p ^ (i/2)`, for `ρ` of finite image (`ρ(g)^{p-1} = 1`). -/
theorem norm_le_of_isRoot_charpoly (hℓ : ℓ ≠ p)
    (hpow : ∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (ι : ℚ_[ℓ] →+* ℂ) (i : ℤ) [FiniteDimensional ℚ_[ℓ] (cohH ℓ ρ hρ i)] (z : ℂ)
    (hz : (((frobH ℓ ρ hρ i).hom : Module.End ℚ_[ℓ] (cohH ℓ ρ hρ i)).charpoly.map ι).IsRoot z) :
    ‖z‖ ≤ (p : ℝ) ^ ((i : ℝ) / 2) := by
  have hconn : ConnectedSpace (xObj p).obj :=
    inferInstanceAs (ConnectedSpace (arrangementScheme (ZMod p)))
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hD : ∀ ι' : ℚ_[ℓ] →+* ℂ, HasDeligneConclusions
      (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p)) p ι' ρ :=
    fun ι' => hasDeligneConclusions_of_pow_eq_one _ p ι' (p - 1) hp1 ρ hρ hpow
  have hW := (LAdicSheaf.weightBound (xSite p) ℓ (AlgebraicClosure (ZMod p)) p 1 (card_zmod_eq p) hℓ
    (xObj p) (arrangementStructure (ZMod p)) (xComp p) (xBase p) ρ hρ hD).1 i ι
  obtain ⟨w, hwi, hw⟩ := hW z hz
  rw [hw.norm_eq, pow_one]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  · have : (w : ℝ) ≤ i := by exact_mod_cast hwi
    linarith

end DirichletWeylBound.CharSum.Sheaf
