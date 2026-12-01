module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Sheaf.Setup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.LiftedSum
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.ProductRep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Frobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-SHEAF (S1): the rank-one `ℓ`-adic representation `ρ_cs` of `π₁(X'_{k̄})`

For a tuple `cs : Fin 5 → MulChar (ZMod p) ℂ` and an embedding `ι : ℚ_[ℓ] →+* ℂ` (with `p - 1 ∣ ℓ -
1`), the continuous character `ρ_cs : π₁(X', x̄) →* GL₁(ℚ_[ℓ])` of the Kummer sheaf
`L_{cs} = ⊗_i L_{cs_i}(u_i)`, `u = (r, 1-r, w, w-1, rw-1)`.  Its value at the geometric Frobenius of
every closed point `y` is `∏_i cs_i(Nm_{k(y)/𝔽_p} u_i(y))`.

**Route** (BLUEPRINT-CS.md K1, K2): K1 = `CharSum/Kummer/Torsor.lean` (Kummer character
`φ_f : π₁ → 𝔽_p^×` of a unit `f` with Frobenius value `f(y)`, tasks//); K2 =
`CharSum/Kummer/ProductRep.lean` (`productRep`, finite image); the lift of the `ℂ`-valued characters
is
`DirichletChar.adicLiftUnits`.  Convention: the geometric Frobenius has Kummer character `f(y)⁻¹`,
so one composes with the inverse characters `(cs i)⁻¹` (the lift of `cs⁻¹` is the inverse of the
lift).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.Frobenius

namespace DirichletWeylBound.CharSum.Sheaf

variable (p : ℕ) [Fact p.Prime]

/-- The five units `r, 1-r, w, w-1, rw-1` of the coordinate ring of `X'`. -/
def unitElt (i : Fin 5) : arrangementRing (ZMod p) :=
  algebraMap (MvPolynomial (Fin 2) (ZMod p)) _
    (![MvPolynomial.X 0, 1 - MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 1 - 1,
      MvPolynomial.X 0 * MvPolynomial.X 1 - 1] i)

variable {p}

theorem isUnit_unitElt (i : Fin 5) : IsUnit (unitElt p i) := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))
      (arrangementPoly (ZMod p))) := IsLocalization.Away.algebraMap_isUnit _
  have key : ∀ q : MvPolynomial (Fin 2) (ZMod p), ∀ r, arrangementPoly (ZMod p) = q * r →
      IsUnit (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p)) q) := by
    intro q r h
    rw [congrArg (algebraMap (MvPolynomial (Fin 2) (ZMod p)) (arrangementRing (ZMod p))) h,
      map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  open MvPolynomial in
  fin_cases i
  · refine key (X 0) ((X 0 - 1) * X 1 * (X 1 - 1) * (X 0 * X 1 - 1)) ?_
    simp only [arrangementPoly]; ring
  · have := key (X 0 - 1) (X 0 * X 1 * (X 1 - 1) * (X 0 * X 1 - 1))
      (by simp only [arrangementPoly]; ring)
    have h2 := this.neg
    rw [← map_neg] at h2
    simpa [unitElt] using h2
  · exact key (X 1) (X 0 * (X 0 - 1) * (X 1 - 1) * (X 0 * X 1 - 1))
      (by simp only [arrangementPoly]; ring)
  · exact key (X 1 - 1) (X 0 * (X 0 - 1) * X 1 * (X 0 * X 1 - 1))
      (by simp only [arrangementPoly]; ring)
  · exact key (X 0 * X 1 - 1) (X 0 * (X 0 - 1) * X 1 * (X 1 - 1))
      (by simp only [arrangementPoly]; ring)

/-- The Frobenius value of the Kummer tuple at a closed point `y`: `∏_i cs_i(Nm_{k(y)/𝔽_p} u_i(y))`,
`Nm` the norm of `A/𝔪_y` over `𝔽_p`. -/
def frobValue (cs : Fin 5 → MulChar (ZMod p) ℂ) (y : closedPoints (arrangementScheme (ZMod p))) : ℂ
    :=
  ∏ i, cs i (Algebra.norm (ZMod p)
    (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt p i)))

/-- **(S1)** The rank-one representation of `π₁(X', x̄)` attached to a tuple of characters:
continuous,
`(p-1)`-torsion valued, with Frobenius values `frobValue cs y` at every closed point `y` (read
through `ι`).
See the module docstring for the route via K1, K2. -/
theorem exists_kummerRep (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) (hdiv : p - 1 ∣ ℓ - 1)
    (cs : Fin 5 → MulChar (ZMod p) ℂ) :
    ∃ ρ : EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* GL (Fin 1) ℚ_[ℓ],
      Continuous ρ ∧
      (∀ g, ((ρ g : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1) ∧
      ∀ y : closedPoints (arrangementScheme (ZMod p)),
        ι (((ρ (geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y) :
          GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) = frobValue cs y := by
  classical
  let u : Fin 5 → (arrangementRing (ZMod p))ˣ := fun i => (isUnit_unitElt i).unit
  let φ : Fin 5 → (EtaleFundamentalGroup (arrangementScheme (ZMod p)) (xBase p) →* (ZMod p)ˣ) :=
    fun i => Kummer.character (ZMod p) (u i) (xBase p)
      (Kummer.nonempty_fiber (ZMod p) (u i) (xBase p)).some
  let χ : Fin 5 → ((ZMod p)ˣ →* ℚ_[ℓ]ˣ) := fun i => DirichletChar.adicLiftUnits ι hdiv (cs i)⁻¹
  refine ⟨productRep φ χ, ?_, ?_, ?_⟩
  · exact continuous_productRep φ χ (fun i => Kummer.continuous_character _ _ _ _)
  · intro g
    have h := productRep_pow_eq_one φ χ g
    rw [ZMod.card] at h
    have h2 := congrArg (fun m : GL (Fin 1) ℚ_[ℓ] => (m : Matrix (Fin 1) (Fin 1) ℚ_[ℓ])) h
    simp only [Units.val_pow_eq_pow_val, Units.val_one, productRep_apply_val] at h2
    rw [← map_pow] at h2
    have h3 := congrFun (congrFun h2 0) 0
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h3
    rw [productRep_apply_val, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
    exact h3

  · intro y
    haveI := finite_residueField (arrangementStructure (ZMod p)) y.1 y.2
    set t := (nonempty_finiteEtaleFiberFunctorIso _ (geometricPointAt _ y.1) (xBase p)).some
    have hF : geometricFrobeniusFamily (arrangementStructure (ZMod p)) (xBase p) y =
        (frobeniusDataOfPath (xBase p) y t).element⁻¹ := rfl
    have hi : ∀ i, ι ((χ i (φ i (frobeniusDataOfPath (xBase p) y t).element⁻¹) : ℚ_[ℓ])) =
        cs i (Algebra.norm (ZMod p)
          (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt p i))) := by
      intro i
      have hn : ((Kummer.normUnit (ZMod p) (u i) y.1 : (ZMod p)ˣ) : ZMod p) =
          Algebra.norm (ZMod p)
            (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt p i)) := by
        rw [Kummer.coe_normUnit, ← Kummer.norm_quotient_eq_norm_residueRingHom]
        rfl
      rw [Kummer.character_frobenius_inv]
      show ι (DirichletChar.adicLiftUnits ι hdiv (cs i)⁻¹ _ : ℚ_[ℓ]) = _
      rw [DirichletChar.ι_adicLiftUnits, ← hn]
      rw [MulChar.inv_apply', Units.val_inv_eq_inv_val, inv_inv]
    rw [hF, productRep_apply_val]
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_prod]
    exact Finset.prod_congr rfl fun i _ => hi i

end DirichletWeylBound.CharSum.Sheaf
