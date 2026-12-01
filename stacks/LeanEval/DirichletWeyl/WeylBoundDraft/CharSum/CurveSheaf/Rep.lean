module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.CurveSheaf.Setup
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Prime
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.ProductRep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.Frobenius

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Curve Kummer sheaf: the rank-one representation `ρ_cs` of `π₁(C°_x, w̄)`

Curve transposition of `Sheaf/Representation.lean`, over the base field `k = 𝔽_{p^N}`:
the Kummer characters `φ_i : π₁ → kˣ` of the units `w, w-1, x w - 1` (Kummer torsors of order
`q - 1`, `q = p^N`) composed with the lifts of `cs_i⁻¹ ∘ Nm_{k/𝔽_p}`.
The Frobenius value at a closed point `y` is `∏ cs_i(Nm_{κ(y)/𝔽_p} u_i(y))`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.Frobenius

namespace DirichletWeylBound.CharSum.Curve

variable {p : ℕ} [Fact p.Prime] {N : ℕ} [NeZero N]

/-- The Frobenius value of the Kummer triple at a closed point `y`: `∏_i cs_i(Nm_{κ(y)/𝔽_p}
u_i(y))`. -/
def frobValue (x : GaloisField p N) (cs : Fin 3 → MulChar (ZMod p) ℂ)
    (y : closedPoints (curveScheme x)) : ℂ :=
  ∏ i, cs i (Algebra.norm (ZMod p)
    (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt x i)))

open DirichletWeylBound.CharSum in
/-- **The rank-one representation of `π₁(C°_x)` attached to a triple of characters**:
continuous, with Frobenius values `frobValue x cs y` (read through `ι`). -/
theorem exists_kummerRep (x : GaloisField p N) (ℓ : ℕ) [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)
    (hdiv : p - 1 ∣ ℓ - 1) (cs : Fin 3 → MulChar (ZMod p) ℂ) :
    ∃ ρ : EtaleFundamentalGroup (curveScheme x) (curveBase x) →* GL (Fin 1) ℚ_[ℓ],
      Continuous ρ ∧
      ∀ y : closedPoints (curveScheme x),
        ι (((ρ (geometricFrobeniusFamily (curveHom x) (curveBase x) y) :
          GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) = frobValue x cs y := by
  classical
  letI : Fintype (GaloisField p N) := Fintype.ofFinite _
  letI : TopologicalSpace (GaloisField p N) := ⊥
  haveI : DiscreteTopology (GaloisField p N) := ⟨rfl⟩
  let u : Fin 3 → (curveRing x)ˣ := fun i => (isUnit_unitElt x i).unit
  let φ : Fin 3 → (EtaleFundamentalGroup (curveScheme x) (curveBase x) →* (GaloisField p N)ˣ) :=
    fun i => Kummer.character (GaloisField p N) (u i) (curveBase x)
      (Kummer.nonempty_fiber (GaloisField p N) (u i) (curveBase x)).some
  let χ : Fin 3 → ((GaloisField p N)ˣ →* ℚ_[ℓ]ˣ) := fun i =>
    (DirichletChar.adicLiftUnits ι hdiv (cs i)⁻¹).comp
      (Units.map (Algebra.norm (ZMod p) : GaloisField p N →* ZMod p))
  refine ⟨productRep φ χ, ?_, ?_⟩
  · exact continuous_productRep φ χ (fun i => Kummer.continuous_character _ _ _ _)
  · intro y
    haveI := finite_residueField (curveHom x) y.1 y.2
    set t := (nonempty_finiteEtaleFiberFunctorIso _ (geometricPointAt _ y.1) (curveBase x)).some
    have hF : geometricFrobeniusFamily (curveHom x) (curveBase x) y =
        (frobeniusDataOfPath (curveBase x) y t).element⁻¹ := rfl
    have hi : ∀ i, ι ((χ i (φ i (frobeniusDataOfPath (curveBase x) y t).element⁻¹) : ℚ_[ℓ])) =
        cs i (Algebra.norm (ZMod p)
          (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt x i))) := by
      intro i
      have hmax : (PrimeSpectrum.asIdeal y.1).IsMaximal :=
        PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.1 y.2
      letI : Field (curveRing x ⧸ PrimeSpectrum.asIdeal y.1) :=
        Ideal.Quotient.field (PrimeSpectrum.asIdeal y.1)
      have hn : ((Units.map (Algebra.norm (ZMod p) : GaloisField p N →* ZMod p)
          (Kummer.normUnit (GaloisField p N) (u i) y.1) : (ZMod p)ˣ) : ZMod p) =
          Algebra.norm (ZMod p)
            (Ideal.Quotient.mk (PrimeSpectrum.asIdeal y.1) (unitElt x i)) := by
        rw [Units.coe_map]
        show Algebra.norm (ZMod p) ((Kummer.normUnit (GaloisField p N) (u i) y.1 : _) :
          GaloisField p N) = _
        rw [Kummer.coe_normUnit, ← Kummer.norm_quotient_eq_norm_residueRingHom]
        exact Algebra.norm_norm (S := GaloisField p N)
      rw [Kummer.character_frobenius_inv]
      show ι (DirichletChar.adicLiftUnits ι hdiv (cs i)⁻¹ _ : ℚ_[ℓ]) = _
      rw [DirichletChar.ι_adicLiftUnits, map_inv, ← hn]
      rw [MulChar.inv_apply', Units.val_inv_eq_inv_val, inv_inv]
    rw [hF, productRep_apply_val]
    rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq, map_prod]
    exact Finset.prod_congr rfl fun i _ => hi i

end DirichletWeylBound.CharSum.Curve
