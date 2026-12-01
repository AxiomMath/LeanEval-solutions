module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Assembly
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.Rep
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.FibreSheaf.RepBasePoint
public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.Kummer.DeligneFinite

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Leaf `L1.B-up`: the fibre `H¹_c` with its traces and the Weil II upper bound

For `x ∈ U_g(𝔽_{p^N})`: `H¹_c` of the fibre `𝔸¹ ∖ {0, 1, 1/x}` with the Kummer sheaf, of
dimension `2`, with the
traces of `F_c` and `F_c²` given by the fibre sums over `𝔽_{p^N}`, `𝔽_{p^{2N}}`, and
eigenvalues `≤ (p^N)^{1/2}`.
Consumer: `isPureWeightOne_of_hasFibreTraces` (FibreSheafPurity.lean).
-/

@[expose] public section

open Polynomial Module AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology
  AlgebraicGeometry.SmallEtale Stacks.Frobenius

namespace DirichletWeylBound.CharSum

section Linear

/-- Eigenvalue bounds pass to powers: if all complex roots of `charpoly f` have norm `≤ s`, those of
`charpoly (f ^ k)` have norm `≤ s ^ k` (`k ≥ 1`). -/
theorem norm_le_pow_of_isRoot_charpoly_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ι : K →+* ℂ) (f : End K V) {s : ℝ}
    (hf : ∀ w : ℂ, (f.charpoly.map ι).IsRoot w → ‖w‖ ≤ s) {k : ℕ} (hk : 1 ≤ k) (z : ℂ)
    (hz : ((f ^ k).charpoly.map ι).IsRoot z) : ‖z‖ ≤ s ^ k := by
  classical
  let b := Module.Free.chooseBasis K V
  set A := LinearMap.toMatrix b b f with hA
  have e1 : A.charpoly = f.charpoly := LinearMap.charpoly_toMatrix f b
  have e2 : (A ^ k).charpoly = (f ^ k).charpoly := by
    have e3 : LinearMap.toMatrix b b (f ^ k) = (LinearMap.toMatrix b b f) ^ k :=
      map_pow (LinearMap.toMatrixAlgEquiv b) f k
    rw [hA, ← e3]
    exact LinearMap.charpoly_toMatrix (f ^ k) b
  set B := A.map ι with hB
  have hBk : (B ^ k).charpoly = (f ^ k).charpoly.map ι := by
    rw [← e2, ← Matrix.charpoly_map, hB]
    exact congrArg Matrix.charpoly (map_pow ι.mapMatrix A k).symm
  have hBc : B.charpoly = f.charpoly.map ι := by rw [← e1, hB, Matrix.charpoly_map]
  have hz' : (B ^ k).charpoly.eval z = 0 := by
    rw [hBk]; exact hz
  rw [eval_charpoly_pow B (by omega) z] at hz'
  have hprod : (((Polynomial.X ^ k - Polynomial.C z : ℂ[X]).roots).map
      (fun r => B.charpoly.eval r)).prod = 0 := by
    rcases mul_eq_zero.1 hz' with h | h
    · exact absurd h (pow_ne_zero _ (pow_ne_zero _ (by norm_num)))
    · exact h
  obtain ⟨r, hr, hr0⟩ := Multiset.prod_eq_zero_iff.1 hprod |> fun h => by
    simpa using h
  have hrr : r ^ k = z := sub_eq_zero.1 hr.2
  have hroot : (f.charpoly.map ι).IsRoot r := by
    rw [← hBc]; exact hr0
  rw [← hrr, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf r hroot) k

end Linear

variable {p : ℕ} [Fact p.Prime] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **The compactly supported fibre cohomology with its Weil II bound** (leaf `L1.B-up`, for one
point):
a `2`-dimensional space `V_c = H¹_c(C°_k̄, 𝓛_r)` with Frobenius `F_c` whose complex eigenvalues have
`‖z‖ ≤ s` (`weightBound`, `s = q^{1/2}`).  No ordinary `H¹` is needed: the lower bound comes from
the
determinant (`FibreDet.lean`). -/
structure FibreH1cData (K : Type*) [Field K] (ι : K →+* ℂ) (s : ℝ) where
  Vc : Type
  [acVc : AddCommGroup Vc]
  [mVc : Module K Vc]
  [fdVc : FiniteDimensional K Vc]
  finrank_Vc : finrank K Vc = 2
  Fc : End K Vc
  weights_le : ∀ z : ℂ, (Fc.charpoly.map ι).IsRoot z → ‖z‖ ≤ s

attribute [instance] FibreH1cData.acVc FibreH1cData.mVc FibreH1cData.fdVc

section Fibre

attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize

variable (g : (ZMod p)[X]) [Fact (g ≠ 0)]
  (x₀ : GeometricPoint (fullFam p))
  (τ : EtaleFundamentalGroup (fullFam p) x₀ →* GL (Fin 1) ℚ_[ℓ]) (hτ : Continuous τ)
  (y : closedPoints (lineScheme p g))
  (hB : (fullSite p).Contains (((fullSite p).inclusion.map (famMor g)).fiber y.1))
  [IsNoetherian (((fullSite p).inclusion.map (famMor g)).fiber y.1)]
  [LocallyOfFiniteType (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)]
  [QuasiCompact (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)]
  [IsSeparated (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)]
  [Fintype ((lineScheme p g).residueField y.1)] (kbar : Type) [Field kbar]
  [Algebra ((lineScheme p g).residueField y.1) kbar]
  [IsAlgClosure ((lineScheme p g).residueField y.1) kbar]
  [CharP ((lineScheme p g).residueField y.1) p]
  (jw : CompactificationOf (Over.mk
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)))

/-- The Kummer sheaf restricted to the fibre over the closed point `y`. -/
noncomputable abbrev fibreKummerSheaf :=
  LAdicSheaf.inverseImage (ℓ := ℓ)
    (ObjectProperty.homMk (((fullSite p).inclusion.map (famMor g)).fiberι y.1) :
      (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber y.1) hB ⟶ famObj' g)
    (LAdicSheaf.inverseImage (ℓ := ℓ) (incMor g)
      (LAdicSheaf.representationSheaf (fullSite p) (fullObj p) x₀ τ hτ))

/-- `H¹_c` of the fibre over `y` with the Kummer sheaf. -/
noncomputable abbrev fibreH1c :=
  LAdicSheaf.rationalGeometricCompactlySupportedCohomology
    (k := (lineScheme p g).residueField y.1) (fullSite p)
    ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber y.1) hB) ℓ
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw kbar
    (fibreKummerSheaf ℓ g x₀ τ hτ y hB) ((1 : ℕ) : ℤ)

/-- The Frobenius of `κ(y)` on `H¹_c` of the fibre over `y`. -/
noncomputable abbrev fibreH1cFrob (hcard : Fintype.card ((lineScheme p g).residueField y.1) =
      p ^ residueDegree (lineHom p g) y.1) :
    Module.End ℚ_[ℓ] (fibreH1c ℓ g x₀ τ hτ y hB kbar jw) :=
  (LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
    (k := (lineScheme p g).residueField y.1) (fullSite p)
    ((fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber y.1) hB) ℓ
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw kbar p
    (residueDegree (lineHom p g) y.1) hcard (fibreKummerSheaf ℓ g x₀ τ hτ y hB)
    ((1 : ℕ) : ℤ)).hom

/-- `fibre_finrank_trace` with the closed point `y` generalised (so that it can be applied to points
of different `𝔽_{p^n}` lying over the same closed point). -/
theorem fibre_finrank_trace_of_eq (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ≠ 1)
    (hK : ∀ z : closedPoints (fullFam p),
        ι (((τ (geometricFrobeniusFamily (fullStr p) x₀ z) : GL (Fin 1) ℚ_[ℓ]) :
            Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0) =
          χ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal fullW)) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullW - 1))) *
          χ⁻¹ (Algebra.norm (ZMod p) (Ideal.Quotient.mk z.1.asIdeal (fullR * fullW - 1))))
    (hgeo : FibreGeometric ℓ (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)
      (((fullSite p).inclusion.map (famMor g)).fiberι y.1)
      ((fullSite p).inclusion.map (incMor g)) x₀ τ)
    {N : ℕ} (hN : 1 ≤ N) (x : LinePoint g N) (hy : lineClosed x = y)
    (hcard : Fintype.card ((lineScheme p g).residueField y.1) =
      p ^ residueDegree (lineHom p g) y.1) :
    Module.finrank ℚ_[ℓ] (fibreH1c ℓ g x₀ τ hτ y hB kbar jw) = 2 ∧
    haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
    ι (LinearMap.trace ℚ_[ℓ] (fibreH1c ℓ g x₀ τ hτ y hB kbar jw)
      (fibreH1cFrob ℓ g x₀ τ hτ y hB kbar jw hcard ^ (N / residueDegree (lineHom p g) y.1))) =
      - fibreSum (liftChar χ N) x.1 := by
  subst hy
  exact fibre_finrank_trace ℓ g ι χ hχ x₀ τ hτ hK hN x hgeo hB kbar hcard jw

/-- **Weil II for the fibre** (sorried:-W).  For the finite-order Kummer sheaf, the
complex
eigenvalues of the Frobenius of `κ(y)` on `H¹_c` of the fibre curve have `‖z‖ ≤ (p^m)^{1/2}`
(`LAdicSheaf.weightBound` for the curve over `κ(y)`, after identifying `f⁻¹ ℱ_τ` with a
representation
sheaf of `π₁` of the fibre up to
isogeny, `charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_isogeny`,
and `HasDeligneConclusions` for finite-order
rank-one `ρ`: `hasDeligneConclusions_of_pow_eq_one`). -/
theorem fibre_weight_bound (hℓ : ℓ ≠ p)
    (hpow : ∀ γ, ((τ γ : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1)
    (ι : ℚ_[ℓ] →+* ℂ) (hcard : Fintype.card ((lineScheme p g).residueField y.1) =
      p ^ residueDegree (lineHom p g) y.1)
    [FiniteDimensional ℚ_[ℓ] (fibreH1c ℓ g x₀ τ hτ y hB kbar jw)] (z : ℂ)
    (hz : ((fibreH1cFrob ℓ g x₀ τ hτ y hB kbar jw hcard).charpoly.map ι).IsRoot z) :
    ‖z‖ ≤ Real.sqrt ((p : ℝ) ^ residueDegree (lineHom p g) y.1) := by
  classical
  have hYc := fibre_connected_nonempty g y.1
  have : ConnectedSpace (famObj' g).1 := connectedSpace_spec_famRing (R := lineRing p g)
      (lineParam g)
  have : IsNoetherian (famObj' g).1 := inferInstanceAs (IsNoetherian (famScheme g))
  set Y := (fullSite p).obj (((fullSite p).inclusion.map (famMor g)).fiber y.1) hB with hY
  set ι₁ : Y ⟶ famObj' g := ObjectProperty.homMk
    (((fullSite p).inclusion.map (famMor g)).fiberι y.1) with hι₁
  set v : GeometricPoint Y.1 := Y.1.algClosedPoint hYc.toNonempty.some with hv
  obtain ⟨ρ, hρ, hval, φ, ψ, N, h₁, h₂⟩ :=
    Stacks.EtaleCohomology.exists_inverseImage_inverseImage_representationSheaf_isogeny
      (ℓ := ℓ) (B := fullSite p) (incMor g) ι₁ x₀ v τ hτ
  have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
  have hpow' : ∀ g' : EtaleFundamentalGroup Y.1 v,
      ((ρ g' : GL (Fin 1) ℚ_[ℓ]) : Matrix (Fin 1) (Fin 1) ℚ_[ℓ]) 0 0 ^ (p - 1) = 1 := fun g' => by
    obtain ⟨h, hh⟩ := hval g'
    rw [hh]; exact hpow h
  have hW := (LAdicSheaf.weightBound (k := (lineScheme p g).residueField y.1) (fullSite p) ℓ kbar p
      (residueDegree (lineHom p g) y.1) hcard
    hℓ Y (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw v ρ hρ
    (fun ι' => hasDeligneConclusions_of_pow_eq_one _ p ι' (p - 1) hp1 ρ hρ hpow')).1 1 ι
  have : FiniteDimensional ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology
      (k := (lineScheme p g).residueField y.1) (fullSite p) Y ℓ
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw kbar
      (LAdicSheaf.representationSheaf (fullSite p) Y v ρ hρ) ((1 : ℕ) : ℤ)) :=
    LAdicSheaf.finiteDimensional_rationalGeometricCompactlySupportedCohomology_of_isogeny
      (k := (lineScheme p g).residueField y.1) (fullSite p) Y ℓ
          (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw
      kbar φ ψ N h₁ h₂ ((1 : ℕ) : ℤ)
  have hchar := LAdicSheaf.charpoly_rationalGeometricCompactlySupportedFrobenius_eq_of_isogeny
    (k := (lineScheme p g).residueField y.1) (fullSite p) Y ℓ
        (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw kbar
    p (residueDegree (lineHom p g) y.1) hcard φ ψ N h₁ h₂ ((1 : ℕ) : ℤ)
  have hz' : (((LAdicSheaf.rationalGeometricCompactlySupportedFrobenius
      (k := (lineScheme p g).residueField y.1) (fullSite p) Y ℓ
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) jw kbar p
      (residueDegree (lineHom p g) y.1) hcard (LAdicSheaf.representationSheaf (fullSite p) Y v ρ hρ)
      ((1 : ℕ) : ℤ)).hom).charpoly.map ι).IsRoot z := by
    rw [hchar]; exact hz
  obtain ⟨w, hwi, hw⟩ := hW z hz'
  rw [hw.norm_eq, Real.sqrt_eq_rpow]
  push_cast
  refine Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ ?_) ?_
  · exact_mod_cast (Fact.out : p.Prime).one_lt.le
  · have : (w : ℝ) ≤ 1 := by exact_mod_cast hwi
    linarith

end Fibre

/-- **Leaf `L1.B-up` (fibre `H¹_c` with traces and Weil II).**  For `x ∈ U_g(𝔽_{p^N})` the space
`H¹_c` of the fibre `C°_x = 𝔸¹ ∖ {0, 1, 1/x}` with the Kummer sheaf of `χ(w) χ̄(w-1) χ̄(xw-1)` has
dimension `2`,
`Tr F_c = -I_{p^N}(x)`, `Tr F_c² = -I_{p^{2N}}(x')` (fibre trace formula over `𝔽_{p^N}`
and `𝔽_{p^{2N}}`, using
`H⁰_c = H²_c = 0`), and eigenvalues `‖z‖ ≤ (p^N)^{1/2}` (`weightBound`; the Kummer sheaf has finite
order). -/
theorem exists_fibreH1cData (ι : ℚ_[ℓ] →+* ℂ) [Fact (ℓ ≠ p)] (hdiv : p - 1 ∣ ℓ - 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1)
    (g : (ZMod p)[X]) [Fact (g ≠ 0)] {N : ℕ} (hN : 1 ≤ N) (x : LinePoint g N)
    (x' : LinePoint g (2 * N)) (φ : GaloisField p N →+* GaloisField p (2 * N)) (hφ : φ x.1 = x'.1) :
    ∃ D : FibreH1cData ℚ_[ℓ] ι (Real.sqrt ((p : ℝ) ^ N)),
      haveI : Fintype (GaloisField p N) := Fintype.ofFinite _
      haveI : Fintype (GaloisField p (2 * N)) := Fintype.ofFinite _
      ι (LinearMap.trace ℚ_[ℓ] D.Vc D.Fc) = - fibreSum (liftChar χ N) x.1 ∧
        ι (LinearMap.trace ℚ_[ℓ] D.Vc (D.Fc * D.Fc)) = - fibreSum (liftChar χ (2 * N)) x'.1 := by
  classical
  have hℓ : ℓ ≠ p := Fact.out
  obtain ⟨x₀, τ, hτ, hpow, hK, hG⟩ := exists_kummerSheaf ℓ ι hdiv χ hχ
  -- the closed point below `x` and `x'`
  let φa : GaloisField p N →ₐ[ZMod p] GaloisField p (2 * N) :=
    { φ with commutes' := fun r => congrFun (congrArg DFunLike.coe
        (RingHom.ext_zmod (φ.comp (algebraMap (ZMod p) (GaloisField p N)))
          (algebraMap (ZMod p) (GaloisField p (2 * N))))) r }
  have hev := lineEval_comp_eq x x' φa hφ
  have hker : RingHom.ker (lineEval x') = RingHom.ker (lineEval x) := by
    rw [hev]
    exact RingHom.ker_comp_of_injective _ φ.injective
  have hcl : lineClosed x' = lineClosed x := Subtype.ext (PrimeSpectrum.ext hker)
  set y := lineClosed x with hy
  have hyc : IsClosedImmersion ((lineScheme p g).fromSpecResidueField y.1) :=
    isClosed_singleton_iff_isClosedImmersion.mp y.2
  have h1 : (fullSite p).Contains (Spec (.of ((lineScheme p g).residueField y.1))) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      ((lineScheme p g).fromSpecResidueField y.1) (lineObj' g).property
  have hB : (fullSite p).Contains (((fullSite p).inclusion.map (famMor g)).fiber y.1) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) h1
  have : Finite ((lineScheme p g).residueField y.1) := finite_residueField (lineHom p g) y.1 y.2
  let : Fintype ((lineScheme p g).residueField y.1) := Fintype.ofFinite _
  have : CharP ((lineScheme p g).residueField y.1) p :=
    charP_of_injective_ringHom (fieldToResidue (lineHom p g) y.1).hom.injective p
  have hcard : Fintype.card ((lineScheme p g).residueField y.1) =
      p ^ residueDegree (lineHom p g) y.1 := by
    let : Algebra (ZMod p) ((lineScheme p g).residueField y.1) :=
      (fieldToResidue (lineHom p g) y.1).hom.toAlgebra
    have := Module.card_eq_pow_finrank (K := ZMod p) (V := (lineScheme p g).residueField y.1)
    rw [ZMod.card] at this
    convert this using 2
    rfl
  have : IsNoetherian (((fullSite p).inclusion.map (famMor g)).fiber y.1) := by
    have := LocallyOfFiniteType.isLocallyNoetherian
      (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)
    have : CompactSpace (((fullSite p).inclusion.map (famMor g)).fiber y.1) :=
      ⟨by
        simpa using (quasiCompact_iff
          (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)).mp inferInstance
          Set.univ isOpen_univ isCompact_univ⟩
    exact ⟨⟩
  have : IsSeparated (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1) :=
    inferInstanceAs (IsSeparated (Limits.pullback.snd ((fullSite p).inclusion.map (famMor g))
      ((lineScheme p g).fromSpecResidueField y.1)))
  let jw : CompactificationOf (Over.mk
    (((fullSite p).inclusion.map (famMor g)).fiberToSpecResidueField y.1)) :=
    Classical.choice IsCofiltered.nonempty
  let kbar := AlgebraicClosure ((lineScheme p g).residueField y.1)
  have hl := fibre_finrank_trace_of_eq ℓ g x₀ τ hτ y hB kbar jw ι χ hχ hK (hG g y.1) hN x rfl hcard
  have hl2 := fibre_finrank_trace_of_eq ℓ g x₀ τ hτ y hB kbar jw ι χ hχ hK (hG g y.1)
    (N := 2 * N) (by omega) x' hcl hcard
  have : Module.Finite ℚ_[ℓ] (fibreH1c ℓ g x₀ τ hτ y hB kbar jw) :=
    Module.finite_of_finrank_pos (R := ℚ_[ℓ]) (by rw [hl.1]; norm_num)
  -- `m ∣ N`
  set m := residueDegree (lineHom p g) y.1 with hm
  obtain ⟨c, hc⟩ : m ∣ N := residueDegree_linePt_dvd hN x
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : N = 0 := by rw [hc]; exact mul_eq_zero_of_left h c
      omega
    · exact h
  have hNm : N / m = c := by rw [hc]; exact Nat.mul_div_cancel_left c hmpos
  have h2Nm : 2 * N / m = 2 * c := by
    rw [hc, ← mul_assoc, mul_comm 2 m, mul_assoc]; exact Nat.mul_div_cancel_left _ hmpos
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · exfalso; rw [h, mul_zero] at hc; omega
    · exact h
  set V := fibreH1c ℓ g x₀ τ hτ y hB kbar jw
  set F := fibreH1cFrob ℓ g x₀ τ hτ y hB kbar jw hcard
  rw [hNm] at hl
  rw [h2Nm] at hl2
  let e : V ≃ₗ[ℚ_[ℓ]] (Fin 2 → ℚ_[ℓ]) := (Module.finBasisOfFinrankEq ℚ_[ℓ] V hl.1).equivFun
  have hmul : ∀ f g' : Module.End ℚ_[ℓ] V, e.conj (f * g') = e.conj f * e.conj g' := by
    intro f g'
    ext v
    simp [LinearEquiv.conj_apply]
  refine ⟨⟨Fin 2 → ℚ_[ℓ], by simp, e.conj (F ^ c), ?_⟩, ?_, ?_⟩
  · intro z hz
    rw [LinearEquiv.charpoly_conj] at hz
    have := norm_le_pow_of_isRoot_charpoly_pow ι F (s := Real.sqrt ((p : ℝ) ^ m))
      (fun w hw => fibre_weight_bound ℓ g x₀ τ hτ y hB kbar jw hℓ hpow ι hcard w hw) hc1 z hz
    refine this.trans (le_of_eq ?_)
    have hsq : ∀ a : ℝ, 0 ≤ a → ∀ c : ℕ, Real.sqrt a ^ c = Real.sqrt (a ^ c) := by
      intro a ha c
      induction c with
      | zero => simp
      | succ n ih => rw [pow_succ, ih, pow_succ, Real.sqrt_mul (pow_nonneg ha n)]
    rw [hsq _ (by positivity), ← pow_mul, ← hc]
  · change ι (LinearMap.trace ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) (e.conj (F ^ c))) = _
    rw [LinearMap.trace_conj']
    exact hl.2
  · change ι (LinearMap.trace ℚ_[ℓ] (Fin 2 → ℚ_[ℓ]) (e.conj (F ^ c) * e.conj (F ^ c))) = _
    rw [← hmul, LinearMap.trace_conj', ← pow_add, ← two_mul]
    exact hl2.2

end DirichletWeylBound.CharSum
