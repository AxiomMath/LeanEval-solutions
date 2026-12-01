module

public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystem
public import LeanEval.Chowla.ChowlaDraft.Etale.KummerSheaf
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso
public import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Bridge
public import LeanEval.Chowla.ChowlaDraft.Etale.ModEllTransport
public import LeanEval.Chowla.ChowlaDraft.Etale.LocalModel.RationalSystemCompare

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# Properties of the `ℚ_ℓ`-cohomology of the `𝔽_q`-model of a Kummer sheaf

The four inputs of `exists_rationalCohomologySystem_kummer` for the cohomology
`RationalSystem.cohomology` and Frobenius `RationalSystem.frobenius`:
finite dimensionality, vanishing outside degree `n`, the dimension comparison with the mod-`ℓ`
cohomology, invertibility of Frobenius, the Lefschetz trace formula over finite extensions.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology AlgebraicGeometry

universe u

namespace ChowlaDraft
namespace LocalModel
namespace RationalSystem

attribute [local instance] HasDerivedCategory.standard

variable {Fq : Type u} [Field Fq] [Fintype Fq] {n : ℕ} (G₀ : MvPolynomial (Fin n) Fq)
  (hF : ringChar Fq ≠ 2) [ConnectedSpace (Spec (.of (PrincipalOpenRing Fq n G₀)))]
  (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar Fq) (kbar : Type u) [Field kbar] [Algebra Fq kbar]
  [IsAlgClosure Fq kbar]

include hℓ

/-- **(1)** The cohomology groups are finite dimensional (`LAdicSheaf.traceFormula`). -/
theorem finiteDimensional_cohomology (i : ℤ) :
    FiniteDimensional ℚ_[ℓ] (cohomology G₀ hF ℓ kbar i) := by
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  haveI : CharP kbar (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq kbar).injective _
  obtain ⟨q, -, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  exact (LAdicSheaf.traceFormula (site G₀) ((site G₀).obj _ (contains G₀)) ℓ
    (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀) kbar
    (ringChar Fq) q hcard hℓ _).1 i

/-- **(2)** Vanishing outside degree `n` from the vanishing of the mod-`ℓ` level-zero cohomology
(`LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level` and
`finrank_intervalCohomology_le_Hc`'s identification of level `0` with `Kummer.Hc`). -/
theorem subsingleton_cohomology (hk : ringChar kbar ≠ 2)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc kbar ℓ (MvPolynomial.map (algebraMap Fq kbar) G₀) hk i))
    (i : ℤ) (hi : i ≠ n) : Subsingleton (cohomology G₀ hF ℓ kbar i) := by
  classical
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : Fact (ringChar Fq).Prime := ⟨CharP.char_is_prime Fq (ringChar Fq)⟩
  haveI : CharP Fq (ringChar Fq) := ringChar.charP Fq
  haveI : CharP kbar (ringChar Fq) :=
    charP_of_injective_algebraMap (algebraMap Fq kbar).injective _
  haveI : Algebra.IsAlgebraic Fq kbar := IsAlgClosure.isAlgebraic
  obtain ⟨q, -, hcard⟩ := FiniteField.card Fq (ringChar Fq)
  haveI := compactSpace_etaleFundamentalGroup (Spec (.of (PrincipalOpenRing Fq n G₀))) (point G₀)
  have hρ := continuous_character G₀ hF ℓ
  have hz : Limits.IsZero (LAdicSheaf.levelZeroCompactCohomology (site G₀) ((site G₀).obj _ (contains G₀)) ℓ
      (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀) kbar
      (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
        (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) i) := by
    obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_levelZero_iso_kummerSheaf (site G₀)
      (contains G₀) (point G₀) ℓ (isUnit_two G₀ hF) (isUnit_G G₀)
    obtain ⟨e₂⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_kummerSheaf_iso_kummerSheafN (site G₀)
      (contains G₀) (point G₀) ℓ (algebraMap (MvPolynomial (Fin n) Fq) _ G₀)
    obtain ⟨e₃⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_levelZero_iso_HcN ℓ n G₀ kbar _ ⟨e₁ ≪≫ e₂⟩
      (principalOpenCompactification Fq n G₀) i
    haveI := hconc i hi
    refine (@ModuleCat.isZero_of_subsingleton _ _ _ ?_)
    exact (e₃.toLinearEquiv.toEquiv.subsingleton_congr).2 (by
      rw [zero_add, pow_one] at *
      exact hconc i hi)
  have hP := (fun m => isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
        (site G₀) ((site G₀).obj _ (contains G₀)) ℓ (point G₀) (integralModel (character G₀ hF ℓ) hρ)
        (continuous_integralModel _ hρ) (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
        (principalOpenCompactification Fq n G₀) kbar (ringChar Fq) q hcard hℓ m)
  have hE := (fun m => powExact_etaleLevel_representationLAdicSheaf (site G₀)
        ((site G₀).obj _ (contains G₀)) (point G₀)
        (integralModel (character G₀ hF ℓ) hρ) (continuous_integralModel _ hρ) m)
  have key := LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_isZero_level
    (site G₀) ((site G₀).obj _ (contains G₀)) ℓ
    (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀) kbar
    (ringChar Fq) q hcard _ hE hP i hz
  exact ModuleCat.subsingleton_of_isZero key

/-- **(3)** Reverse dimension bound: under concentration the perfect `ℤ_ℓ`-complex has torsion-free
cohomology only in degree `n`, so mod-`ℓ` and rational dimensions agree (the direction `≥` is
`finrank_rational_limit_le`/`finrank_intervalCohomology_le_Hc`).  Proof: the Euler characteristic
of the tower (`ChowlaDraft.finrank_levelCohomology_zero_le_finrank_rational_limit`,
`LAdicSheaf.finrank_levelZeroCompactCohomology_le_finrank_rational`), with the identification of
the level-zero cohomology with `Kummer.Hc` as in `finrank_intervalCohomology_le_Hc`. -/
theorem finrank_Hc_le_finrank_cohomology (hk : ringChar kbar ≠ 2)
    (hconc : ∀ i : ℤ, i ≠ n →
      Subsingleton (Kummer.Hc kbar ℓ (MvPolynomial.map (algebraMap Fq kbar) G₀) hk i)) :
    Module.finrank (ZMod ℓ) (Kummer.Hc kbar ℓ (MvPolynomial.map (algebraMap Fq kbar) G₀) hk n) ≤
      Module.finrank ℚ_[ℓ] (cohomology G₀ hF ℓ kbar n) := by
  classical
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI h2 : IsUnit (2 : PrincipalOpenRing Fq n G₀) := isUnit_two G₀ hF
  haveI hGu : IsUnit (algebraMap (MvPolynomial (Fin n) Fq) (PrincipalOpenRing Fq n G₀) G₀) :=
    isUnit_G G₀
  haveI := compactSpace_etaleFundamentalGroup (Spec (.of (PrincipalOpenRing Fq n G₀))) (point G₀)
  set ρ := character G₀ hF ℓ with hρdef
  have hρ := continuous_character G₀ hF ℓ
  set p := ringChar Fq with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime Fq p⟩
  haveI : CharP Fq p := ringChar.charP Fq
  obtain ⟨q, -, hcard⟩ := FiniteField.card Fq p
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap Fq kbar).injective p
  have hℓp : ℓ ≠ p := hℓ
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : Algebra.IsAlgebraic Fq kbar := IsAlgClosure.isAlgebraic
  have hX := contains G₀
  -- identification of the level-zero cohomology with `Kummer.Hc`
  have hiso : ∀ i : ℤ, Nonempty
      (LAdicSheaf.levelZeroCompactCohomology (site G₀) ((site G₀).obj _ hX) ℓ
        (specStructureMap Fq (PrincipalOpenRing Fq n G₀)) (principalOpenCompactification Fq n G₀)
        kbar (LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ hX) (point G₀)
          (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)) i ≅
        ChowlaAndTwinPrimeOverFqT.HcN (ℓ ^ (0 + 1))
          (MvPolynomial.map (algebraMap Fq kbar) G₀) i) := fun i => by
    obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_levelZero_iso_kummerSheaf (site G₀) hX
      (point G₀) ℓ h2 hGu
    obtain ⟨e₂⟩ := ChowlaAndTwinPrimeOverFqT.nonempty_kummerSheaf_iso_kummerSheafN (site G₀) hX
      (point G₀) ℓ (algebraMap (MvPolynomial (Fin n) Fq) _ G₀)
    exact ChowlaAndTwinPrimeOverFqT.nonempty_levelZero_iso_HcN ℓ n G₀ kbar _ ⟨e₁ ≪≫ e₂⟩
      (principalOpenCompactification Fq n G₀) i
  have hP := fun m => isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
      (site G₀) ((site G₀).obj _ hX) ℓ (point G₀) (integralModel ρ hρ)
      (continuous_integralModel ρ hρ) (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
      (principalOpenCompactification Fq n G₀) kbar p q hcard hℓp m
  have key := LAdicSheaf.finrank_levelZeroCompactCohomology_le_finrank_rational (site G₀)
    ((site G₀).obj _ hX) ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
    (principalOpenCompactification Fq n G₀) kbar p q hcard _
    (fun m => powExact_etaleLevel_representationLAdicSheaf (site G₀) ((site G₀).obj _ hX)
      (point G₀) (integralModel ρ hρ) (continuous_integralModel ρ hρ) m) hP n
    (fun i hi => by
      obtain ⟨e⟩ := hiso i
      haveI : Subsingleton (ChowlaAndTwinPrimeOverFqT.HcN (ℓ ^ (0 + 1))
          (MvPolynomial.map (algebraMap Fq kbar) G₀) i) := by
        have hsub : ∀ M : ℕ, M = ℓ → Subsingleton (ChowlaAndTwinPrimeOverFqT.HcN M
            (MvPolynomial.map (algebraMap Fq kbar) G₀) i) := by
          rintro M rfl
          exact hconc i hi
        exact hsub _ (by rw [zero_add, pow_one])
      exact e.toLinearEquiv.toEquiv.subsingleton)
  obtain ⟨e⟩ := hiso n
  refine le_trans (le_of_eq ?_) key
  exact (ChowlaAndTwinPrimeOverFqT.finrank_HcN_eq _ ℓ hk n (ℓ ^ (0 + 1))
    (by rw [zero_add, pow_one])).symm.trans (LinearEquiv.finrank_eq e.toLinearEquiv).symm

variable (p q : ℕ) [Fact p.Prime] [CharP Fq p] (hcard : Fintype.card Fq = p ^ q)

/-- **(4)** The geometric Frobenius is invertible on `H^i_c` (the canonical Frobenius isomorphism). -/
theorem isUnit_frobenius (i : ℤ) : IsUnit (frobenius G₀ hF ℓ kbar p q hcard i).hom := by
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap Fq kbar).injective p
  have : IsIso (frobenius G₀ hF ℓ kbar p q hcard i) :=
    LAdicSheaf.isIso_rationalGeometricCompactlySupportedFrobenius (site G₀)
      ((site G₀).obj _ (contains G₀)) ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
      (principalOpenCompactification Fq n G₀) kbar p q hcard _ i
  exact Module.End.isUnit_iff _ |>.2 (ConcreteCategory.bijective_of_isIso _)

/-- **(5)** Lefschetz trace formula over every finite extension `E/𝔽_q` of degree `d`
(`LAdicSheaf.finsum_trace_pow_eq_of_traceFormula`, `LAdicSheaf.traceFormula` over the extensions,
and the comparison of degree-one points of `U_{G₀} ×_{𝔽_q} E` with `E^n` as in `Betti.lean`). -/
theorem trace_frobenius_pow (E : Type u) [Field E] [Fintype E] [DecidableEq E] [Algebra Fq E]
    (d : ℕ) (hd : 1 ≤ d) (hdE : Module.finrank Fq E = d) :
    ∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) *
        LinearMap.trace ℚ_[ℓ] _ ((frobenius G₀ hF ℓ kbar p q hcard i).hom ^ d) =
      ((∑ v : Fin n → E,
        quadraticChar E (MvPolynomial.eval v (MvPolynomial.map (algebraMap Fq E) G₀)) : ℤ) :
          ℚ_[ℓ]) := by
  haveI : IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))) := inferInstance
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed Fq
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap Fq kbar).injective p
  haveI : IsNoetherian ((site G₀).obj _ (contains G₀)).1 :=
    inferInstanceAs (IsNoetherian (Spec (.of (PrincipalOpenRing Fq n G₀))))
  haveI : ∀ (m : ℕ) (T : (site G₀).Scheme),
      CategoryTheory.HasWeakSheafify (SmallEtale.topology (site G₀) T.obj T.property)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (m + 1)))) := fun _ _ => inferInstance
  have hd0 : d ≠ 0 := by omega
  let Fs : AlgebraicGeometry.SmallEtale.LAdicSheaf.{u, u + 1} (site G₀) ((site G₀).obj _ (contains G₀)) ℓ :=
    LAdicSheaf.representationSheaf (site G₀) ((site G₀).obj _ (contains G₀)) (point G₀)
      (character G₀ hF ℓ) (continuous_character G₀ hF ℓ)
  have key := LAdicSheaf.finsum_trace_pow_eq_of_traceFormula (site G₀)
    ((site G₀).obj _ (contains G₀)) ℓ (specStructureMap Fq (PrincipalOpenRing Fq n G₀))
    (principalOpenCompactification Fq n G₀) kbar p q hcard
    Fs ?_ d hd0

  · exact key.symm.trans (finsum_closedPoints_trace_eq_sum G₀ hF ℓ E d hdE)
  · intro k' _ _ _ _ _ _ _ _ q' hcard'
    have : Algebra.IsAlgebraic k' kbar := Algebra.IsAlgebraic.tower_top (K := Fq) k'
    have : IsAlgClosure k' kbar := ⟨inferInstance, inferInstance⟩
    have hℓp : ℓ ≠ p := by rwa [← ringChar.eq Fq p]
    exact (LAdicSheaf.traceFormula _ _ ℓ _ _ kbar p q' hcard' hℓp _).2.2

end RationalSystem
end LocalModel
end ChowlaDraft
