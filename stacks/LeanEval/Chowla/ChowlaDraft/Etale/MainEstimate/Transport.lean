
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Geometric
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Bridge
import LeanEval.Chowla.ChowlaDraft.ShortInterval.RootEvaluation
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
import LeanEval.Chowla.ChowlaDraft.Etale.ModEllTransport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# From the geometric mod-`ℓ` estimate to `ℓ`-adic cohomology over `F_q` (node N1-transport)

Two inputs for `ChowlaAndTwinPrimeOverFqT.finrank_intervalCohomology_le`:

* `map_intervalNormPoly_eq_fibrePoly`: over an algebraic closure `k̄` of `F`, the interval norm
  form `G_E(a + h)` becomes the product `∏_{α} (a(α) + h(α))` over the roots of `E`, i.e. the special
  fibre `fibrePoly (pencilNorm αs a t) 0` of the local-model pencil;
* `finrank_intervalCohomology_le_Hc` (bridge BR + T1): the `ℚ_ℓ`-dimension of
  `H^i_c(X_{k̄}, L_{ρ_G})` is at most the `ℤ/ℓ`-dimension of `H^i_c(U_{G_{k̄}}, L)` of the
  quadratic Kummer sheaf of the base-changed polynomial.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard

/-- Over an algebraically closed extension `k̄` of `F`, `G_E = intervalNormPoly E a t` becomes the
product of the affine-linear forms `a(α) + ∑_j α^j h_j` over the roots `α` of `E`, which is the
fibre at `c = 0` of the pencil norm `LocalModel.pencilNorm`.
Proof: `MvPolynomial.map` commutes with `det` (`RingHom.map_det`), so the left side is
`intervalNormPoly (E.map _) (a.map _) t`; then `intervalNormPoly_eq_prod` over `k̄` and unfold
`fibrePoly`, `pencilNorm`, `linForm` (the `c`-term is `α^t · 0`). -/
theorem map_intervalNormPoly_eq_fibrePoly {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    {E : F[X]} (hE : E.Monic) (hs : Squarefree E) (a : F[X]) (t : ℕ)
    (kbar : Type u) [Field kbar] [Algebra F kbar] [IsAlgClosure F kbar] [DecidableEq kbar] :
    MvPolynomial.map (algebraMap F kbar) (intervalNormPoly E a t) =
      ChowlaDraft.LocalModel.fibrePoly
        (ChowlaDraft.LocalModel.pencilNorm (E.map (algebraMap F kbar)).roots
          (a.map (algebraMap F kbar)) t) 0 := by
  have hEm : (E.map (algebraMap F kbar)).Monic := hE.map _
  have hsep : (E.map (algebraMap F kbar)).Separable :=
    ((PerfectField.separable_iff_squarefree.mpr hs).map)
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed F
  rw [map_intervalNormPoly hE,
    intervalNormPoly_eq_prod hEm hsep.squarefree (IsAlgClosed.splits _)]
  have hnd := Polynomial.nodup_roots hsep
  unfold ChowlaDraft.LocalModel.pencilNorm ChowlaDraft.LocalModel.fibrePoly
  rw [map_multiset_prod, Multiset.map_map, Finset.prod, Multiset.toFinset_val, hnd.dedup]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp [ChowlaDraft.LocalModel.linForm, Fin.sum_univ_castSucc]

/-- **Bridge (BR + T1).** The `ℚ_ℓ`-dimension of `H^i_c(X_{k̄}, L_{ρ_G})` (the `ℓ`-adic sheaf of the
quadratic cover character of `G = intervalNormPoly E a t` on `X = Spec F[v][1/G]`) is at most the
`ℤ/ℓ`-dimension of `H^i_c(U_{G_{k̄}}, L)` for the quadratic Kummer sheaf of `G_{k̄}` over `k̄`.

Route: `LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le` (ModEllTransport.lean;
needs flatness of the levels and perfectness of `RΓ_c`, available for `representationSheaf` —
grep Weil/Stacks for `IsPerfect` of `compactSupportFrobeniusCohomology`) bounds by the level-zero
`H^i_c(X_{k̄}, F₀)`; `KummerSheafBridge.nonempty_levelZero_iso_kummerSheaf` identifies `F₀` with the
Kummer sheaf of `G`; its inverse image to `X_{k̄} = U_{G_{k̄}}` is the Kummer sheaf of `G_{k̄}`
(`nonempty_inverseImage_kummerSheaf_iso`); compactification independence of `H_c`
(`KummerSheafTransport.HcIsoOfCompactification`) identifies the result with `Kummer.Hc`. -/
theorem finrank_intervalCohomology_le_Hc {F : Type u} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2)
    {E : F[X]} (hE : E.Monic) (hs : Squarefree E) (hE1 : 0 < E.natDegree) (a : F[X]) (t : ℕ)
    (ht : t ≤ E.natDegree)
    (hG0 : intervalNormPoly E a t ≠ 0)
    (B : BigEtaleSite.{u}) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar F) (hℓ2 : ℓ ≠ 2)
    [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
      ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))
        (SmallEtale.topology B S.1 S.property)
        (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
    [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
      HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
        (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
      (ModuleCat.{u + 1} (ZMod (ℓ ^ (n + 1))))]
    (kbar : Type u) [Field kbar] [Algebra F kbar] [IsAlgClosure F kbar]
    (hk : ringChar kbar ≠ 2)
    (hX : B.Contains (Spec (.of (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)))))
    (x : GeometricPoint (Spec (.of (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)))))
    (j : CompactificationOf (Over.mk (ChowlaDraft.specStructureMap F
      (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t))))) (i : ℤ) :
    haveI := ChowlaDraft.PrincipalOpenRing.connectedSpace hG0
    haveI : IsNoetherian (Spec (.of (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)))) :=
      inferInstance
    haveI h2 : IsUnit (2 : ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)) :=
      ChowlaDraft.QuadraticCover.isUnit_two_of_ringChar hF
    haveI hGu : IsUnit (algebraMap (MvPolynomial (Fin t) F)
        (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)) (intervalNormPoly E a t)) :=
      IsLocalization.Away.algebraMap_isUnit _
    Module.finrank ℚ_[ℓ] (LAdicSheaf.rationalGeometricCompactlySupportedCohomology B
        (B.obj _ hX) ℓ (ChowlaDraft.specStructureMap F
          (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t))) j kbar
        (LAdicSheaf.representationSheaf B (B.obj _ hX) x
          (ChowlaDraft.QuadraticCover.quadraticCoverCharacter h2 hGu x ℓ)
          (ChowlaDraft.QuadraticCover.continuous_quadraticCoverCharacter h2 hGu x ℓ)) i) ≤
      Module.finrank (ZMod ℓ) (ChowlaDraft.Kummer.Hc kbar ℓ
        (MvPolynomial.map (algebraMap F kbar) (intervalNormPoly E a t)) hk i) := by
  classical
  haveI := ChowlaDraft.PrincipalOpenRing.connectedSpace hG0
  haveI : IsNoetherian (Spec (.of (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)))) :=
    inferInstance
  haveI h2 : IsUnit (2 : ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)) :=
    ChowlaDraft.QuadraticCover.isUnit_two_of_ringChar hF
  haveI hGu : IsUnit (algebraMap (MvPolynomial (Fin t) F)
      (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)) (intervalNormPoly E a t)) :=
    IsLocalization.Away.algebraMap_isUnit _
  haveI := compactSpace_etaleFundamentalGroup (Spec (.of
    (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t)))) x
  set ρ := ChowlaDraft.QuadraticCover.quadraticCoverCharacter h2 hGu x ℓ with hρdef
  have hρ := ChowlaDraft.QuadraticCover.continuous_quadraticCoverCharacter h2 hGu x ℓ
  set p := ringChar F with hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI : CharP F p := ringChar.charP F
  obtain ⟨q, -, hcard⟩ := FiniteField.card F p
  haveI : CharP kbar p := charP_of_injective_algebraMap (algebraMap F kbar).injective p
  have hℓp : ℓ ≠ p := hℓ
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed F
  haveI : Algebra.IsAlgebraic F kbar := IsAlgClosure.isAlgebraic
  refine le_trans (ChowlaDraft.LAdicSheaf.finrank_rationalGeometricCompactlySupportedCohomology_le
    B (B.obj _ hX) ℓ (ChowlaDraft.specStructureMap F
      (ChowlaDraft.PrincipalOpenRing F t (intervalNormPoly E a t))) j kbar p q hcard _
    (fun n => powExact_etaleLevel_representationLAdicSheaf B (B.obj _ hX) x
      (integralModel ρ hρ) (continuous_integralModel ρ hρ) n)
    (fun n => isPerfect_compactSupportFrobeniusCohomology_levelComplex_representationLAdicSheaf
      B (B.obj _ hX) ℓ x (integralModel ρ hρ) (continuous_integralModel ρ hρ) _ j kbar p q hcard
      hℓp n) i) ?_
  obtain ⟨e₁⟩ := ChowlaDraft.KummerBridge.nonempty_levelZero_iso_kummerSheaf B hX x ℓ h2 hGu
  obtain ⟨e₂⟩ := nonempty_kummerSheaf_iso_kummerSheafN B hX x ℓ (algebraMap (MvPolynomial (Fin t) F) _ (intervalNormPoly E a t))
  obtain ⟨e₃⟩ := nonempty_levelZero_iso_HcN ℓ t (intervalNormPoly E a t) kbar _ ⟨e₁ ≪≫ e₂⟩ j i
  refine le_of_eq ((LinearEquiv.finrank_eq e₃.toLinearEquiv).trans ?_)
  exact finrank_HcN_eq _ ℓ hk i (ℓ ^ (0 + 1)) (by rw [zero_add, pow_one])

end ChowlaAndTwinPrimeOverFqT
