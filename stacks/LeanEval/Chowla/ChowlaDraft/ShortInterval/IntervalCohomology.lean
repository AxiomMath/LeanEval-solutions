
import Mathlib
import LeanEval.Chowla.ChowlaDraft.ShortInterval.NormPolynomial
import LeanEval.Chowla.ChowlaDraft.Etale.AffineInstances
import LeanEval.Chowla.ChowlaDraft.Etale.QuadraticCover
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIIWeightBound
import LeanEval.Chowla.ChowlaDraft.Etale.MainEstimate.Transport

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-!
# The cohomology of the interval scheme (Sawin–Shusterman, Theorem 2.1, node N1)

For a finite field `F` of odd characteristic, `E`, `a`, `t` as in `exists_betti_bound`, put
`G = intervalNormPoly E a t` and `X = Spec F[v₀,…,v_{t-1}][1/G]`.  The quadratic (Kummer double
cover) character `ρ_G` of `π₁(X)` defines a rank-one `ℓ`-adic sheaf `L_G`.  We state the
dimension bound `h^i_c(X_{k̄}, L_G) ≤ 2 binom(m-1, t)` for `i ∈ {t, t+1}` and `= 0` otherwise.
Proved from the bridge `finrank_intervalCohomology_le_Hc` and the geometric estimate
`LocalModel.hc_pencilNorm_bounds` (node N1 of `BLUEPRINT-SS21.md`, `BLUEPRINT-N1.md`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial Stacks.EtaleCohomology

universe u

namespace ChowlaAndTwinPrimeOverFqT

attribute [local instance] HasDerivedCategory.standard

/-- **Node N1**: the compactly supported `ℓ`-adic cohomology `H^i_c(X_{k̄}, L_G)` of the interval scheme
`X = {G ≠ 0} ⊆ 𝔸ᵗ` with coefficients in the quadratic character sheaf of `G = intervalNormPoly E a t`
vanishes outside degrees `t, t+1` and has dimension `≤ 2 binom(m-1, t)` there. -/
theorem finrank_intervalCohomology_le {F : Type u} [Field F] [Fintype F] (hF : ringChar F ≠ 2)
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
      if i = t then 2 * (E.natDegree - 1).choose t
        else if i = (t : ℤ) + 1 then 2 * (E.natDegree - 1).choose t else 0 := by
  classical
  haveI : IsAlgClosed kbar := IsAlgClosure.isAlgClosed F
  have hchar : ringChar F = ringChar kbar := Algebra.ringChar_eq F kbar
  have hk : ringChar kbar ≠ 2 := hchar ▸ hF
  refine (finrank_intervalCohomology_le_Hc hF hE hs hE1 a t ht hG0 B ℓ hℓ hℓ2 kbar hk hX x j
    i).trans ?_
  rw [map_intervalNormPoly_eq_fibrePoly hE hs a t kbar]
  have hsep : (E.map (algebraMap F kbar)).Separable :=
    ((PerfectField.separable_iff_squarefree).2 hs).map
  have hnd : (E.map (algebraMap F kbar)).roots.Nodup := Polynomial.nodup_roots hsep
  have hcard : Multiset.card (E.map (algebraMap F kbar)).roots = E.natDegree := by
    rw [← (IsAlgClosed.splits (E.map (algebraMap F kbar))).natDegree_eq_card_roots,
      hE.natDegree_map]
  have hℓK : IsUnit (ℓ : kbar) := by
    refine IsUnit.mk0 _ fun h0 => hℓ ?_
    have hdvd : ringChar kbar ∣ ℓ := (ringChar.spec kbar ℓ).1 h0
    rw [← hchar] at hdvd
    exact (((Fact.out : ℓ.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left
      CharP.ringChar_ne_one).symm
  have := ChowlaDraft.LocalModel.hc_pencilNorm_bounds (ℓ := ℓ) F hℓ2 hℓK hk hnd
    (a.map (algebraMap F kbar)) (t := t) (by rw [hcard]; exact ht) i
  rwa [hcard] at this

end ChowlaAndTwinPrimeOverFqT
