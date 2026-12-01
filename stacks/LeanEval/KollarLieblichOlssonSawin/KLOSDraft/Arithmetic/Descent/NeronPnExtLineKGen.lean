module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NeronPnExtLineKBase

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The generic fibre of `g : U₀,K ⟶ Spec K[x₁,…,xₙ]` is nonempty
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KLOS.Neron Stacks.SheafOfModules KLOS.Ji
  KLOS.Descent

universe u

namespace KLOS.Descent.PnExt

variable {k : Type u} [Field k] (K : Type u) [Field K] [Algebra k K] (n : ℕ) {U : Scheme.{u}}
  (j : U ⟶ Pn k (n + 1))

omit [Algebra k K] in
theorem specGen_eq_bot (R : Type u) [CommRing R] [IsDomain R]
    (p : PrimeSpectrum (FractionRing R)) :
    (specGen R).base p = (⊥ : PrimeSpectrum R) := by
  have hp : p.asIdeal = ⊥ := by
    have := p.isPrime
    exact Ideal.eq_bot_of_prime (K := FractionRing R) p.asIdeal
  apply PrimeSpectrum.ext
  change (PrimeSpectrum.comap (algebraMap R (FractionRing R)) p).asIdeal = ⊥
  rw [PrimeSpectrum.comap_asIdeal, hp, ← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective R _)

theorem specRR_bot : (specRR K n).base (⊥ : PrimeSpectrum (MvPolynomial (Fin n) K)) =
    (⊥ : PrimeSpectrum (MvPolynomial (Fin n) k)) := by
  apply PrimeSpectrum.ext
  change (PrimeSpectrum.comap (MvPolynomial.map (algebraMap k K))
    (⊥ : PrimeSpectrum (MvPolynomial (Fin n) K))).asIdeal = ⊥
  simp only [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.asIdeal_bot]
  rw [← RingHom.ker_eq_comap_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (MvPolynomial.map_injective _ (algebraMap k K).injective)

/-- A point of `U₀` over the generic point of `Spec k[x₁,…,xₙ]` (for `U ≠ ∅`). -/
theorem exists_point_generic (hj : IsOpenImmersion j) [Nonempty U] :
    ∃ w : (gU0 k n j : Scheme.{u}),
      ((gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)).base w) =
        (specGen (MvPolynomial (Fin n) k)).base
          (Classical.arbitrary (Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) k))))) := by
  haveI := nonempty_gU0 k n j (U := U)
  haveI : IsOpenImmersion (gj0 k n j) := inferInstance
  obtain ⟨z⟩ := nonempty_pullback_specFK (MvPolynomial (Fin n) k) (gj0 k n j)
  refine ⟨pullback.fst (gj0 k n j) (specFK (MvPolynomial (Fin n) k)) z, ?_⟩
  have h1 := congrArg (fun φ => φ.base z)
    (pullback.condition (f := gj0 k n j) (g := specFK (MvPolynomial (Fin n) k)))
  have h2 := congrArg (fun φ => φ.base
    ((pullback.snd (gj0 k n j) (specFK (MvPolynomial (Fin n) k))).base z))
    (isPullback_specFK (MvPolynomial (Fin n) k)).w
  have hc := (congrArg (fun x => (specPr (MvPolynomial (Fin n) k)).base x) h1).trans h2
  refine hc.trans ?_
  exact (specGen_eq_bot _ _).trans (specGen_eq_bot _ _).symm

theorem nonempty_gK (hj : IsOpenImmersion j) [Nonempty U] :
    Nonempty (pullback (gK K n j hj) (specGen (MvPolynomial (Fin n) K)) : Scheme.{u}) := by
  obtain ⟨w, hw⟩ := exists_point_generic n j hj
  let s' : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin n) K))) :=
    Classical.arbitrary _
  have hθ : (gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)).base w =
      (specRR K n).base ((specGen (MvPolynomial (Fin n) K)).base s') := by
    exact hw.trans ((specGen_eq_bot _ _).trans ((specRR_bot K n).symm.trans
      (congrArg (specRR K n).base (specGen_eq_bot _ s').symm)))
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := gj0 k n j ≫ specPr (MvPolynomial (Fin n) k)) (g := specRR K n) w _ hθ
  let y := ((isPullback_gK K n j hj).isoPullback).inv z
  have hy1 : gK K n j hj y = (specGen (MvPolynomial (Fin n) K)).base s' := by
    have := congrArg (fun φ => φ.base z) (IsPullback.isoPullback_inv_snd (isPullback_gK K n j hj))
    exact this.trans hz2
  obtain ⟨q, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := gK K n j hj) (g := specGen (MvPolynomial (Fin n) K)) y s' hy1
  exact ⟨q⟩

end KLOS.Descent.PnExt

end
