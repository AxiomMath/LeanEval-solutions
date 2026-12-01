module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Prop.R1.Ring
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.SmoothCI.Serre

set_option maxSynthPendingDepth 3

/-!
# Ascent of `(R₁)` along smooth ring maps

Let `A → T` be smooth and let `A` satisfy `(R₁)` (no Noetherian hypothesis on `A`).  For a prime `q`
of `T` of height `≤ 1` over `p`, going down for the flat map gives `ht p ≤ 1`, so `A_p` is a regular
local ring; `T_q` is a Noetherian flat local extension of `A_p` whose closed fibre is a localization
of the regular fibre ring `κ(p) ⊗ T` (smooth over a field), hence regular; Stacks 07NQ finishes.
The fibre identification follows `property_Rk_of_flat_of_fibre_of_base` (Stacks 033A) of StacksDraft.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS.Bertini.SmoothCI.R1

open scoped TensorProduct

/-- The extension of the maximal ideal of `R_p` to a ring `B` over it is the extension of `p`. -/
theorem map_maximalIdeal_atPrime_eq_map'
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] (p : Ideal R) [p.IsPrime]
    [Algebra (Localization.AtPrime p) B] [IsScalarTower R (Localization.AtPrime p) B] :
    (IsLocalRing.maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) B) = p.map (algebraMap R B) := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

/-- The closed fibre `T_q / p T_q` of a smooth algebra is a regular local ring. -/
theorem isRegularLocalRing_closedFibre_of_smooth (A T : Type*) [CommRing A] [CommRing T]
    [Algebra A T] [Algebra.Smooth A T] (q : Ideal T) [q.IsPrime] (p : Ideal A) [p.IsPrime]
    (hq : q.comap (algebraMap A T) = p) :
    IsRegularLocalRing
      ((Localization.AtPrime q) ⧸
        Ideal.map (algebraMap T (Localization.AtPrime q)) (Ideal.map (algebraMap A T) p)) := by
  classical
  have hq_mem : q ∈ p.primesOver T := ⟨‹_›, ⟨hq.symm⟩⟩
  set P : PrimeSpectrum (p.Fiber T) :=
    PrimeSpectrum.primesOverOrderIsoFiber A T p ⟨q, hq_mem⟩ with hP_def
  set e : (T ⊗[A] IsLocalRing.ResidueField (Localization.AtPrime p)) ≃ₐ[A] p.Fiber T :=
    Algebra.TensorProduct.comm A T (IsLocalRing.ResidueField (Localization.AtPrime p)) with he_def
  set q' : Ideal (T ⊗[A] IsLocalRing.ResidueField (Localization.AtPrime p)) :=
    P.asIdeal.comap e.toRingHom with hq'_def
  have hq'p : q'.IsPrime := Ideal.IsPrime.comap _
  have hrq : q'.comap (algebraMap T (T ⊗[A] IsLocalRing.ResidueField (Localization.AtPrime p)))
      = q := by
    have hP : P.asIdeal.comap (Algebra.TensorProduct.includeRight
        (R := A) (A := IsLocalRing.ResidueField (Localization.AtPrime p)) (B := T)) = q := by
      have hsymm : (PrimeSpectrum.primesOverOrderIsoFiber A T p).symm P = ⟨q, hq_mem⟩ :=
        (PrimeSpectrum.primesOverOrderIsoFiber A T p).symm_apply_apply ⟨q, hq_mem⟩
      have h1 := PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply_coe
        (R := A) (S := T) (p := p) P
      apply SetLike.ext'
      rw [Ideal.coe_comap, ← h1]
      exact congrArg (fun (x : p.primesOver T) => ((x : Ideal T) : Set T)) hsymm
    rw [hq'_def, Ideal.comap_comap]
    have hcomp : e.toRingHom.comp
          (algebraMap T (T ⊗[A] IsLocalRing.ResidueField (Localization.AtPrime p)))
        = (Algebra.TensorProduct.includeRight
            (R := A) (A := IsLocalRing.ResidueField (Localization.AtPrime p)) (B :=
                T)).toRingHom := by
      ext s; simp [he_def]
    rw [hcomp]
    exact hP
  have hiso := fibreAlgEquivAux₂ p q' q hrq
  -- the fibre ring is regular, being smooth over the field `κ(p)`
  have hreg : IsRegularRing (T ⊗[A] IsLocalRing.ResidueField (Localization.AtPrime p)) := by
    have : IsRegularRing (p.Fiber T) :=
      Algebra.isRegularRing_of_smooth p.ResidueField (p.Fiber T)
    exact IsRegularRing.of_ringEquiv e.toRingEquiv.symm
  have : IsRegularLocalRing (Localization.AtPrime q') :=
    IsRegularRing.isRegularLocalRing_localization q'
  exact this.of_ringEquiv hiso.toRingEquiv

/-- `(R₁)` ascends along smooth ring maps. -/
theorem hasPropertyRk_one_of_smooth (A T : Type*) [CommRing A] [CommRing T] [Algebra A T]
    [Algebra.Smooth A T] (hA : HasPropertyRk A 1) : HasPropertyRk T 1 := by
  intro q _ hq
  set p : Ideal A := q.comap (algebraMap A T) with hp
  have : p.IsPrime := inferInstance
  have : q.LiesOver p := ⟨rfl⟩
  haveI : Module.Flat A T := Algebra.Smooth.flat A T
  haveI : Algebra.HasGoingDown A T := Algebra.HasGoingDown.of_flat
  have hpq : p.height ≤ q.height := Ideal.height_le_height_of_liesOver_of_hasGoingDown p q
  have hRp : IsRegularLocalRing (Localization.AtPrime p) := hA p (hpq.trans hq)
  have hFib := isRegularLocalRing_closedFibre_of_smooth A T q p rfl
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  letI : Localization.AtPrime.IsLiesOverAlgebra p q := inferInstance
  have : IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q) := inferInstance
  haveI : Algebra.FiniteType A T := inferInstance
  have : Algebra.EssFiniteType A (Localization.AtPrime q) := inferInstance
  have : Algebra.EssFiniteType (Localization.AtPrime p) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp A (Localization.AtPrime p) (Localization.AtPrime q)
  have : IsNoetherianRing (Localization.AtPrime p) := inferInstance
  have : IsNoetherianRing (Localization.AtPrime q) :=
    Algebra.EssFiniteType.isNoetherianRing (Localization.AtPrime p) (Localization.AtPrime q)
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    inferInstance
  have : Module.Flat (Localization.AtPrime p) (Localization.AtPrime q) :=
    (Module.flat_iff_of_isLocalization (Localization.AtPrime p) p.primeCompl
      (Localization.AtPrime q)).2 inferInstance
  have hST2 : IsScalarTower A T (Localization.AtPrime q) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hidealeq :
      Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
        (IsLocalRing.maximalIdeal (Localization.AtPrime p))
      = Ideal.map (algebraMap T (Localization.AtPrime q)) (Ideal.map (algebraMap A T) p) := by
    rw [map_maximalIdeal_atPrime_eq_map', IsScalarTower.algebraMap_eq A T (Localization.AtPrime q),
      ← Ideal.map_map]
  rw [← hidealeq] at hFib
  exact isRegularLocalRing_of_flat_of_regular_closedFibre
    (Localization.AtPrime p) (Localization.AtPrime q) hRp hFib

end KLOS.Bertini.SmoothCI.R1

end
