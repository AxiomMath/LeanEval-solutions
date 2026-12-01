module

public import StacksFrontier.RingTheory.Etale.GenericFiniteEtale
public import StacksFrontier.Algebra.Category.Ring.Epi.GenericFlatness
public import Mathlib.Algebra.Azumaya.Basic
public import Mathlib.RingTheory.Smooth.Fiber

set_option maxSynthPendingDepth 3

/-!
# Generic finite étaleness for a finite extension of domains (glue for `exists_affine_finite_etale`)

Adapted from `Stacks.GenericFiniteEtale.exists_finite_etale_localization` (stacks-project,
`StacksDraft/RingTheory/Etale/GenericFiniteEtale.lean`): the Dedekind hypothesis is replaced by
generic freeness (`exists_ne_zero_isFinitePresentationFreeAway`), and the conclusion holds for
*all* nonzero multiples of the element.
-/

@[expose] public noncomputable section

universe u

namespace KLOS

namespace Split

open Algebra

variable {R B : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [CharZero R] [CommRing B]
  [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B]

/-- **Generic finite étaleness** for a finite extension of domains in characteristic zero. -/
theorem exists_finite_etale_away :
    ∃ g : R, g ≠ 0 ∧ ∀ h : R, g ∣ h → h ≠ 0 →
      Module.Finite (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h) ∧
      Algebra.Etale (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h) := by
  classical
  haveI : Algebra.IsAlgebraic R B := Algebra.IsIntegral.isAlgebraic
  haveI : Algebra.FiniteType R B := inferInstance
  let K := FractionRing R
  let L := FractionRing B
  have hinj : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R B L]
    exact (IsFractionRing.injective B L).comp (FaithfulSMul.algebraMap_injective R B)
  letI : Algebra K L := (IsFractionRing.lift hinj).toAlgebra
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun x => by
    show algebraMap R L x = IsFractionRing.lift hinj (algebraMap R K x)
    rw [IsFractionRing.lift_algebraMap]
  haveI : IsScalarTower R B L := inferInstance
  haveI : Algebra.IsAlgebraic K L := ⟨fun x => by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) x
    have hint : ∀ c : B, IsAlgebraic K (algebraMap B L c) := fun c =>
      ((((Algebra.IsIntegral.isIntegral (R := R) c)).map (IsScalarTower.toAlgHom R B L)).tower_top
        (A := K)).isAlgebraic
    have hb0 : algebraMap B L b ≠ 0 := by
      intro h
      exact nonZeroDivisors.ne_zero hb ((IsFractionRing.injective B L) (by simpa using h))
    have h1 : algebraMap B L a ∈ algebraicClosure K L := mem_algebraicClosure_iff.2 (hint a)
    have h2 : algebraMap B L b ∈ algebraicClosure K L := mem_algebraicClosure_iff.2 (hint b)
    exact mem_algebraicClosure_iff.1 ((algebraicClosure K L).div_mem h1 h2)⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  haveI : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨f, hf0, hfu⟩ := Stacks.GenericFiniteEtale.exists_formallyUnramified_away
    (R := R) (B := B) K L
  obtain ⟨r, hr0, hfr⟩ := Stacks.GenericFiniteEtale.exists_dvd_algebraMap (R := R) hf0
  obtain ⟨s, hs0, hfree⟩ := Algebra.exists_ne_zero_isFinitePresentationFreeAway (R := R) (S := B)
    (M := B)
  refine ⟨r * s, mul_ne_zero hr0 hs0, fun h hdvd hh0 => ?_⟩
  have hrh : r ∣ h := (dvd_mul_right r s).trans hdvd
  have hsh : s ∣ h := (dvd_mul_left s r).trans hdvd
  have hfreeh := hfree.of_dvd hsh
  obtain ⟨hfp, -, hfreeB, -⟩ := hfreeh
  have hfin : Module.Finite (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h) :=
    Module.Finite.of_isLocalization R B (Submonoid.powers h)
  refine ⟨hfin, ?_⟩
  set c := algebraMap R B h
  have hpow : Algebra.algebraMapSubmonoid B (Submonoid.powers h) = Submonoid.powers c :=
    Submonoid.map_powers _ _
  have hloc : IsLocalization (Submonoid.powers c) (Stacks.GenericFiniteEtale.Loc B h) := by
    rw [← hpow]
    infer_instance
  have hUc : FormallyUnramified R (Localization.Away c) := by
    rw [← basicOpen_subset_unramifiedLocus_iff]
    refine subset_trans ?_ (basicOpen_subset_unramifiedLocus_iff.2 hfu)
    intro p hp hpf
    exact hp (Ideal.mem_of_dvd _ (hfr.trans (map_dvd _ hrh)) hpf)
  have : FormallyUnramified R (Stacks.GenericFiniteEtale.Loc B h) := FormallyUnramified.of_equiv
    ((IsLocalization.algEquiv (Submonoid.powers c) (Localization.Away c)
      (Stacks.GenericFiniteEtale.Loc B h)).restrictScalars R)
  have : FormallyUnramified (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h) :=
    FormallyUnramified.of_restrictScalars R _ _
  have : Module.Flat (Localization.Away h) (Stacks.GenericFiniteEtale.Loc B h) :=
    Module.Flat.of_free
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Split

end KLOS

end
