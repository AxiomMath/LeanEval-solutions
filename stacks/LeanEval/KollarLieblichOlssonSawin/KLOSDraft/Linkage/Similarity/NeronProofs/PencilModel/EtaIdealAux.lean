module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Fiber

set_option maxSynthPendingDepth 3

/-!
# Radical ideal sheaves and fibres: generic lemmas for `EtaIdeal`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace KLOS.Lsim

variable {X Y Z : Scheme.{u}}

/-- The kernel of a quasi-compact morphism from a reduced scheme is a radical ideal sheaf. -/
theorem ker_radical (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    f.ker.radical = f.ker := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  simp only [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  refine le_antisymm (fun x hx => ?_) Ideal.le_radical
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker] at hn ⊢
  have : (f.app U.1).hom x ^ n = 0 := by rw [← map_pow]; exact hn
  exact IsNilpotent.eq_zero ⟨n, this⟩

/-- The kernel of `Spec κ(p) ⟶ Y` at a closed point is the vanishing ideal of `{p}`. -/
theorem ker_fromSpecResidueField (p : Y) (hpc : IsClosed ({p} : Set Y)) :
    (Y.fromSpecResidueField p).ker = Scheme.IdealSheafData.vanishingIdeal ⟨{p}, hpc⟩ := by
  haveI : IsClosedImmersion (Y.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hpc
  have hsupp : (Y.fromSpecResidueField p).ker.support = ⟨{p}, hpc⟩ := by
    ext1
    rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hpc.closure_eq]
    rfl
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, ker_radical]

/-- The pullback of the kernel of a closed immersion with reduced fibre product is radical. -/
theorem comap_ker_radical_of_isReduced_pullback (f : X ⟶ Y) (i : Z ⟶ Y) [IsClosedImmersion i]
    [IsReduced (pullback f i)] : (i.ker.comap f).radical = i.ker.comap f := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion i f]
  exact ker_radical _

/-- The fibre of a closed immersion over a point of its image is reduced (it is `Spec κ(p)`). -/
theorem isReduced_pullback_closedImmersion_residue {C : Scheme.{u}} (ι : C ⟶ Y)
    [IsClosedImmersion ι] (p : Y) (c : C) (hc : ι c = p) :
    IsReduced (pullback ι (Y.fromSpecResidueField p)) := by
  haveI : IsClosedImmersion (pullback.snd ι (Y.fromSpecResidueField p)) := inferInstance
  haveI : Surjective (pullback.snd ι (Y.fromSpecResidueField p)) := by
    have hp : p ∈ Set.range (Y.fromSpecResidueField p) := by
      rw [Scheme.range_fromSpecResidueField]; rfl
    obtain ⟨y0, hy0⟩ := hp
    obtain ⟨t, ht⟩ := Scheme.Pullback.exists_preimage_pullback c y0 (hc.trans hy0.symm)
    refine ⟨fun y => ?_⟩
    have : y = y0 := by
      haveI : Subsingleton (PrimeSpectrum (Y.residueField p)) := inferInstance
      exact Subsingleton.elim (α := PrimeSpectrum (Y.residueField p)) y y0
    subst this
    exact ⟨t, ht.2⟩
  haveI := isIso_of_isClosedImmersion_of_surjective (pullback.snd ι (Y.fromSpecResidueField p))
  exact isReduced_of_isOpenImmersion (pullback.snd ι (Y.fromSpecResidueField p))

/-- The affine line over `Y` pulled back to the residue field at `p` is reduced. -/
theorem isReduced_pullback_line (p : Y) :
    IsReduced (pullback (𝔸(PUnit.{u+1}; Y) ↘ Y) (Y.fromSpecResidueField p)) := by
  haveI : IsReduced 𝔸(PUnit.{u+1}; Spec (Y.residueField p)) := inferInstance
  exact isReduced_of_isOpenImmersion
    (AffineSpace.isPullback_map (n := PUnit.{u+1}) (Y.fromSpecResidueField p)).isoPullback.inv

/-- The pullback of a radical ideal sheaf along an open immersion is radical. -/
theorem comap_radical_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (I : Y.IdealSheafData)
    (h : I.radical = I) : (I.comap f).radical = I.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    ← Ideal.comap_radical, ← Scheme.IdealSheafData.radical_ideal, h]

/-- If a closed immersion `i'` factors through a closed immersion `j`, the pullback along `j` of
the kernel of `i'` is radical as soon as the source of `i'` is reduced. -/
theorem comap_ker_radical_of_factors {G A B : Scheme.{u}} (j : G ⟶ A) [IsClosedImmersion j]
    (i' : B ⟶ A) [IsClosedImmersion i'] [IsReduced B] (h : B ⟶ G) (hh : h ≫ j = i') :
    (i'.ker.comap j).radical = i'.ker.comap j := by
  haveI : IsIso (pullback.snd j i') := by
    have hc : h ≫ j = 𝟙 B ≫ i' := by rw [hh, Category.id_comp]
    refine ⟨pullback.lift h (𝟙 B) hc, ?_, pullback.lift_snd _ _ _⟩
    refine pullback.hom_ext ?_ (by rw [Category.assoc, pullback.lift_snd, Category.comp_id,
      Category.id_comp])
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    refine (cancel_mono j).1 ?_
    rw [Category.assoc, hh, pullback.condition]
  haveI : IsReduced (pullback j i') := isReduced_of_isOpenImmersion (pullback.snd j i')
  exact comap_ker_radical_of_isReduced_pullback _ _

/-- A radical ideal sheaf is the vanishing ideal of its support. -/
theorem vanishingIdeal_eq_of_radical (I : Y.IdealSheafData) (Zc : Closeds Y)
    (hrad : I.radical = I) (hsupp : I.support = Zc) :
    Scheme.IdealSheafData.vanishingIdeal Zc = I := by
  rw [← hsupp, Scheme.IdealSheafData.vanishingIdeal_support, hrad]

/-- The support of the kernel of `Spec κ(p) ⟶ Y` at a closed point is `{p}`. -/
theorem support_ker_fromSpecResidueField (p : Y) (hpc : IsClosed ({p} : Set Y)) :
    ((Y.fromSpecResidueField p).ker.support : Set Y) = {p} := by
  haveI : IsClosedImmersion (Y.fromSpecResidueField p) :=
    isClosed_singleton_iff_isClosedImmersion.mp hpc
  rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hpc.closure_eq]

end KLOS.Lsim

end
