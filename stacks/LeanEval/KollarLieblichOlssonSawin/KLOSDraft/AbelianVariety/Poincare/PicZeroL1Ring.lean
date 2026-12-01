module

public import StacksFrontier.AlgebraicGeometry.Perfect.CohomologyAndBaseChangeVanishing
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import StacksFrontier.Homology.Perfect.BaseChangeVanishingAbove

set_option maxSynthPendingDepth 3

/-!
# L1, step 2a: cohomology and base change over an affine Noetherian base, in library language

A coherent module flat over `Spec A` on a proper `A`-scheme with no cohomology in any degree on
the fibre at each closed point has no cohomology at all.  No geometry of abelian varieties.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace KLOS.AV

open Stacks.AlgebraicGeometry.ProperFlatGlobalSections

attribute [local instance 10000] HasDerivedCategory.standard

section Aux

variable {A : Type u} [CommRing A] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of A))
  {I : Type u} [Fintype I] [LinearOrder I] (U : I → Z.Opens) (hU : (⊤ : Z.Opens) = ⨆ i, U i)
  (F : Z.Modules) [F.IsQuasicoherent]

/-- **The derived fibre of the Čech model at `p` vanishes in every degree** when the fibre has no
cohomology in any degree (degree-`0` complement of `finrank_derivedFibreHomology_eq_zero`). -/
theorem isZero_derivedFibreHomology_of_vanishing [IsSeparated f]
    (hUaff : ∀ i, IsAffineOpen (U i)) (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (p : Ideal A) [p.IsPrime] {Xp : Scheme.{u}} {fp : Xp ⟶ Spec (.of p.ResidueField)}
    {gp : Xp ⟶ Z}
    (hsq : IsPullback gp fp f (Spec.map (CommRingCat.ofHom (algebraMap A p.ResidueField))))
    (hvan : ∀ i : ℕ, Subsingleton
      (((moduleGlobalSections Xp).rightDerived i).obj ((Scheme.Modules.pullback gp).obj F)))
    (j : ℤ) :
    IsZero (StacksDraft.Perfect.derivedFibreHomology.{u, u} p
      (DerivedCategory.Q.obj (baseAlternatingCechComplex f U hU F)) j) := by
  have : ((Scheme.Modules.pullback gp).obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback gp F
  let K' := baseAlternatingCechComplex fp (fun i => gp ⁻¹ᵁ U i) (top_eq_iSup_preimage gp U hU)
    ((Scheme.Modules.pullback gp).obj F)
  have hK' : IsZero (K'.homology j) := by
    rcases lt_or_ge j 0 with hneg | hnn
    · exact ShortComplex.isZero_homology_of_isZero_X₂ (K'.sc j)
        (CochainComplex.isZero_of_isStrictlyGE K' 0 j hneg)
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, (Int.toNat_of_nonneg hnn).symm⟩
      refine IsZero.of_iso ?_ (homologyBaseAlternatingCechComplexIso fp _
        (top_eq_iSup_preimage gp U hU) _
        (iInf_preimage_isAffineOpen (algebraMap A p.ResidueField) hsq U hUaff) m)
      exact @ModuleCat.isZero_of_subsingleton _ _ _ (hvan m)
  have := ModuleCat.subsingleton_of_isZero (hK'.of_iso ((DerivedCategory.homologyFunctor _ j).mapIso
      (totalDerivedExtensionScalarsModelIso f U hU F (algebraMap A p.ResidueField) hUaff hflat) ≪≫
    (DerivedCategory.homologyFunctorFactors _ j).app _ ≪≫
    (HomologicalComplex.homologyFunctor _ _ j).mapIso
      (baseAlternatingCechComplexBaseChangeIso (algebraMap A p.ResidueField) hsq F U hU hUaff)))
  exact ModuleCat.isZero_of_subsingleton _

end Aux

/-- **S-A (perfect complexes with vanishing derived fibres at all closed points vanish).**
`A` Noetherian, `f : Z ⟶ Spec A` proper, `F` coherent and flat over `A`.  If for every maximal
ideal `𝔪` the fibre `Z_𝔪` has no cohomology of `F` in any degree (including degree `0`), then
`Hⁿ(Z, F) = 0` for all `n`. -/
theorem isZero_rightDerived_of_closed_fibres {A : Type u} [CommRing A] [IsNoetherianRing A]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of A)) [IsProper f] (F : Z.Modules) [F.IsQuasicoherent]
    [F.IsCoherent] (hflat : IsFlatOver f.toLRSHom.toShHom F)
    (hvan : ∀ (m : Ideal A) [m.IsMaximal] {Zp : Scheme.{u}} {fp : Zp ⟶ Spec (.of m.ResidueField)}
      {gp : Zp ⟶ Z}
      (_ : IsPullback gp fp f (Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField)))) (i : ℕ),
      Subsingleton
        (((moduleGlobalSections Zp).rightDerived i).obj ((Scheme.Modules.pullback gp).obj F)))
    (n : ℕ) :
    IsZero (((moduleGlobalSections Z).rightDerived n).obj F) := by
  classical
  haveI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsSeparated (terminal.from Z) := by
    rw [show terminal.from Z = f ≫ terminal.from (Spec (.of A)) from Subsingleton.elim _ _]
    infer_instance
  let C := Stacks.CechKunneth.finiteAffineCover Z
  letI : LinearOrder C.I :=
    LinearOrder.lift' (Fintype.equivFin C.I) (Fintype.equivFin C.I).injective
  have haff : ∀ (r : ℕ) (s : Fin (r + 1) → C.I), IsAffineOpen (⨅ k, C.U (s k)) :=
    fun r s => C.isAffineOpen_inter Z s
  set K := DerivedCategory.Q.obj (baseAlternatingCechComplex f C.U C.iSup_eq F) with hKdef
  have hperf := isPerfect_Q_baseAlternatingCechComplex f C.U C.iSup_eq F C.isAffineOpen haff hflat
  have hK := StacksDraft.Perfect.isPseudoCoherent_of_isPerfect K hperf
  have hloc : ∀ m : Ideal A, m.IsMaximal → ∃ g : A, g ∉ m ∧ ∀ i : ℤ, -1 < i →
      Subsingleton (LocalizedModule (Submonoid.powers g)
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) := by
    intro m hm
    haveI := hm.isPrime
    exact StacksDraft.Perfect.exists_away_forall_subsingleton_localizedModule_of_fibreCohomologyVanishes
      m K hK (-1) fun i _ =>
      (StacksDraft.Perfect.fibreCohomologyVanishes_iff_isZero_homology m K hK i).2
        (isZero_derivedFibreHomology_of_vanishing f C.U C.iSup_eq F C.isAffineOpen hflat m
          (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap A m.ResidueField))))
          (hvan m (IsPullback.of_hasPullback f _)) i)
  have hH : ∀ i : ℕ, Subsingleton
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K) := by
    intro i
    refine ⟨fun x y => ?_⟩
    suffices h : ∀ z : (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K, z = 0 by
      rw [h x, h y]
    intro z
    by_contra hz
    have hne : (Submodule.span A {z}).annihilator ≠ ⊤ := by
      intro h
      apply hz
      have h1 : (1 : A) ∈ (Submodule.span A {z}).annihilator := by rw [h]; trivial
      simpa using Submodule.mem_annihilator_span_singleton z 1 |>.1 h1
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨g, hg, hloc'⟩ := hloc m hm
    have hsub := hloc' i (by omega)
    obtain ⟨r, ⟨k, rfl⟩, hr⟩ := (LocalizedModule.subsingleton_iff.1 hsub) z
    have : g ^ k ∈ m := hle ((Submodule.mem_annihilator_span_singleton z _).2 hr)
    exact hg (hm.isPrime.mem_of_pow_mem k this)
  have hiso := homologyBaseAlternatingCechComplexIso f C.U C.iSup_eq F haff n
  have h0 : IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (n : ℤ)).obj K) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ (hH n)
  have h1 : IsZero ((baseAlternatingCechComplex f C.U C.iSup_eq F).homology (n : ℤ)) :=
    h0.of_iso (((DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) (n : ℤ)).app _).symm)
  have h2 := h1.of_iso hiso.symm
  have h3' := ModuleCat.subsingleton_of_isZero h2
  have h3 : Subsingleton (((moduleGlobalSections Z).rightDerived n).obj F) :=
    ⟨fun a b => h3'.elim a b⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ h3

end KLOS.AV

end
