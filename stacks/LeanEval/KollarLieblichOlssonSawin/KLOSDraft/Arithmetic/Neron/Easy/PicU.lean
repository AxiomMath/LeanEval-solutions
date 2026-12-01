module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Easy.TGeom
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.PicardQuotient
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.ClosedPoints
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.Complement
public import StacksFrontier.AlgebraicGeometry.ProjectiveLine.HomogeneousPrimes

set_option maxSynthPendingDepth 3

/-!
# `Pic U` is torsion for a proper open `U ⊊ ℙ¹_k` (helper for N1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace KLOS.Neron

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

/-- A proper open `U ⊊ ℙ¹_k` misses a closed point `V₊(f)` for a homogeneous irreducible form `f`
of positive degree, i.e. lies in `D₊(f)`. -/
theorem exists_irreducible_basicOpen_ge {U : Scheme.{u}} (j : U ⟶ P1 k) [IsOpenImmersion j]
    [Nonempty U] (hj : ¬ Function.Surjective j) :
    ∃ (d : ℕ) (f : MvPolynomial (Fin 2) k) (hf : f.IsHomogeneous d) (_ : Irreducible f),
      0 < d ∧ Set.range j.base ⊆ (Proj.basicOpen (Stacks.ProjectiveLine.grading k) f : Set (P1 k)) := by
  obtain ⟨q, hq⟩ : ∃ q : P1 k, q ∉ Set.range j.base := by
    by_contra hcon
    push Not at hcon
    exact hj fun q => hcon q
  have hqne : q.asHomogeneousIdeal.toIdeal ≠ ⊥ := by
    intro hbot
    apply hq
    obtain ⟨w, hw⟩ : (Set.range j.base).Nonempty := Set.range_nonempty _
    have hopen : IsOpen (Set.range j.base) := j.isOpenEmbedding.isOpen_range
    obtain ⟨_, ⟨g, rfl⟩, hwg, hgsub⟩ := (ProjectiveSpectrum.isTopologicalBasis_basic_opens
      (Stacks.ProjectiveLine.grading k)).exists_subset_of_mem_open hw hopen
    refine hgsub ?_
    have hwg' : g ∉ w.asHomogeneousIdeal := hwg
    show g ∉ q.asHomogeneousIdeal
    intro hgq
    apply hwg'
    have h0 : g = 0 := by
      have : g ∈ q.asHomogeneousIdeal.toIdeal := hgq
      rwa [hbot, Ideal.mem_bot] at this
    rw [h0]
    exact zero_mem _
  obtain ⟨d, f, hf, hirr, hspan⟩ := Stacks.ProjectiveLine.exists_irreducible_eq_span q.isPrime
    q.asHomogeneousIdeal.isHomogeneous q.not_irrelevant_le hqne
  refine ⟨d, f, hf, hirr, Stacks.ProjectiveLine.pos_of_irreducible hf hirr, ?_⟩
  rintro x ⟨a, rfl⟩
  rw [SetLike.mem_coe, Proj.mem_basicOpen]
  intro hfx
  apply hq
  have hxq : j.base a = q := by
    have h1 := Stacks.ProjectiveLine.eq_pointOfForm_of_mem hf hirr (j.base a) hfx
    have h2 : q = Stacks.ProjectiveLine.pointOfForm hf hirr :=
      ProjectiveSpectrum.ext (HomogeneousIdeal.toIdeal_injective (by simpa using hspan))
    exact h1.trans h2.symm
  exact ⟨a, hxq⟩

/-- Restriction `Pic(ℙ¹_k) ⟶ Pic(V)` to an open subscheme is surjective ([Stacks, Tag 0BD9]). -/
theorem surjective_pullbackPicardHom_ι (V : (P1 k).Opens) :
    Function.Surjective (Stacks.SheafOfModules.pullbackPicardHom V.ι) := by
  haveI := Stacks.ProjectiveLine.isLocallyNoetherian_proj k
  intro y
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq
    V.toScheme.presheaf V.toScheme.ringCatIsSheaf y
  have : AlgebraicGeometry.SheafOfModules.IsInvertible V.toScheme.sheaf.obj
      V.toScheme.ringCatSheaf.property L := hL
  obtain ⟨L', hL', ⟨e⟩⟩ :=
    AlgebraicGeometry.exists_isInvertible_pullback_iso_of_isLocallyNoetherian
      V L fun x _ => Stacks.ProjectiveLine.uniqueFactorizationMonoid_stalk x
  have hL'' : Stacks.SheafOfModules.IsInvertible (P1 k).presheaf (P1 k).ringCatIsSheaf L' :=
    Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hL'
  refine ⟨(P1 k).picardClass L' hL'', ?_⟩
  exact (Stacks.SheafOfModules.pullbackPicardHom_picardClass V.ι L' hL'').trans
    ((Stacks.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).mpr ⟨e.symm⟩)

/-- **`Pic U` is torsion** for a nonempty proper open subscheme `U ⊊ ℙ¹_k`. -/
theorem isOfFinAddOrder_picardGroup_of_openImmersion {U : Scheme.{u}} (j : U ⟶ P1 k)
    [IsOpenImmersion j] [Nonempty U] (hj : ¬ Function.Surjective j) (x : U.picardGroup) :
    IsOfFinAddOrder x := by
  obtain ⟨d, f, hf, hirr, hd, hsub⟩ := exists_irreducible_basicOpen_ge j hj
  set D := Proj.basicOpen (Stacks.ProjectiveLine.grading k) f with hD
  let V : (P1 k).Opens := j.opensRange
  let e : U ≅ V.toScheme := j.isoOpensRange
  have he : e.hom ≫ V.ι = j := j.isoOpensRange_hom_ι
  obtain ⟨w, hw⟩ := surjective_pullbackPicardHom_ι V (Stacks.SheafOfModules.pullbackPicardHom e.inv x)
  have hx : x = Stacks.SheafOfModules.pullbackPicardHom j w := by
    rw [← he, Stacks.SheafOfModules.pullbackPicardHom_comp_apply, hw,
      ← Stacks.SheafOfModules.pullbackPicardHom_comp_apply, e.hom_inv_id,
      Stacks.SheafOfModules.pullbackPicardHom_id]
    rfl
  have hrange : Set.range j.base ⊆ Set.range D.ι.base := by
    rw [Scheme.Opens.range_ι]; exact hsub
  let j' : U ⟶ D.toScheme := IsOpenImmersion.lift D.ι j hrange
  have hj' : j' ≫ D.ι = j := IsOpenImmersion.lift_fac D.ι j hrange
  have hdz : d • Stacks.SheafOfModules.pullbackPicardHom D.ι w = 0 :=
    Stacks.ProjectiveLine.nsmul_degree_eq_zero f (Stacks.ProjectiveLine.mem_grading hf) _
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨d, hd, ?_⟩
  rw [hx, ← hj', Stacks.SheafOfModules.pullbackPicardHom_comp_apply, ← map_nsmul, hdz, map_zero]

end KLOS.Neron

end
