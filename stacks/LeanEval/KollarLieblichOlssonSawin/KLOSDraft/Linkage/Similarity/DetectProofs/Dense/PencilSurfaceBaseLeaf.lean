module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.CoreProof.Assemble
public import StacksFrontier.AlgebraicGeometry.Morphisms.AmpleNonvanishingUniversallyClosed
public import StacksFrontier.AlgebraicGeometry.AmpleCurve.Basic
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Leaf B1a: a section of an ample line bundle vanishes somewhere on every curve

On a normal projective geometrically integral surface `S` (`NPVar`, of dimension `2`), a section of
an ample invertible sheaf `L` has a zero on the closure of every codimension-one point `a`
(possibly the whole curve, if the section vanishes identically on it).

Proof.  Suppose `closure {a} ∩ Z(τ) = ∅`.  Then the integral projective curve `C = closure {a}` lies in
the non-vanishing locus of `τ`, which is affine since `L` is ample (Stacks 01PS/0B5T); a proper affine
`k`-scheme is finite over `k`, hence of dimension `0`, so `C = {a}` is a closed point.  But a point of
codimension one of an integral scheme of finite type over a field of dimension `2` is not closed
(all closed points have codimension `2`, the dimension formula).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

/-- On a proper curve, every section of an ample invertible sheaf vanishes somewhere. -/
theorem exists_mem_zeroSetOf_of_isCurve {C : Scheme.{u}} {k : Type u} [Field k]
    {h : C ⟶ Spec (.of k)} [IsProper h] [IsCurve k h] (N : C.Modules)
    [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (hN : Scheme.Modules.IsAmple C N) (s : Γ(N, ⊤)) : (zeroSetOf N s).Nonempty := by
  by_contra hemp
  haveI : Stacks.Ample.IsInvertibleModule C N := inferInstanceAs
    (SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N)
  have hN' : Stacks.Ample.IsAmple C N := (Stacks.AmpleBridge.isAmple_iff_isAmple C N).2 hN
  have hnat : C.toSpecΓ ≫ Spec.map (h.appTop) = h ≫ (Spec (.of k)).toSpecΓ :=
    Eq.symm (Scheme.toSpecΓ_naturality h)
  haveI : UniversallyClosed (C.toSpecΓ ≫ Spec.map (h.appTop)) := by
    rw [hnat]; infer_instance
  haveI : UniversallyClosed C.toSpecΓ :=
    UniversallyClosed.of_comp_of_isSeparated C.toSpecΓ (Spec.map (h.appTop))
  have haff := Stacks.AmpleNonvanishingUniversallyClosed.isAffineOpen_nonvanishingOpen_of_isAmple N hN' ‹_› s
  have hne := IsAffineOpen.ne_top_of_isCurve k h haff
  apply hne
  refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun z => ?_)
  by_contra hz
  exact hemp ⟨z, hz⟩

theorem curve_zero_of_ample {Zs : Scheme.{u}} {k : Type u} [Field k] {g : Zs ⟶ Spec (.of k)}
    [IsIntegral Zs] [IsLocallyNoetherian Zs] (hZ : NPVar Zs k g)
    (hdim : topologicalKrullDim Zs = 2) (L : Zs.Modules)
    [SheafOfModules.IsInvertible Zs.presheaf Zs.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple Zs L) (a : CodimOne Zs) (τ : Γ(L, ⊤)) :
    (closure ({a.1} : Set Zs) ∩ zeroSetOf L τ).Nonempty := by
  by_contra hempty
  haveI := hZ.isProper
  let I := Stacks.Chow.integralComponentAt a.1
  haveI : IsIntegral I.subscheme := Stacks.Chow.isIntegral_integralComponentAt a.1
  let j := I.subschemeι
  have hrange : Set.range j = closure ({a.1} : Set Zs) := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    exact Stacks.Chow.coe_support_integralComponentAt a.1
  haveI : IsProper (j ≫ g) := inferInstance
  haveI : IsVariety k (j ≫ g) := { }
  have hd := KLOS.CoreProof.dim_integralComponentAt_of_coheight_one g 1
    (by rw [hdim]; norm_num) a.1 a.2
  haveI : IsCurve k (j ≫ g) := ⟨by simpa using hd⟩
  have hamp : Scheme.Modules.IsAmple I.subscheme ((Scheme.Modules.pullback j).obj L) :=
    Scheme.Modules.isAmple_pullback_of_isClosedImmersion j L hL
  obtain ⟨z, hz⟩ := exists_mem_zeroSetOf_of_isCurve (h := j ≫ g)
    ((Scheme.Modules.pullback j).obj L) hamp (resSec j L τ)
  rw [zeroSetOf_resSec] at hz
  exact hempty ⟨j z, by rw [← hrange]; exact ⟨z, rfl⟩, hz⟩

end KLOS.Lsim.Dense

end
