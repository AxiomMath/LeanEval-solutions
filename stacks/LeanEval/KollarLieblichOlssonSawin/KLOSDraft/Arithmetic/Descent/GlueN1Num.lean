module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Lnt.Num
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.HodgeRegular.RR.Curve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Jacobian.FibreDegree
public import StacksFrontier.AlgebraicGeometry.Picard.TorsionSmoothProjectiveCurve.DegreeIso
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection

set_option maxSynthPendingDepth 3

/-!
# N1: a numerically trivial class has degree `0` on every integral closed curve
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order

universe u

namespace KLOS.Descent.Lnt

variable {K : Type u} [Field K] {S : Scheme.{u}} (fS : S ⟶ Spec (.of K))

theorem inum_ideal_congr {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] {I J : X.IdealSheafData} (h : I = J) (d : ℕ)
    (hI : topologicalKrullDim I.subscheme ≤ d) (hJ : topologicalKrullDim J.subscheme ≤ d)
    (L : Fin d → X.Modules)
    [∀ j, SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (L j)] :
    intersectionNumber k f I.subschemeι d hI L = intersectionNumber k f J.subschemeι d hJ L := by
  subst h; rfl

open Stacks.SheafOfModules in
/-- the degree of the class of the pullback of an invertible module -/
theorem ofSchemeDegree_schemePullbackClass_picardClass {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
    [IsProper f] (hd : topologicalKrullDim Z ≤ 1) (i : Z ⟶ S) (L : S.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible S.presheaf
      (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L)
    [SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 ((Scheme.Modules.pullback i).obj L)] :
    Stacks.Picard.ofSchemeDegree K f hd (Stacks.Picard.schemePullbackClass i
      (picardClass S.presheaf (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L hL)) =
      invertibleCurveDegree K f hd ((Scheme.Modules.pullback i).obj L) := by
  show Stacks.Picard.ofSchemeDegree K f hd (Stacks.Picard.pullbackClass i.toLRSHom.toShHom _) = _
  rw [Stacks.Picard.pullbackClass_classOf i.toLRSHom.toShHom L hL]
  exact Stacks.Picard.ofSchemeDegree_picardClass K f hd _ _

theorem ofSchemeDegree_congr {Z : Scheme.{u}} {f f' : Z ⟶ Spec (.of K)} [IsProper f] [IsProper f']
    (h : f = f') (hd : topologicalKrullDim Z ≤ 1) (hd' : topologicalKrullDim Z ≤ 1)
    (c : Stacks.Picard.ofScheme Z) :
    Stacks.Picard.ofSchemeDegree K f hd c = Stacks.Picard.ofSchemeDegree K f' hd' c := by
  subst h; rfl

variable [IsProper fS] [IsIntegral S]

/-- Degree of the restriction of an invertible module to an integral closed curve. -/
theorem ofSchemeDegree_eq_cycleDegree (hreg : AlgebraicGeometry.IsRegular S)
    (hdim : topologicalKrullDim S = 2)
    {C : Scheme.{u}} [IsIntegral C] (g : C ⟶ S) [IsClosedImmersion g]
    (hC : topologicalKrullDim C = 1) (L : S.Modules)
    (hL : Stacks.SheafOfModules.IsInvertible S.presheaf
      (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L) :
    ∃ z : S, height z = 1 ∧
      Stacks.Picard.ofSchemeDegree K (g ≫ fS) hC.le (Stacks.Picard.schemePullbackClass g
        (Stacks.SheafOfModules.picardClass S.presheaf
          (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L hL)) =
        @KLOS.cycleDegree S K _ fS _ L (Stacks.Picard.isInvertible_ringCatSheaf_of_isInvertible L hL) z := by
  classical
  haveI := Stacks.Picard.isInvertible_ringCatSheaf_of_isInvertible L hL
  let W := g.ker
  let e : C ≅ W.subscheme := asIso g.toImage
  have hge : e.hom ≫ W.subschemeι = g := g.toImage_imageι
  have hW : IsIntegral W.subscheme :=
    Stacks.AlgebraicGeometry.CoherentDevissageGlue.isIntegral_subscheme_ker g
  set z := Stacks.Chow.genericPointOf W hW with hz
  have hIW : Stacks.Chow.integralComponentAt z = W := Stacks.Chow.integralComponentAt_genericPointOf W hW
  have hdimW : topologicalKrullDim W.subscheme = 1 :=
    (IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph).symm.trans hC
  have hrange : Set.range W.subschemeι = closure {z} := by
    rw [W.range_subschemeι, ← Stacks.Chow.coe_support_integralComponentAt z, hIW]
  have hht : height z = 1 := by
    have h1 := topologicalKrullDim_closure_singleton_eq_height z
    have h2 : topologicalKrullDim (closure {z} : Set S) = 1 := by
      rw [← hdimW]
      exact (IsHomeomorph.topologicalKrullDim_eq _ ((W.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph).trans
        (Homeomorph.setCongr hrange)).isHomeomorph).symm
    rw [h2] at h1
    exact_mod_cast h1.symm
  refine ⟨z, hht, ?_⟩
  have hn : (height z).toNat = 1 := by rw [hht]; rfl
  have hdz : topologicalKrullDim (Stacks.Chow.integralComponentAt z).subscheme ≤ (height z).toNat := by
    rw [hIW, hn]; exact hdimW.le
  have hdW : topologicalKrullDim W.subscheme ≤ (height z).toNat := by rw [hn]; exact hdimW.le
  rw [KLOS.cycleDegree, dif_pos hdz,
    inum_ideal_congr fS hIW _ hdz hdW,
    KLOS.HodgeRR.inum_congr fS hn W.subschemeι W.subschemeι rfl hdW hdimW.le _ (fun _ => L)
      (fun _ => rfl),
    intersectionNumber_one_eq_invertibleCurveDegree K fS W.subschemeι hdimW.le L,
    ← ofSchemeDegree_schemePullbackClass_picardClass (W.subschemeι ≫ fS) hdimW.le
      W.subschemeι L hL]
  set c := Stacks.Picard.schemePullbackClass W.subschemeι
    (Stacks.SheafOfModules.picardClass S.presheaf
      (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L hL) with hc
  have h1 := Stacks.Picard.ofSchemeDegree_schemePullbackClass_of_isIso K (W.subschemeι ≫ fS)
    e.hom hdimW.le hC.le c
  have h2 : Stacks.Picard.schemePullbackClass g
      (Stacks.SheafOfModules.picardClass S.presheaf
        (Stacks.RingedSpace.structureIsSheaf S.toRingedSpace) L hL) =
      Stacks.Picard.schemePullbackClass e.hom c := by
    rw [hc, Stacks.Picard.schemePullbackClass_comp, hge]
  rw [h2, ← h1]
  exact ofSchemeDegree_congr (by rw [← Category.assoc, hge]) _ _ _

/-- **A numerically trivial class has degree `0` on every integral closed curve** of a regular
proper surface. -/
theorem ofSchemeDegree_numTriv (hreg : AlgebraicGeometry.IsRegular S)
    (hdim : topologicalKrullDim S = 2)
    {C : Scheme.{u}} [IsIntegral C] (g : C ⟶ S) [IsClosedImmersion g]
    (hC : topologicalKrullDim C = 1) (y : Pic S) (hy : y ∈ numTrivSubgroup fS hdim) :
    Stacks.Picard.ofSchemeDegree K (g ≫ fS) hC.le (Stacks.Picard.schemePullbackClass g y) = 0 := by
  obtain ⟨L, hL, rfl⟩ := Stacks.SheafOfModules.exists_picardClass_eq S.presheaf S.ringCatIsSheaf y
  obtain ⟨z, hz, h⟩ := ofSchemeDegree_eq_cycleDegree fS hreg hdim g hC L hL
  rw [h]
  exact isNumTrivial_of_mem fS hdim hreg L hy z hz

end KLOS.Descent.Lnt
end
