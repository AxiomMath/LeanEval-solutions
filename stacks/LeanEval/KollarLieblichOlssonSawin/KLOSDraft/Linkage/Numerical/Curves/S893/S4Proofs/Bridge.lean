module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Proofs.HomogCore

set_option maxSynthPendingDepth 3

/-!
# S4 (4a): from the graded-section-ring construction to the statement in `pw L n`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial
open Stacks.TensorPowers (natTensorPow)
open Stacks.GradedSections (powSections mul)
open Stacks.SectionProduct (globalSection)
open Stacks.TensorPowerTrivialize

universe u

namespace KLOS.S893

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
  Stacks.SectionRingGeometric.schemePreadditive
  Stacks.SectionRingGeometric.schemeTensorRightAdditive

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}
  {L : C.Modules} [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] {m₁ : ℕ}

/-- The structure map `k → Γ(C, ⊤)`. -/
def cglob (fC : C ⟶ Spec (.of k)) : k →+* Γ(C, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ fC.appTop).hom

theorem algebraMap_gamma (fC : C ⟶ Spec (.of k)) (U : C.Opens) (a : k) :
    @algebraMap k _ _ _ (algGamma fC U) a =
      C.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (cglob fC a) := rfl

/-- `natTensorPow L n` and `pw L n` are isomorphic (indeed equal). -/
def natIso (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L] (n : ℕ) :
    (natTensorPow L n : C.Modules) ≅ pw L n :=
  eqToIso (C := C.Modules)
    (Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf C) L n)

/-- (4a) with the degree `k + 1` exposed. -/
theorem exists_section_local_aux (P : Pencil L m₁) (q : k[X]) (d : ℕ) (hd : q.natDegree = d + 1) :
    ∃ s t : Γ(pw L (m₁ * (d + 1)), ⊤),
      (P.U : Set C) ⊆ Stacks.Ample.nonvanishingLocus (pw L (m₁ * (d + 1))) t ∧
      resU P.U s = qf fC P q • resU P.U t ∧
      ∀ x, x ∉ P.U → x ∈ Stacks.Ample.nonvanishingLocus (pw L (m₁ * (d + 1))) s := by
  classical
  let e1 := natIso L m₁
  let eq1 := Stacks.SectionRingGeometric.schemeGlobalSectionsAddEquiv C (natTensorPow L m₁)
  let a0 : powSections L m₁ := eq1.symm (e1.inv.app ⊤ P.s0)
  let a1 : powSections L m₁ := eq1.symm (e1.inv.app ⊤ P.s1)
  have hG0 : globalSection C _ a0 = e1.inv.app ⊤ P.s0 := eq1.apply_symm_apply _
  have hG1 : globalSection C _ a1 = e1.inv.app ⊤ P.s1 := eq1.apply_symm_apply _
  let c : ℕ → Γ(C, ⊤) := fun i => cglob fC (q.coeff i)
  let sn := Homog.homForm L c a0 a1 d
  let tn := globalSection C _ (sectionPow L a1 d)
  let e2 : (natTensorPow L (powDeg m₁ d) : C.Modules) ≅ pw L (m₁ * (d + 1)) :=
    eqToIso (C := C.Modules) (congrArg (natTensorPow L) (powDeg_eq m₁ d)) ≪≫ natIso L (m₁ * (d + 1))
  have hnv1 : ∀ x, x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L m₁) (globalSection C _ a1) ↔
      x ∈ Stacks.Ample.nonvanishingLocus (pw L m₁) P.s1 := by
    intro x
    rw [hG1]
    exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Ample.nonvanishingLocus_congr e1.symm P.s1))
  have hnv0 : ∀ x, x ∈ Stacks.Ample.nonvanishingLocus (natTensorPow L m₁) (globalSection C _ a0) ↔
      x ∈ Stacks.Ample.nonvanishingLocus (pw L m₁) P.s0 := by
    intro x
    rw [hG0]
    exact Iff.of_eq (congrArg (x ∈ ·) (Stacks.Ample.nonvanishingLocus_congr e1.symm P.s0))
  refine ⟨e2.hom.app ⊤ sn, e2.hom.app ⊤ tn, ?_, ?_, ?_⟩
  · intro x hx
    rw [Stacks.Ample.nonvanishingLocus_congr e2, nonvanishingLocus_sectionPow, hnv1]
    exact hx
  · have key1 : resTop (natTensorPow L m₁) (globalSection C _ a0) P.U =
        (show Γ(C, P.U) from P.f) • resTop (natTensorPow L m₁) (globalSection C _ a1) P.U := by
      rw [hG0, hG1, resTop_app e1.inv, resTop_app e1.inv]
      have hf' : resU P.U P.s0 = (show Γ(C, P.U) from P.f) • resU P.U P.s1 := P.hf
      have h : e1.inv.app P.U (resU P.U P.s0) =
          e1.inv.app P.U ((show Γ(C, P.U) from P.f) • resU P.U P.s1) :=
        congrArg (fun z => e1.inv.app P.U z) hf'
      rw [Scheme.Modules.Hom.app_smul] at h
      exact h
    have key2 : resTop (natTensorPow L (powDeg m₁ d)) sn P.U =
        (∑ i ∈ Finset.range (d + 2),
          C.presheaf.map (homOfLE (le_top : P.U ≤ ⊤)).op (c i) * (show Γ(C, P.U) from P.f) ^ i) •
          resTop (natTensorPow L (powDeg m₁ d)) tn P.U :=
      Homog.resTop_homForm L c a0 a1 (show Γ(C, P.U) from P.f) key1 d
    change resTop _ (e2.hom.app ⊤ sn) P.U = _ • resTop _ (e2.hom.app ⊤ tn) P.U
    rw [resTop_app e2.hom, resTop_app e2.hom, key2, Scheme.Modules.Hom.app_smul]
    congr 2
    have hq2 : qf fC P q = ∑ i ∈ Finset.range (q.natDegree + 1),
        @algebraMap k _ _ _ (algGamma fC P.U) (q.coeff i) * (show Γ(C, P.U) from P.f) ^ i :=
      Polynomial.eval₂_eq_sum_range (R := k) (S := Γ(C, P.U))
        (@algebraMap k _ _ _ (algGamma fC P.U)) (show Γ(C, P.U) from P.f) (p := q)
    rw [hq2, hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rfl
  · intro x hxU
    rw [Stacks.Ample.nonvanishingLocus_congr e2]
    have hx1 : x ∉ Stacks.Ample.nonvanishingLocus (pw L m₁) P.s1 := hxU
    have hxa : x ∈ Stacks.Ample.nonvanishingLocus (pw L m₁) P.s0 := by
      rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme]
      intro hx0
      rw [mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme, not_not] at hx1
      exact Set.disjoint_left.1 P.disj
        (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.1 hx0)
        (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.1 hx1)
    refine Homog.mem_nv_homForm L c a0 a1 d ((hnv0 x).2 hxa) (fun h => hx1 ((hnv1 x).1 h)) ?_
    have hne : q.coeff (d + 1) ≠ 0 := by
      have : q.natDegree = d + 1 := hd
      rw [← this]
      refine Polynomial.leadingCoeff_ne_zero.2 ?_
      rintro rfl
      simp at this
    exact (isUnit_iff_ne_zero.2 hne).map ((C.presheaf.Γgerm x).hom.comp (cglob fC))


end KLOS.S893

end
