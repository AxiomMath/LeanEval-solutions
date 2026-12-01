module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.HartogsNonneg
public import StacksFrontier.AlgebraicGeometry.UnitsNormalProper.Hartogs

set_option maxSynthPendingDepth 3

/-!
# Hartogs for sections of invertible sheaves (helpers for `Recog.lean`)

On a normal integral locally Noetherian scheme, a rational section of an invertible sheaf with
nonnegative order of vanishing along every prime divisor is a global section.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors TopologicalSpace

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

theorem germ_eq_zero_of_generic {V : X.Opens} {z : X} (hz : z ∈ V) (t : Γ(L, V))
    (h : L.presheaf.germ V (genericPoint X) (genericPoint_mem_of_mem hz) t = 0) :
    L.presheaf.germ V z hz t = 0 := by
  obtain ⟨W, hzW, e, he⟩ := isTrivializedNear_of_isInvertible L z
  obtain ⟨r, hr⟩ := (he z hzW).surjective (L.presheaf.germ V z hz t)
  replace hr : r • L.presheaf.germ W z hzW e = L.presheaf.germ V z hz t := hr
  have hη := (he z hzW).toGenericStalk (isTrivializedNear_of_isInvertible L z)
  have h1 : toGenericStalk L z (L.presheaf.germ V z hz t) = 0 := by
    rw [toGenericStalk_germ hz (genericPoint_mem_of_mem hz)]; exact h
  rw [← hr, toGenericStalk_smul] at h1
  have h2 : algebraMap (X.presheaf.stalk z) X.functionField r = 0 := by
    refine hη.injective ?_
    change _ • _ = (0 : X.functionField) • _
    rw [h1, zero_smul]
  have h3 : r = 0 := by
    refine (IsFractionRing.injective (X.presheaf.stalk z) X.functionField) ?_
    rw [h2, map_zero]
  rw [← hr, h3, zero_smul]

theorem eq_zero_of_generic {V : X.Opens} (t : Γ(L, V)) (hV : Nonempty V)
    (h : L.presheaf.germ V (genericPoint X) (by
      obtain ⟨z, hz⟩ := hV; exact genericPoint_mem_of_mem hz) t = 0) : t = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext (F := L.presheaf) L.isSheaf (U := op V)
    (s := t) (t := 0) fun x hx => ?_
  have h0 := germ_eq_zero_of_generic hx t h
  have : L.presheaf.germ V x hx t = L.presheaf.germ V x hx 0 := by rw [h0, map_zero]
  obtain ⟨W, hxW, i1, i2, heq⟩ := L.presheaf.germ_eq x hx hx _ _ this
  refine ⟨W, i1.le, hxW, ?_⟩
  rw [show homOfLE i1.le = i1 from Subsingleton.elim _ _, heq]
  simp

theorem exists_local_of_ordAt_nonneg (v : L.presheaf.stalk (genericPoint X)) (hv0 : v ≠ 0)
    (hv : ∀ y : CodimOne X, 0 ≤ ordAt L v y.1) (x : X) :
    ∃ (U : X.Opens) (hxU : x ∈ U) (s : Γ(L, U)),
      L.presheaf.germ U (genericPoint X) (genericPoint_mem_of_mem hxU) s = v := by
  obtain ⟨W, hxW, e, he⟩ := isTrivializedNear_of_isInvertible L x
  obtain ⟨U, hUaff, hxU, hUW⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
    (x := x) (U := W) hxW
  have hηW : genericPoint X ∈ W := genericPoint_mem_of_mem hxW
  obtain ⟨c, hc⟩ := (he _ hηW).surjective v
  replace hc : c • L.presheaf.germ W (genericPoint X) hηW e = v := hc
  have hc0 : c ≠ 0 := by
    rintro rfl; exact hv0 (by rw [← hc, zero_smul])
  have hne : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hcoord : ∀ y : X, (hy : y ∈ W) → IsCoordinateAt L y v c := fun y hy =>
    ⟨L.presheaf.germ W y hy e, he y hy, by
      rw [toGenericStalk_germ hy hηW, hc]⟩
  obtain ⟨r, hr⟩ := hartogs_exists_section_of_forall_ord_nonneg (X := X) ⟨U, hUaff⟩ hc0
    (fun y hyU hy => by
      have := hv ⟨y, hy⟩
      rwa [ordAt_eq (hcoord y (hUW hyU))] at this)
  have hUW' : U ≤ W := hUW
  refine ⟨U, hxU, r • L.presheaf.map (homOfLE hUW').op e, ?_⟩
  rw [Scheme.Modules.germ_smul L, L.presheaf.germ_res_apply _ _ (genericPoint_mem_of_mem hxU),
    ← hc]
  congr 1

theorem exists_global_of_ordAt_nonneg (v : L.presheaf.stalk (genericPoint X))
    (hv : ∀ y : CodimOne X, 0 ≤ ordAt L v y.1) : ∃ t : Γ(L, ⊤), genVal L t = v := by
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [genVal, hv0]⟩
  classical
  choose U hxU s hs using exists_local_of_ordAt_nonneg v hv0 hv
  have hcompat : TopCat.Presheaf.IsCompatible L.presheaf U s := by
    intro x y
    have hη : genericPoint X ∈ U x ⊓ U y :=
      ⟨genericPoint_mem_of_mem (hxU x), genericPoint_mem_of_mem (hxU y)⟩
    rw [← sub_eq_zero]
    refine eq_zero_of_generic (V := U x ⊓ U y) _ ⟨⟨genericPoint X, hη⟩⟩ ?_
    rw [map_sub, L.presheaf.germ_res_apply, L.presheaf.germ_res_apply, hs, hs, sub_self]
  obtain ⟨t, ht, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing' (⟨L.presheaf, L.isSheaf⟩ : TopCat.Sheaf Ab X) U ⊤
      (fun _ => homOfLE le_top)
      (by intro x _; exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) s hcompat
  refine ⟨t, ?_⟩
  let x : X := (inferInstance : Nonempty X).some
  have := L.presheaf.germ_res_apply (homOfLE (le_top : U x ≤ ⊤)) (genericPoint X)
    (genericPoint_mem_of_mem (hxU x)) t
  rw [genVal, ← this, ht x, hs x]

end KLOS.Lsim

end
