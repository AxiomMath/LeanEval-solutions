module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.SquareInput
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AmpleExists
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AmpleNeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.AbelianSubvariety
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.Seesaw.Over

set_option maxSynthPendingDepth 3

/-!
# C-b: the group `K(𝓛)` and its finiteness for ample `𝓛` (Mumford §6 Application 1)

`K(𝓛) = {x ∈ A(L) : t_x^*𝓛 ≅ 𝓛}` is a subgroup of the group `A(L) = (𝟙_ ⟶ A)` (theorem of the
square), it is the set of rational points of a closed subset of `A` (seesaw closedness), and it is
finite when `𝓛` is ample.  The finiteness proof is decomposed into the sorried lemmas below.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

section Subgroup

variable (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- `K(N) = {x ∈ A(L) : t_x^*N ≅ N}`, as a subgroup of the group of rational points. -/
def kernelL (N : LineBundle A) : Subgroup (𝟙_ (Ob L) ⟶ A) where
  carrier := {x | N.pbClass (translation A x) = N.cls}
  one_mem' := by
    show N.pbClass (translation A 1) = N.cls
    rw [translation_one, LineBundle.pbClass_id]
  mul_mem' {x y} hx hy := by
    have h := N.square A x y
    have hx' : N.pbClass (translation A x) = N.cls := hx
    have hy' : N.pbClass (translation A y) = N.cls := hy
    show N.pbClass (translation A (x * y)) = N.cls
    rw [hx', hy'] at h
    exact add_right_cancel h
  inv_mem' {x} hx := by
    have h := N.square A x x⁻¹
    have hx' : N.pbClass (translation A x) = N.cls := hx
    rw [mul_inv_cancel, translation_one, LineBundle.pbClass_id, hx'] at h
    show N.pbClass (translation A x⁻¹) = N.cls
    exact (add_left_cancel h).symm

variable {A}

theorem mem_kernelL_iff (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :
    x ∈ kernelL A N ↔ N.pbClass (translation A x) = N.cls := Iff.rfl

/-- `x ∈ K(N)` iff `t_x^*N ≅ N`. -/
theorem mem_kernelL_iff_nonempty_iso (N : LineBundle A) (x : 𝟙_ (Ob L) ⟶ A) :
    x ∈ kernelL A N ↔
      Nonempty (Stacks.Groupoids.pullbackOver (translation A x) N.M ≅ N.M) := by
  rw [mem_kernelL_iff]
  exact Stacks.SheafOfModules.picardClass_eq_iff A.left.presheaf A.left.ringCatIsSheaf _ _ _ _

end Subgroup

section Finite

variable (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- **C-b.1 (seesaw closedness).** `K(N)` is the set of rational points of a closed subset of
`A` (the locus of points `p` where `Λ(N)|_{A × p}` is trivial,
`Λ(N) = m^*N ⊗ p₁^*N⁻¹ ⊗ p₂^*N⁻¹`; use `AlgebraicGeometry.Cube.isClosed_setOf_isTrivial_fiber`
on affine charts of the second factor). -/
theorem exists_isClosed_kernelL [IsAlgClosed L] (N : LineBundle A) :
    ∃ T : Set A.left, IsClosed T ∧ ∀ x : 𝟙_ (Ob L) ⟶ A,
      x ∈ kernelL A N ↔ Set.range x.left ⊆ T :=
  exists_isClosed_translation_invariant A N

/-- **C-b.2 (reduced identity component of a closed subgroup).** Let `T ⊆ A` be a closed subset
whose rational points form a subgroup with infinitely many elements.  Then there is an abelian
variety `Y` (the reduced identity component of `T`), with more than one point, and a closed
immersion homomorphism `j : Y ⟶ A` with image inside `T`. (Reduced structure on `T` is a closed
subgroup scheme since `L` is perfect; its irreducible component through `0` is a closed
subgroup scheme, integral, proper, hence an abelian variety; if it were a point, `T` would be a
finite union of translates of it.) -/
theorem exists_abelianSubvariety_of_isClosed [IsAlgClosed L] (T : Set A.left) (hT : IsClosed T)
    (h1 : Set.range (1 : 𝟙_ (Ob L) ⟶ A).left ⊆ T)
    (hmul : ∀ x y : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ T → Set.range y.left ⊆ T →
      Set.range (x * y).left ⊆ T)
    (hinv : ∀ x : 𝟙_ (Ob L) ⟶ A, Set.range x.left ⊆ T → Set.range (x⁻¹).left ⊆ T)
    (hinf : {x : 𝟙_ (Ob L) ⟶ A | Set.range x.left ⊆ T}.Infinite) :
    ∃ (Y : Ob L) (_ : GrpObj Y) (_ : IsCommMonObj Y) (_ : IsAbelianVariety L Y) (j : Y ⟶ A)
      (_ : IsMonHom j), IsClosedImmersion j.left ∧ Nontrivial Y.left ∧ Set.range j.left ⊆ T := by
  have hT' : Poincare.IsRatSubgroup A T := ⟨hT, h1, hmul, hinv⟩
  obtain ⟨D, hDirr, hDT, hD0, d, hd, hdne⟩ := hT'.exists_irreducible_ne_one hinf
  obtain ⟨C, hCcl, hCirr, hDC, hCT, hmax⟩ := hT'.exists_maximal_irreducible hDirr hDT
  exact Poincare.exists_abelianSubvariety_of_maxIrr hT' ⟨hCcl, hCirr, hDC hD0, hCT, hmax⟩
    ⟨d, hDC hd, hdne⟩

end Finite

section Seesaw

variable (Y : Ob L) [GrpObj Y] [IsCommMonObj Y] [IsAbelianVariety L Y]

/-- **C-b.3 (seesaw).**  If `M` on an abelian variety `Y` is invariant under all rational
translations then `Λ(M) = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*M⁻¹` is trivial on `Y × Y` (Mumford §5 Cor. 6:
trivial on `Y × {y}` for all closed `y` and on `{0} × Y`).  Uses
`AlgebraicGeometry.Cube.isClosed_setOf_isTrivial_fiber` and the second half of the seesaw
principle (not yet in StacksDraft: an invertible module on `Y × Z` trivial on all fibres
`Y × z`, `z` closed, with `Z` reduced and `Y` proper geometrically integral, is a pullback from
`Z`; cf. `Cube/SectionNeighbourhood.lean`). -/
theorem LineBundle.pbClass_mul_of_translation [IsAlgClosed L] (M : LineBundle Y)
    (h : ∀ y : 𝟙_ (Ob L) ⟶ Y, M.pbClass (translation Y y) = M.cls) :
    M.pbClass (μ[Y]) =
      M.pbClass (CartesianMonoidalCategory.fst Y Y) + M.pbClass (CartesianMonoidalCategory.snd Y Y) :=
  LineBundle.pbClass_mul_of_translation_aux Y M h

/-- **C-b.4.** On a positive-dimensional abelian variety, an ample `M` has
`M ⊗ (-1)^*M` nontrivial in `Pic` (ample ⊗ ample is ample; `(-1)` is an isomorphism; the
trivial bundle is not ample on a proper integral scheme with more than one point). -/
theorem LineBundle.cls_add_pbClass_neg_ne_zero [IsAlgClosed L] (hY : Nontrivial Y.left)
    (M : LineBundle Y) (hM : M.IsAmple) :
    M.cls + M.pbClass (mulN Y (-1)) ≠ 0 :=
  LineBundle.cls_add_pbClass_neg_ne_zero' Y hY M hM

/-- **C-b.5.** A line bundle on a positive-dimensional abelian variety cannot be both ample and
translation invariant.  Pull back `Λ(M)` (C-b.3) along `(1, -1) : Y ⟶ Y × Y`. -/
theorem LineBundle.not_isAmple_of_translation [IsAlgClosed L] (hY : Nontrivial Y.left)
    (M : LineBundle Y) (hM : M.IsAmple)
    (h : ∀ y : 𝟙_ (Ob L) ⟶ Y, M.pbClass (translation Y y) = M.cls) : False := by
  have h0 := LineBundle.lam_eq_zero_of_translation Y M h
    (CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)))
  refine LineBundle.cls_add_pbClass_neg_ne_zero Y hY M hM ?_
  unfold Poincare.lam at h0
  have e1 : CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫
      (CartesianMonoidalCategory.fst Y Y * CartesianMonoidalCategory.snd Y Y) =
      CartesianMonoidalCategory.toUnit Y ≫ η[Y] := by
    simp [MonObj.comp_mul, mulN]
    rfl
  have e2 : CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫ CartesianMonoidalCategory.fst Y Y
      = 𝟙 Y := by simp
  have e3 : CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫ CartesianMonoidalCategory.snd Y Y
      = mulN Y (-1) := by simp
  have h0' : M.pbClass (CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫
      (CartesianMonoidalCategory.fst Y Y * CartesianMonoidalCategory.snd Y Y)) -
      M.pbClass (CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫ CartesianMonoidalCategory.fst Y Y) -
      M.pbClass (CartesianMonoidalCategory.lift (𝟙 Y) (mulN Y (-1)) ≫ CartesianMonoidalCategory.snd Y Y) = 0 := h0
  rw [e1, e2, e3, LineBundle.pbClass_const M η[Y] , LineBundle.pbClass_id] at h0'
  calc M.cls + M.pbClass (mulN Y (-1)) = -(0 - M.cls - M.pbClass (mulN Y (-1))) := by abel
    _ = 0 := by rw [h0', neg_zero]

end Seesaw

section Main

variable (A : Ob L) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety L A]

/-- **Mumford §6 Application 1.** For an ample line bundle `N` on an abelian variety over an
algebraically closed field, `K(N)` is finite. -/
theorem kernelL_finite [IsAlgClosed L] (N : LineBundle A) (hN : N.IsAmple) :
    (kernelL A N : Set (𝟙_ (Ob L) ⟶ A)).Finite := by
  by_contra hinf
  obtain ⟨T, hT, hTK⟩ := exists_isClosed_kernelL A N
  have hmem : ∀ x, x ∈ kernelL A N ↔ Set.range x.left ⊆ T := hTK
  obtain ⟨Y, _, _, _, j, _, hj, hY, hjT⟩ := exists_abelianSubvariety_of_isClosed A T hT
    ((hmem 1).1 (one_mem _))
    (fun x y hx hy => (hmem _).1 (mul_mem ((hmem x).2 hx) ((hmem y).2 hy)))
    (fun x hx => (hmem _).1 (inv_mem ((hmem x).2 hx)))
    (by
      refine Set.Infinite.mono (fun x hx => ?_) hinf
      exact (hmem x).1 hx)
  haveI : IsMonHom j := ‹_›
  refine LineBundle.not_isAmple_of_translation Y hY (N.pullback j) ?_ ?_
  · haveI := hj
    exact LineBundle.isAmple_pullback_of_isClosedImmersion j N hN
  · intro y
    have hy : y ≫ j ∈ kernelL A N := (hmem _).2 (fun p hp => hjT (by
      obtain ⟨q, rfl⟩ := hp
      exact ⟨(y.left q), rfl⟩))
    rw [LineBundle.cls_pullback, LineBundle.pbClass_pullback, translation_comp_hom j y,
      ← LineBundle.pbClass_pullback]
    exact LineBundle.pbClass_congr j (by rw [LineBundle.cls_pullback]; exact hy)

/-- An abelian variety over a field carries an ample line bundle (projectivity,
Stacks Tag 0BFA, and `AlgebraicGeometry.isProjective_tfae_seven_of_exists_isAmple`). -/
theorem exists_isAmple : ∃ N : LineBundle A, N.IsAmple := exists_isAmple_aux A

end Main

end KLOS.AV

end
