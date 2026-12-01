module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelL
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.RationalTranslate
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroFamily
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroBaseChange
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroL1

set_option maxSynthPendingDepth 3

/-!
# C-c.2: assembly of `exists_eq_translate_sub` from C-c.1 and cohomology and base change

Mumford §8 Application 1.  `exists_eq_translate_sub_of_vanishing` takes C-c.1 as the hypothesis
`hvan`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

section Slices

variable {B : Ob L} [GrpObj B] [IsCommMonObj B]

theorem pbClass_toUnit_comp {S T : Ob L} (N : LineBundle B) (ψ : S ⟶ T) (x : 𝟙_ (Ob L) ⟶ B) :
    N.pbClass (ψ ≫ toUnit T ≫ x) = 0 := by
  rw [← Category.assoc, toUnit_unique (ψ ≫ toUnit T) (toUnit S)]
  exact N.pbClass_const x

/-- Class of `Q` on the slice `{x} × B`. -/
theorem pbClass_family_sliceY (M N : LineBundle B) (Q : LineBundle (B ⊗ B))
    (hQ : ∀ {S : Ob L} (φ : S ⟶ B ⊗ B),
      Q.pbClass φ = Poincare.lam M.M M.inv φ + N.pbClass (φ ≫ snd B B))
    (x : 𝟙_ (Ob L) ⟶ B) {S : Ob L} (ψ : S ⟶ B) :
    Q.pbClass (ψ ≫ sliceY B x) =
      M.pbClass (ψ ≫ translation B x) - M.pbClass ψ + N.pbClass ψ := by
  rw [hQ]
  unfold Poincare.lam
  have e1 : sliceY B x ≫ (fst B B * snd B B) = translation B x := by
    simp only [sliceY, MonObj.comp_mul, lift_fst, lift_snd]
    rw [mul_comm]; rfl
  have e2 : sliceY B x ≫ fst B B = toUnit B ≫ x := by simp [sliceY]
  have e3 : sliceY B x ≫ snd B B = 𝟙 B := by simp [sliceY]
  show M.pbClass ((ψ ≫ sliceY B x) ≫ (fst B B * snd B B)) - M.pbClass ((ψ ≫ sliceY B x) ≫ fst B B)
    - M.pbClass ((ψ ≫ sliceY B x) ≫ snd B B) + N.pbClass ((ψ ≫ sliceY B x) ≫ snd B B) = _
  rw [Category.assoc, Category.assoc, Category.assoc, e1, e2, e3, Category.comp_id,
    pbClass_toUnit_comp M ψ x]
  abel

/-- Class of `Q` on the slice `B × {y}`. -/
theorem pbClass_family_sliceX (M N : LineBundle B) (Q : LineBundle (B ⊗ B))
    (hQ : ∀ {S : Ob L} (φ : S ⟶ B ⊗ B),
      Q.pbClass φ = Poincare.lam M.M M.inv φ + N.pbClass (φ ≫ snd B B))
    (y : 𝟙_ (Ob L) ⟶ B) {S : Ob L} (ψ : S ⟶ B) :
    Q.pbClass (ψ ≫ sliceX B y) = M.pbClass (ψ ≫ translation B y) - M.pbClass ψ := by
  rw [hQ]
  unfold Poincare.lam
  have e1 : sliceX B y ≫ (fst B B * snd B B) = translation B y := by
    simp only [sliceX, MonObj.comp_mul, lift_fst, lift_snd]; rfl
  have e2 : sliceX B y ≫ fst B B = 𝟙 B := by simp [sliceX]
  have e3 : sliceX B y ≫ snd B B = toUnit B ≫ y := by simp [sliceX]
  show M.pbClass ((ψ ≫ sliceX B y) ≫ (fst B B * snd B B)) - M.pbClass ((ψ ≫ sliceX B y) ≫ fst B B)
    - M.pbClass ((ψ ≫ sliceX B y) ≫ snd B B) + N.pbClass ((ψ ≫ sliceX B y) ≫ snd B B) = _
  rw [Category.assoc, Category.assoc, Category.assoc, e1, e2, e3, Category.comp_id,
    pbClass_toUnit_comp M ψ y, pbClass_toUnit_comp N ψ y]
  abel

end Slices

section Main

variable {B : Ob L} [GrpObj B] [IsCommMonObj B] [IsAlgClosed L] [IsAbelianVariety L B]

/-- **C-c.2 from C-c.1 and cohomology and base change** (Mumford §8 Application 1). -/
theorem exists_eq_translate_sub_of_vanishing (M : LineBundle B) (hM : M.IsAmple) (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls)
    (hvan : ∀ R : LineBundle B, (∀ x : 𝟙_ (Ob L) ⟶ B, R.pbClass (translation B x) = R.cls) →
      R.cls ≠ 0 → ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK B.hom R.M n)) :
    ∃ y : 𝟙_ (Ob L) ⟶ B, N.cls = M.pbClass (translation B y) - M.cls := by
  by_contra hne
  simp only [not_exists] at hne
  obtain ⟨Q, hQ⟩ := exists_lineBundle_family B M N
  -- the square, rewritten
  have sq : ∀ x z : 𝟙_ (Ob L) ⟶ B, M.pbClass (translation B (z * x)) =
      M.pbClass (translation B z) + M.pbClass (translation B x) - M.cls := fun x z =>
    eq_sub_of_add_eq (M.square B z x)
  -- (i) slices `{x} × B`
  have hRx_pb : ∀ (x : 𝟙_ (Ob L) ⟶ B) {S : Ob L} (ψ : S ⟶ B),
      (Q.pullback (sliceY B x)).pbClass ψ =
        M.pbClass (ψ ≫ translation B x) - M.pbClass ψ + N.pbClass ψ := fun x S ψ => by
    rw [LineBundle.pbClass_pullback]
    exact pbClass_family_sliceY M N Q hQ x ψ
  have hRx_cls : ∀ x : 𝟙_ (Ob L) ⟶ B, (Q.pullback (sliceY B x)).cls =
      M.pbClass (translation B x) - M.cls + N.cls := fun x => by
    rw [← LineBundle.pbClass_id, hRx_pb, Category.id_comp, LineBundle.pbClass_id,
      LineBundle.pbClass_id]
  have hfib : ∀ x n, Subsingleton
      (Stacks.CechKunneth.cohomologyK B.hom (Q.pullback (sliceY B x)).M n) := by
    intro x n
    refine hvan _ (fun z => ?_) (fun h0 => ?_) n
    · rw [hRx_pb, hRx_cls, Poincare.translation_comp_translation, sq, hN]
      abel
    · rw [hRx_cls] at h0
      refine hne x⁻¹ ?_
      have h1 := M.square B x x⁻¹
      rw [mul_inv_cancel, translation_one, LineBundle.pbClass_id] at h1
      rw [← sub_eq_zero] at h0 ⊢
      rw [← h0]
      have : M.pbClass (translation B x⁻¹) = M.cls + M.cls - M.pbClass (translation B x) := by
        rw [eq_sub_iff_add_eq, add_comm]; exact h1.symm
      rw [this]; abel
  have htot : ∀ n, Subsingleton (Stacks.CechKunneth.cohomologyK (B ⊗ B).hom Q.M n) :=
    fun n => cohomology_subsingleton_of_fibres (X := B) (Y := B) Q hfib n
  -- (ii) slices `B × {y}`
  have hRy_pb : ∀ (y : 𝟙_ (Ob L) ⟶ B) {S : Ob L} (ψ : S ⟶ B),
      (Q.pullback (sliceX B y)).pbClass ψ = M.pbClass (ψ ≫ translation B y) - M.pbClass ψ :=
    fun y S ψ => by
    rw [LineBundle.pbClass_pullback]
    exact pbClass_family_sliceX M N Q hQ y ψ
  have hRy_cls : ∀ y : 𝟙_ (Ob L) ⟶ B, (Q.pullback (sliceX B y)).cls =
      M.pbClass (translation B y) - M.cls := fun y => by
    rw [← LineBundle.pbClass_id, hRy_pb, Category.id_comp, LineBundle.pbClass_id]
  have hinv : ∀ y z : 𝟙_ (Ob L) ⟶ B, (Q.pullback (sliceX B y)).pbClass (translation B z) =
      (Q.pullback (sliceX B y)).cls := fun y z => by
    rw [hRy_pb, hRy_cls, Poincare.translation_comp_translation, sq]
    abel
  have hout : ∀ y ∈ ((kernelL B M : Set (𝟙_ (Ob L) ⟶ B))ᶜ), ∀ n, Subsingleton
      (Stacks.CechKunneth.cohomologyK B.hom (Q.pullback (sliceX B y)).M n) := by
    intro y hy n
    refine hvan _ (hinv y) (fun h0 => hy ?_) n
    rw [hRy_cls, sub_eq_zero] at h0
    exact h0
  have hall := cohomology_subsingleton_fibre_of_total (X := B) (Y := B) Q
    (kernelL B M : Set (𝟙_ (Ob L) ⟶ B)) (kernelL_finite B M hM) (fun y hy n => hout y hy n) htot
    1 0
  have hne' : Nonempty B.left := ⟨((1 : 𝟙_ (Ob L) ⟶ B).left (Classical.choice (inferInstance : Nonempty (Spec (.of L)))))⟩
  have h1cls : (Q.pullback (sliceX B 1)).cls = 0 := by
    rw [hRy_cls, translation_one, LineBundle.pbClass_id, sub_self]
  have := cohomology_zero_nontrivial_of_cls_eq_zero hne' _ h1cls
  exact not_subsingleton_iff_nontrivial.2 this hall

end Main

end KLOS.AV

end
