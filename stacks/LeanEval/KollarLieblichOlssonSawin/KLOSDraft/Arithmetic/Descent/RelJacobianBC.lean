module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.Nodes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianCompat
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianStage
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4PicSpread
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueG1
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueCRealizes
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianColim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.RelJacobianPoincare

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `relJacobian_baseChange`: the relative Jacobian data over an arbitrary field `K ⊇ k`

Plan (D6b, approved by the lead):
* (a) a compatible system of stage-level data `RelJacobianK h c R L` for finitely generated `L/k`
  (`Φ_L` is the relative Weil extension of the generic Abel–Jacobi value, defining property
  `ModelAJ.aj_fam`; naturality from `aj_natural` and uniqueness of extension);
* (b) the colimit step `L ⊆ K` using `Glue.exists_stage_pic`, `Glue.exists_stage_pic_eq`;
* (c) inheritance of `mem_of_trivial`, `vanishes`, `ker_torsion` at the colimit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct Stacks.SheafOfModules KLOS.Neron KLOS.Neron.Spec KLOS.Descent.Glue

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] {U T : Scheme.{u}} {j : U ⟶ P1 k} {π : T ⟶ U}

/-- **(a) Stage-level data.**  For finitely generated `L/k` there is a coherent system of
`RelJacobianK` (with `L = k` giving back `R`). Proof: `Φ_L` := relative Weil extension of the generic
Abel–Jacobi value (`ModelAJ.aj_fam`), naturality by uniqueness of extension. -/
theorem relJacobian_stage [CharZero k] (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    (R : RelJacobian h c) (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J) :
    ∃ D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L → RelJacobianK h c R L,
      (∀ (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)],
        haveI := isDomain_away hf; Glue.CanonFor (M hf) L (D L hL)) ∧
      ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL') :=
  Stage.relJacobian_stage_of_model (h := h) (c := c) (R := R) M

/-- **(b)+(c) Colimit step.**  A coherent system of stage-level data for the finitely generated
subextensions gives the data over every field `K ⊇ k`.  `P0_K` is the set of classes that come from
`P0_L` at a stage `L ⊆ K` (B4's `exists_stage_pic`), `Φ_K` is `Φ_L` followed by `SecMap` (well defined
by `Compat` and `exists_stage_pic_eq` + injectivity of `Sec L → Sec K`); `mem_of_trivial`, `vanishes`
and `ker_torsion` are inherited from a large enough stage (`exists_stage_pic_eq` for the fibre scheme
`T_u`, and for `Sec` equalities).  Size 0.8–1.2k. -/
theorem relJacobianK_of_stage (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    (R : RelJacobian h c) (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J)
    (D : ∀ (L : Type u) [Field L] [Algebra k L], Algebra.EssFiniteType k L → RelJacobianK h c R L)
    (hCanon : ∀ (hf : f ≠ 0) (L : Type u) [Field L] [Algebra k L] (hL : Algebra.EssFiniteType k L)
        [IsDomain (L ⊗[k] Localization.Away f)],
        haveI := isDomain_away hf; Glue.CanonFor (M hf) L (D L hL))
    (hD : ∀ (L L' : Type u) [Field L] [Field L'] [Algebra k L] [Algebra k L'] [Algebra L L']
        [IsScalarTower k L L'] (hL : Algebra.EssFiniteType k L) (hL' : Algebra.EssFiniteType k L'),
        RelJacobianK.Compat h c R (D L hL) (D L' hL'))
    (K : Type u) [Field K] [Algebra k K] :
    ∃ D : RelJacobianK h c R K, (∀ (hf : f ≠ 0) (k₁ : IntermediateField k K), k₁.FG →
      ∀ [IsDomain (k₁ ⊗[k] Localization.Away f)], ∃ D₁ : RelJacobianK h c R k₁,
        Glue.PhiCompat R K D k₁ D₁ ∧ (haveI := isDomain_away hf; Glue.CanonFor (M hf) k₁ D₁)) ∧
      (∀ (_ : f ≠ 0) (x : (baseChangeK (j ≫ P1.toSpec k) π K).picardGroup),
        pullbackPicardHom (Stage.toTL (π := π) c K) x ∈ famDegZero c π (inclA f K) → x ∈ D.P0) :=
  Colim.relJacobianK_of_stage_aux h c R D K M hCanon hD

/-- **`relJacobian_baseChange`.** The relative Jacobian data of `T → U` over `k` base changes to
any field extension `L ⊇ k` (not necessarily finitely generated): `Pic⁰_{T/U}` commutes with base
change, `Pic(T_L) ⊇ P0_L → 𝒥(L ⊗ A)` is compatible with specialization at rational points and
has torsion kernel (kernel to the generic fibre is vertical, `Pic(U_L)` torsion as `U_L ⊊ ℙ¹_L`
is affine).  Assembled from `relJacobian_stage` and `relJacobianK_of_stage`. -/
theorem relJacobian_baseChange [CharZero k] (h : Setting k U T j π) {f : k[X]} (c : Chart (j ≫ P1.toSpec k) f)
    (R : RelJacobian h c) (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J)
    (L : Type u) [Field L] [Algebra k L] : Nonempty (RelJacobianK h c R L) := by
  obtain ⟨D, hC, hD⟩ := relJacobian_stage h c R M
  obtain ⟨D', -⟩ := relJacobianK_of_stage h c R M D hC hD L
  exact ⟨D'⟩

/-- **(d) `PoincareCompat`.**  For a Poincaré bundle `PB` with the properties `PBGood` (degree `0`,
`aj ∘ cls = id` at essentially finite type points, injectivity of `cls` at generic points; exported
by `Export.exists_relJacobian_poincare`) the colimit datum of `relJacobianK_of_stage` satisfies
`PoincareCompat PB`. -/
theorem relJacobianK_poincareCompat [CharZero k] (h : Setting k U T j π) {f : k[X]}
    (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c)
    (M : ∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J) (hf : f ≠ 0)
    {PB : (KLOS.Neron.Spec.R2.prodScheme c π R.J (Localization.Away f)).picardGroup}
    (hPB : haveI := isDomain_away hf; Poincare.PBGood R (M hf) PB)
    (K : Type u) [Field K] [Algebra k K] :
    ∃ D : RelJacobianK h c R K, D.PoincareCompat R PB := by
  haveI := isDomain_away hf
  obtain ⟨D, hC, hD⟩ := relJacobian_stage h c R M
  obtain ⟨D', hphi, hdz⟩ := relJacobianK_of_stage h c R M D hC hD K
  exact ⟨D', Poincare.poincareCompat_aux R hf (M hf) hPB K D'
    (fun k₁ hk _ => hphi hf k₁ hk) (hdz hf)⟩

/-- **`exists_relJacobian` together with its Abel–Jacobi model** (node for W-pic: `exists_relJacobian`
is built from a `ModelAJ`, which `RelJacobian` forgets; the stage construction needs it). -/
theorem exists_relJacobian_model [CharZero k] [Infinite k] (h : Setting k U T j π) :
    ∃ (f : k[X]) (_ : f ≠ 0) (c : Chart (j ≫ P1.toSpec k) f) (R : RelJacobian h c),
      Nonempty (∀ hf : f ≠ 0, haveI := isDomain_away hf; ModelAJ c π R.J) :=
  by
  obtain ⟨f, hf, c, R, hM⟩ := exists_relJacobian' h
  exact ⟨f, hf, c, R, ⟨fun _ => hM.some⟩⟩

end KLOS.Descent
end
