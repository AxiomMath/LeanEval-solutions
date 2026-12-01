module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.Projective
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedNullstellensatz
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Height.EmbedAsmFinal
public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AbelianVariety

set_option maxSynthPendingDepth 3

/-!
# Geometric input for `exists_polynomial_embedding` (node `HT-3`)

`exists_polynomial_embedding_geometric` is the single EXTERNAL geometric statement; it is the
`AV-poly` statement with the Nullstellensatz clause `X_i ^ e ∈ (F) + J` replaced by the geometric
base-point-freeness over `L̄`.  The passage between the two is proved in `EmbedMain.lean`
(`EmbedNullstellensatz.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace KLOS.MordellWeil.Height

universe u

/-- The group `A(L)` of `L`-rational points of a group scheme `A` over `L`. -/
abbrev Pts' (L : Type u) [Field L] (A : Over (Spec (.of L))) [GrpObj A] : Type u :=
  Additive (𝟙_ (Over (Spec (.of L))) ⟶ A)

/-- **EXTERNAL (geometric core of `AV-poly`).**  Let `A/L` be an abelian variety, char `L = 0`.
Let `ℒ` be a symmetric ample line bundle (`exists_isAmple_modules_of_isAbelianVariety`,
`isAmple_symmetrize`).  The cube theorem gives `[2]^*ℒ ≅ ℒ^4`
(`nonempty_zpowId_pullback_symmetrize_iso`) and `m^*ℒ ⊗ d^*ℒ ≅ p₁^*ℒ² ⊗ p₂^*ℒ²`
(`pullbackPicardClass_cubeRelation`; `LineBundles.lean`), hence `(m,d)^*(ℒ⊠ℒ) ≅ ℒ²⊠ℒ²`.
Replace `ℒ` by a power `ℒ^k` that is very ample (`exists_immersion_projectiveSpaceOver_of_isAmple`)
and such that `Sym^n H⁰(ℒ^k) → H⁰(ℒ^{nk})` is onto for `n = 2, 4` (Serre vanishing,
Castelnuovo–Mumford).  Let `ι : A ↪ ℙ^N` be the embedding by a basis `s_i` of `H⁰(ℒ^k)`, `Idx` its
index set, `J` (resp. `J₂`) the homogeneous ideal of `ι(A)` (resp. of the Segre image of
`ι(A) × ι(A)`).  Then `[2]^*s_j ∈ H⁰(ℒ^{4k})` is a quartic form `F_j(s)` and
`(m,d)^*(s_i ⊠ s_j) = G_{ij}(s ⊠ s)` is a quadratic form in the Segre coordinates, as the multiplication
maps are onto.  Evaluating at `L`-points (a point of `ℙ^N` is a line, `ι(2x) = [F(ι x)]`) gives the
displayed relations (with scalars `c ≠ 0` from the choice of trivialisations), injectivity of `ι` on
`L`-points follows from `ι` being a closed immersion, and the forms `F_j` (resp. `G_{ij}`) have no common
zero on `V(J)(L̄)` (resp. `V(J₂)(L̄)`) since `[2]^*s_j` generate the line bundle `[2]^*ℒ^k`
(resp. likewise for `(m,d)`): the relation holds on `L̄`-points too, and the image of an
`L̄`-point is a nonzero vector. -/
theorem exists_polynomial_embedding_geometric (L : Type u) [Field L] [CharZero L]
    (A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] :
    ∃ (Idx : Type) (_ : Fintype Idx) (emb : Pts' L A → Projectivization L (Idx → L)),
      Function.Injective emb ∧
      (∃ J : Ideal (MvPolynomial Idx L), (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x, ∀ p ∈ J, eval (emb x).rep p = 0) ∧
        ∃ F : Idx → MvPolynomial Idx L, (∀ j, (F j).IsHomogeneous 4) ∧
          (∀ v : Idx → AlgebraicClosure L, v ≠ 0 → (∀ p ∈ J, aeval v p = 0) →
            ∃ j, aeval v (F j) ≠ 0) ∧
          ∀ x, ∃ c : L, c ≠ 0 ∧ c • (emb (2 • x)).rep = fun j => eval (emb x).rep (F j)) ∧
      (∃ J : Ideal (MvPolynomial (Idx × Idx) L),
        (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x y, ∀ p ∈ J, eval (segreVec (emb x).rep (emb y).rep) p = 0) ∧
        ∃ F : Idx × Idx → MvPolynomial (Idx × Idx) L, (∀ j, (F j).IsHomogeneous 2) ∧
          (∀ v : Idx × Idx → AlgebraicClosure L, v ≠ 0 → (∀ p ∈ J, aeval v p = 0) →
            ∃ j, aeval v (F j) ≠ 0) ∧
          ∀ x y, ∃ c : L, c ≠ 0 ∧
            c • segreVec (emb (x + y)).rep (emb (x - y)).rep =
              fun j => eval (segreVec (emb x).rep (emb y).rep) (F j)) := by
  obtain ⟨Idx, hI, emb, hinj, ⟨J1, hh1, hv1, F1, hF1, ⟨m1, hm1⟩, hr1⟩,
    ⟨J2, hh2, hv2, F2, hF2, ⟨m2, hm2⟩, hr2⟩⟩ := Asm.exists_embedding_ideal A
  exact ⟨Idx, hI, emb, hinj,
    ⟨J1, hh1, hv1, F1, hF1, fun v hv hJ => Asm.exists_aeval_ne_zero_of_X_pow_mem J1 F1 m1 hm1 v hv hJ,
      hr1⟩,
    ⟨J2, hh2, hv2, F2, hF2, fun v hv hJ => Asm.exists_aeval_ne_zero_of_X_pow_mem J2 F2 m2 hm2 v hv hJ,
      hr2⟩⟩

/-- `AV-poly` (the statement of `exists_polynomial_embedding`, with `Pts'` for `Pts`), proved from
the geometric core by the Nullstellensatz `X_pow_mem_of_noCommonZero`. -/
theorem exists_polynomial_embedding_aux (L : Type u) [Field L] [CharZero L]
    (A : Over (Spec (.of L))) [GrpObj A] [IsAbelianVariety L A] :
    ∃ (Idx : Type) (_ : Fintype Idx) (emb : Pts' L A → Projectivization L (Idx → L)),
      Function.Injective emb ∧
      (∃ J : Ideal (MvPolynomial Idx L), (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x, ∀ p ∈ J, eval (emb x).rep p = 0) ∧
        ∃ F : Idx → MvPolynomial Idx L, (∀ j, (F j).IsHomogeneous 4) ∧
          (∃ e : ℕ, ∀ i, (X i : MvPolynomial Idx L) ^ e ∈ Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x, ∃ c : L, c ≠ 0 ∧ c • (emb (2 • x)).rep = fun j => eval (emb x).rep (F j)) ∧
      (∃ J : Ideal (MvPolynomial (Idx × Idx) L),
        (∀ p ∈ J, ∀ n, homogeneousComponent n p ∈ J) ∧
        (∀ x y, ∀ p ∈ J, eval (segreVec (emb x).rep (emb y).rep) p = 0) ∧
        ∃ F : Idx × Idx → MvPolynomial (Idx × Idx) L, (∀ j, (F j).IsHomogeneous 2) ∧
          (∃ e : ℕ, ∀ i, (X i : MvPolynomial (Idx × Idx) L) ^ e ∈ Ideal.span (Set.range F) ⊔ J) ∧
          ∀ x y, ∃ c : L, c ≠ 0 ∧
            c • segreVec (emb (x + y)).rep (emb (x - y)).rep =
              fun j => eval (segreVec (emb x).rep (emb y).rep) (F j)) := by
  obtain ⟨Idx, hI, emb, hinj, ⟨J1, hh1, hv1, F1, hF1, hb1, hr1⟩,
    ⟨J2, hh2, hv2, F2, hF2, hb2, hr2⟩⟩ := exists_polynomial_embedding_geometric L A
  haveI := hI
  exact ⟨Idx, hI, emb, hinj, ⟨J1, hh1, hv1, F1, hF1, X_pow_mem_of_noCommonZero J1 F1 hb1, hr1⟩,
    ⟨J2, hh2, hv2, F2, hF2, X_pow_mem_of_noCommonZero J2 F2 hb2, hr2⟩⟩

end KLOS.MordellWeil.Height

end
