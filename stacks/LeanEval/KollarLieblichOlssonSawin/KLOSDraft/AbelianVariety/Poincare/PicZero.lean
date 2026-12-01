module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.KernelL
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroH0
public import StacksFrontier.AlgebraicGeometry.Cohomology.CechKunneth.KunnethFormula
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.AbelianVariety.Poincare.PicZeroApp

set_option maxSynthPendingDepth 3

/-!
# C-c: `φ_M` is onto `Pic⁰` (Mumford §8 and its Application 1), `blueprint/B-AV-poincare.md`

`Pic⁰(B)` is realised as the translation-invariant classes `{N : t_x^*N ≅ N ∀ x}`.

* `C-c.1` `cohomology_eq_zero_of_translation_invariant`: for such `N` nontrivial, `H^n(B, N) = 0`
  for all `n` (Mumford §8 (vii): `H⁰ = 0` by `N ⊗ (-1)^*N ≅ 𝒪`; then induction on the least `n`
  with `H^n ≠ 0` via `B → B × B → B`, `m^*N ≅ p₁^*N ⊗ p₂^*N` and Künneth
  `Stacks.CechKunneth.kunnethIsoOfAffineDiagonal` (Tag 0BED)).
* `C-c.2` `exists_eq_translate_sub`: for `M` ample and `N` translation-invariant,
  `N ≅ t_y^*M ⊗ M⁻¹` for some `y ∈ B(L)` (Mumford §8 App. 1: apply C-c.1 to the fibres of
  `Q = m^*M ⊗ p₁^*M⁻¹ ⊗ p₂^*(M⁻¹ ⊗ N)`, compare `Rp₁_*` and `Rp₂_*` using cohomology and base
  change; `Rp₂_*Q` is supported on the finite set `K(M)`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.AV

variable {L : Type u} [Field L]

/-- **C-c.1.** A nontrivial translation-invariant line bundle on an abelian variety has no
cohomology. -/
theorem cohomology_eq_zero_of_translation_invariant [IsAlgClosed L] {B : Ob L} [GrpObj B]
    [IsCommMonObj B] [IsAbelianVariety L B] (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls) (hne : N.cls ≠ 0) (n : ℕ) :
    Subsingleton (Stacks.CechKunneth.cohomologyK B.hom N.M n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact subsingleton_cohomologyK_zero N hN hne
    · haveI := sepB (B := B)
      haveI : IsAffineHom (pullback.diagonal (terminal.from B.left)) := inferInstance
      haveI hq : (N.M : B.left.Modules).IsQuasicoherent := by
        haveI := N.inv
        exact Stacks.SheafOfModules.Scheme.isQuasicoherent_of_isInvertible B.left N.M
      have hK : Subsingleton (Stacks.CechKunneth.cohomologyK (pullback.fst B.hom B.hom ≫ B.hom)
          (externalTensorProduct B.hom B.hom N.M N.M) n) :=
        @PicZero.subsingleton_cohomologyK_externalTensorProduct _ _ _ _ B.hom B.hom _ _ N.M N.M hq hq
          _ _ n
          (fun p q hpq => by
            by_cases hp : p < n
            · exact Or.inl (ih p hp)
            · exact Or.inr (ih q (by omega)))
      obtain ⟨e⟩ := nonempty_pullback_mul_iso B N hN
      have hw : (μ[B]).left ≫ B.hom = pullback.fst B.hom B.hom ≫ B.hom := Over.w (μ[B])
      have hK' : Subsingleton (Stacks.CechKunneth.cohomologyK ((μ[B]).left ≫ B.hom)
          ((Scheme.Modules.pullback (μ[B]).left).obj N.M) n) := by
        rw [hw]
        exact @PicZero.subsingleton_cohomologyK_of_iso _ _ _ _ _ _ e n hK
      refine PicZero.subsingleton_cohomologyK_of_retraction
        (CartesianMonoidalCategory.lift (𝟙 B) (CartesianMonoidalCategory.toUnit B ≫ η[B])).left (μ[B]).left B.hom ?_ N.M n
      have hsec : CartesianMonoidalCategory.lift (𝟙 B) (CartesianMonoidalCategory.toUnit B ≫ η[B]) ≫
          μ[B] = 𝟙 B := by
        simpa [translation, MonObj.comp_mul] using translation_one B
      have := congrArg Over.Hom.left hsec
      rwa [Over.comp_left, Over.id_left] at this

/-- **C-c.2.** Every translation-invariant line bundle on an abelian variety is of the form
`t_y^*M ⊗ M⁻¹`, `M` ample, for a rational point `y`. -/
theorem exists_eq_translate_sub [IsAlgClosed L] {B : Ob L} [GrpObj B] [IsCommMonObj B]
    [IsAbelianVariety L B] (M : LineBundle B) (hM : M.IsAmple) (N : LineBundle B)
    (hN : ∀ x : 𝟙_ (Ob L) ⟶ B, N.pbClass (translation B x) = N.cls) :
    ∃ y : 𝟙_ (Ob L) ⟶ B, N.cls = M.pbClass (translation B y) - M.cls :=
  exists_eq_translate_sub_of_vanishing M hM N hN fun R hR hne n =>
    cohomology_eq_zero_of_translation_invariant R hR hne n

end KLOS.AV

end
