module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.Points

set_option maxSynthPendingDepth 3

/-!
# Node KR-S2 (c): points of the division scheme `J ×_{[ℓ], J, c} Spec A`

For a group scheme `J` over `S = Spec A`, `ℓ : ℕ` and `c ∈ J(A)`, the scheme
`W = pullback [ℓ].left c.left` represents `B ↦ {w ∈ J(B) | w^ℓ = c_B}` (as a functor on
`A`-algebras `B`, i.e. on schemes `Spec B` over `Spec A`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace KLOS.Neron.Spec.Division

variable {A : Type u} [CommRing A] (J : Over (Spec (CommRingCat.of A))) [GrpObj J] (ℓ : ℕ)

/-- Multiplication by `ℓ` on `J`, as a morphism in `Over (Spec A)`. -/
abbrev zmul : J ⟶ J := (𝟙 J) ^ ℓ

variable (c : Sections J)

/-- The division scheme `W_c = J ×_{[ℓ], J, c} Spec A`. -/
abbrev divScheme : Scheme.{u} := pullback (zmul J ℓ).left c.left

/-- Structure map `W_c → Spec A`. -/
abbrev divHom : divScheme J ℓ c ⟶ Spec (CommRingCat.of A) := pullback.snd _ _

theorem divScheme_cond :
    (pullback.fst (zmul J ℓ).left c.left) ≫ (zmul J ℓ).left =
      pullback.snd (zmul J ℓ).left c.left ≫ c.left := pullback.condition

theorem fst_hom : pullback.fst (zmul J ℓ).left c.left ≫ J.hom = divHom J ℓ c := by
  have h1 : (zmul J ℓ).left ≫ J.hom = J.hom := Over.w (zmul J ℓ)
  have h2 : c.left ≫ J.hom = 𝟙 _ := Over.w c
  rw [← h1, ← Category.assoc, pullback.condition, Category.assoc, h2, Category.comp_id]

variable {J ℓ c}

theorem pts_pow_eq {B : Type u} [CommRing B] {ψ : A →+* B} (w : PtsAt J ψ) :
    w ^ ℓ = w ≫ zmul J ℓ := by
  rw [MonObj.comp_pow, Category.comp_id]

theorem ofSection_left {B : Type u} [CommRing B] (ψ : A →+* B) (s : Sections J) :
    (PtsAt.ofSection J ψ s).left = Spec.map (CommRingCat.ofHom ψ) ≫ s.left := by
  have : (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom ψ)) : Over (Spec (CommRingCat.of A)))).left =
      Spec.map (CommRingCat.ofHom ψ) := by
    have := Over.w (CartesianMonoidalCategory.toUnit
      (Over.mk (Spec.map (CommRingCat.ofHom ψ)) : Over (Spec (CommRingCat.of A))))
    simpa using this
  simp [PtsAt.ofSection, this]

/-- Points of the division scheme with values in `Spec B` over `Spec A`, versus `ℓ`-th roots. -/
def divEquiv {B : Type u} [CommRing B] (ψ : A →+* B) :
    {t : Spec (CommRingCat.of B) ⟶ divScheme J ℓ c // t ≫ divHom J ℓ c =
      Spec.map (CommRingCat.ofHom ψ)} ≃
    {w : PtsAt J ψ // w ^ ℓ = PtsAt.ofSection J ψ c} where
  toFun t := ⟨Over.homMk (t.1 ≫ pullback.fst _ _) (by
      simp only [Over.mk_hom, Category.assoc, fst_hom]; exact t.2), by
    rw [pts_pow_eq]
    ext
    simp [ofSection_left, ← t.2, divScheme_cond]⟩
  invFun w := ⟨pullback.lift w.1.left (Spec.map (CommRingCat.ofHom ψ)) (by
      have := congrArg (·.left) w.2
      simp only [pts_pow_eq, ofSection_left, Over.comp_left] at this
      exact this), pullback.lift_snd _ _ _⟩
  left_inv t := by
    apply Subtype.ext
    apply pullback.hom_ext
    · exact pullback.lift_fst _ _ _
    · rw [pullback.lift_snd]; exact t.2.symm
  right_inv w := by
    apply Subtype.ext
    ext
    exact pullback.lift_fst _ _ _

end KLOS.Neron.Spec.Division

end
