module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.BertiniApplyRestrict
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFactorization
public import StacksFrontier.AlgebraicGeometry.Chow.TensorZeroScheme.ZeroSchemeVanishing
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer

set_option maxSynthPendingDepth 3

/-!
# `Z(f) ∩ Z(g)` is the zero scheme of `g|_{Z(f)}` inside `Z(f)`

For `g = Σ ℓᵢ bᵢ`, the base scheme `B = Z(f) ×_X Z(g)` is isomorphic over `Z(f)` to the zero scheme
`Mo.Zhyp f ℓ` of the restricted section `ιf^* e(g) = Σ ℓᵢ s'ᵢ` (universal property of the zero
scheme, `Stacks ... pullbackSection_eq_zero_iff_factorsThrough_zeroScheme`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

/-- The section `Σ ℓᵢ bᵢ` of `L κ E`. -/
abbrev VeryAmpleModel.comb (Mo : VeryAmpleModel S E) (ℓ : Fin (Mo.N + 1) → κ) : L κ E :=
  ∑ i, ℓ i • Mo.b i

theorem VeryAmpleModel.bertiniBase_hyperplaneSection_eq (Mo : VeryAmpleModel S E) (f : L κ E)
    (ℓ : Fin (Mo.N + 1) → κ) :
    KLOS.hyperplaneSection ((Mo.Zf f).subschemeι ≫ S.g) (Mo.restrSec f) ℓ =
      pullbackGlobalSections (Mo.Zf f).subschemeι Mo.M (Mo.e (Mo.comb ℓ)) := by
  simp only [KLOS.hyperplaneSection, VeryAmpleModel.comb, map_sum, Mo.e_smul,
    AlgebraicGeometry.SectionsEqualizer.pullbackGlobalSections_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- A morphism to `Z(f)` factors through `Z(f) ∩ Z(g)` iff its composite to `X` factors
through `Z(g)`. -/
theorem VeryAmpleModel.bertiniBase_factors_iff (Mo : VeryAmpleModel S E) (f : L κ E)
    (ℓ : Fin (Mo.N + 1) → κ) {T : Scheme.{u}} (h : T ⟶ (Mo.Zf f).subscheme) :
    (∃ a : T ⟶ (Mo.Zhyp f ℓ).subscheme, a ≫ (Mo.Zhyp f ℓ).subschemeι = h) ↔
      ∃ b : T ⟶ (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).subscheme,
        b ≫ (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).subschemeι = h ≫ (Mo.Zf f).subschemeι := by
  rw [← pullbackSection_eq_zero_iff_factorsThrough_zeroScheme,
    ← pullbackSection_eq_zero_iff_factorsThrough_zeroScheme,
    Stacks.Divisors.pullbackGlobalSections_comp_eq_zero_iff,
    Mo.bertiniBase_hyperplaneSection_eq]

theorem VeryAmpleModel.base_iso (Mo : VeryAmpleModel S E) (f : L κ E)
    (ℓ : Fin (Mo.N + 1) → κ) :
    ∃ φ : Mo.base f (Mo.comb ℓ) ≅ (Mo.Zhyp f ℓ).subscheme,
      φ.hom ≫ (Mo.Zhyp f ℓ).subschemeι = Limits.pullback.fst _ _ := by
  unfold SheafModel.base
  obtain ⟨a, ha⟩ := (Mo.bertiniBase_factors_iff f ℓ
    (Limits.pullback.fst (Mo.Zf f).subschemeι
      (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).subschemeι)).2
    ⟨Limits.pullback.snd _ _, Limits.pullback.condition.symm⟩
  obtain ⟨b, hb⟩ := (Mo.bertiniBase_factors_iff f ℓ (Mo.Zhyp f ℓ).subschemeι).1 ⟨𝟙 _, by simp⟩
  let ψ : (Mo.Zhyp f ℓ).subscheme ⟶ Limits.pullback (Mo.Zf f).subschemeι
      (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).subschemeι :=
    Limits.pullback.lift (Mo.Zhyp f ℓ).subschemeι b hb.symm
  have hψ1 : ψ ≫ Limits.pullback.fst _ _ = (Mo.Zhyp f ℓ).subschemeι :=
    Limits.pullback.lift_fst _ _ _
  have hψ2 : ψ ≫ Limits.pullback.snd _ _ = b := Limits.pullback.lift_snd _ _ _
  refine ⟨⟨a, ψ, ?_, ?_⟩, ha⟩
  · apply Limits.pullback.hom_ext
    · rw [Category.assoc, hψ1, ha, Category.id_comp]
    · rw [← cancel_mono (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).subschemeι, ]
      simp only [Category.assoc, Category.id_comp]
      rw [reassoc_of% hψ2, hb, reassoc_of% ha, Limits.pullback.condition]
  · rw [← cancel_mono (Mo.Zhyp f ℓ).subschemeι, Category.assoc, ha, hψ1, Category.id_comp]

/-- Composing with an isomorphism does not change the set-theoretic image. -/
theorem bertiniBase_range_eq {A B Y : Scheme.{u}} (φ : A ≅ B) {p : A ⟶ Y} {q : B ⟶ Y}
    (h : φ.hom ≫ q = p) : Set.range q = Set.range p := by
  subst h
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨φ.inv z, by rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply φ.inv]; simp⟩
  · rintro ⟨z, rfl⟩
    exact ⟨φ.hom z, by rw [Scheme.Hom.comp_apply]⟩

/-- A point of `Z(f)` lies in `Z(f) ∩ Z(g)` iff its image lies in `Z(g)`. -/
theorem VeryAmpleModel.mem_support_Zhyp_iff (Mo : VeryAmpleModel S E) (f : L κ E)
    (ℓ : Fin (Mo.N + 1) → κ) (η : (Mo.Zf f).subscheme) :
    η ∈ (Mo.Zhyp f ℓ).support ↔
      (Mo.Zf f).subschemeι.base η ∈ (zeroScheme X Mo.M (Mo.e (Mo.comb ℓ))).support := by
  obtain ⟨φ, hφ⟩ := Mo.base_iso f ℓ
  have h1 := bertiniBase_range_eq φ hφ
  have h2 := Set.ext_iff.mp (h1.trans (Scheme.Pullback.range_fst _ _)) η
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, ← Scheme.IdealSheafData.range_subschemeι,
    ← Scheme.IdealSheafData.range_subschemeι]
  exact h2

end KLOS

end
