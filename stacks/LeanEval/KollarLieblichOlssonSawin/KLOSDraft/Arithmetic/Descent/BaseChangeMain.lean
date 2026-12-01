module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.BaseChangeSections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.NTDTrace

set_option maxSynthPendingDepth 3

/-!
# `baseChange_abelian`: the base change of an abelian scheme to `k₁[X]_f`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  Polynomial TensorProduct KLOS.Neron.Spec

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (f : k[X]) (k₁ : Type u) [Field k₁] [Algebra k k₁]
  (J : Over (Spec (CommRingCat.of (Localization.Away f)))) [GrpObj J]

/-- `J(ιA) ≃* J(inclA)`. -/
def ptsRingEquiv : PtsAt J (ιA f k₁) ≃* PtsAt J (inclA f k₁) :=
  MonoidHom.toMulEquiv (PtsAt.map J (ρ1 f k₁) (ρ1_comp_ιA f k₁))
    (PtsAt.map J (σ1 f k₁) (σ1_comp_inclA f k₁))
    (by
      refine MonoidHom.ext fun x => ?_
      show PtsAt.map J (σ1 f k₁) _ (PtsAt.map J (ρ1 f k₁) _ x) = x
      rw [PtsAt.map_map, PtsAt.map_congr J (σ1_ρ1 f k₁) _ (RingHom.id_comp _) x, PtsAt.map_id])
    (by
      refine MonoidHom.ext fun x => ?_
      show PtsAt.map J (ρ1 f k₁) _ (PtsAt.map J (σ1 f k₁) _ x) = x
      rw [PtsAt.map_map, PtsAt.map_congr J (ρ1_σ1 f k₁) _ (RingHom.id_comp _) x, PtsAt.map_id])

theorem evT_comp_ρ1 (a : k₁) (h : IsUnit (Polynomial.aeval a f))
    (h' : (f.map (algebraMap k k₁)).eval a ≠ 0) :
    (evT f k₁ a h).toRingHom.comp (ρ1 f k₁) = (evalAway (f.map (algebraMap k k₁)) a h').toRingHom := by
  apply A1_ringHom_ext
  · rw [RingHom.comp_assoc, ρ1_comp_ιk]
    ext c
    simp [evT, evalAway, ιk]
  · rw [RingHom.comp_assoc, ρ1_comp_ιA, evT_comp_inclA]
    refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun g => ?_)
    show evalAwayR f a h (algebraMap k[X] _ g) =
      (evalAway (f.map (algebraMap k k₁)) a h') (ιA f k₁ (algebraMap k[X] _ g))
    rw [evalAwayR_algebraMap, ιA_algebraMap]
    simp [evalAway, Polynomial.aeval_def, Polynomial.eval₂_map]

theorem baseChange_abelian_proof [IsAbelianScheme J] :
    ∃ (J' : Over (Spec (CommRingCat.of (Localization.Away (f.map (algebraMap k k₁))))))
      (_ : GrpObj J') (_ : IsAbelianScheme J') (e : Sections J' ≃* Sec f J k₁),
      ∀ (a : k₁) (h : IsUnit (Polynomial.aeval a f))
        (h' : (f.map (algebraMap k k₁)).eval a ≠ 0) (s : Sections J'),
        VanishesAt J' (evalAway (f.map (algebraMap k k₁)) a h').toRingHom s ↔
          Sp f J k₁ a h (e s) = 1 := by
  refine ⟨baseChangeOver (ιA f k₁) J, inferInstance, isAbelianScheme_pullback _ J,
    (sectionsPullback (ιA f k₁) J).trans (ptsRingEquiv f k₁ J), ?_⟩
  intro a h h' s
  set φ := (evalAway (f.map (algebraMap k k₁)) a h').toRingHom with hφ
  have hφι : φ.comp (ιA f k₁) = (evalAwayR f a h).toRingHom := by
    rw [← evT_comp_inclA f k₁ a h, ← ρ1_comp_ιA f k₁, ← RingHom.comp_assoc, evT_comp_ρ1 f k₁ a h h']
  have key : ∀ (ψ : Localization.Away f →+* k₁) (hψ : φ.comp (ιA f k₁) = ψ)
      (y : PtsAt J (φ.comp (ιA f k₁))),
      PtsAt.map J (RingHom.id k₁) ((RingHom.id_comp _).trans hψ) y = 1 ↔ y = 1 := by
    intro ψ hψ y
    subst hψ
    rw [PtsAt.map_id]
  unfold VanishesAt
  rw [← (ptsPullback (ιA f k₁) J φ).map_eq_one_iff, ptsPullback_ofSection,
    ← key _ hφι]
  have : Sp f J k₁ a h ((sectionsPullback (ιA f k₁) J).trans (ptsRingEquiv f k₁ J) s) =
      PtsAt.map J (RingHom.id k₁) ((RingHom.id_comp _).trans hφι)
        (PtsAt.map J φ rfl (sectionsPullback (ιA f k₁) J s)) := by
    show PtsAt.map J (evT f k₁ a h).toRingHom _ (PtsAt.map J (ρ1 f k₁) _ _) = _
    rw [PtsAt.map_map, PtsAt.map_map]
    exact PtsAt.map_congr J (by rw [RingHom.id_comp]; exact evT_comp_ρ1 f k₁ a h h') _ _ _
  rw [this]

end KLOS.Descent
end
