module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.Pow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.GlueUnionPB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.LiftProofs.GlueProofs.GlueUnionKer
public import StacksFrontier.AlgebraicGeometry.AmpleLimit.Basic
public import StacksFrontier.AlgebraicGeometry.SectionProduct.PullbackUnitComparisonSection

set_option maxSynthPendingDepth 3

/-!
# Gluing sections on the scheme-theoretic union `Z ∪ W` (H4 helper)

`0 → 𝒪_{Z∪W} → 𝒪_Z ⊕ 𝒪_W → 𝒪_{Z∩W} → 0` twisted by an invertible `L^m`: sections on `Z` and `W`
agreeing on `Z ∩ W` glue (Stacks 09NX; in `StacksDraft`:
`Stacks.AffineClosedUnion.existsUnique_twisted_app_eq_of_inf_eq_bot`, applied on the scheme
`Z ∪ W` with the ideal sheaves of `Z` and `W` in it, whose meet is `⊥`; the scheme-theoretic
intersection is `interSch Z W = Z ×_X W`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.Lift

variable {X : Scheme.{u}}

namespace GU

/-- `resAlong` is the restriction map `tR` on sections over `⊤`. -/
theorem tR_app_top (L : X.Modules) [IsInvertibleModule X L] (m : ℕ)
    {A B : Scheme.{u}} (g : B ⟶ A) (u : A ⟶ X) {k : B ⟶ X} (hk : g ≫ u = k)
    [IsClosedImmersion u] [IsClosedImmersion k] (s : SecAlong u L m) :
    (tR (tensorPowModule X L m) g u hk).app ⊤ s =
      (congrArg (fun ι => SecAlong ι L m) hk).mp (resAlong u g L m s) := by
  subst hk
  refine (congrArg (fun φ : Qm (tensorPowModule X L m) u ⟶ Qm (tensorPowModule X L m) (g ≫ u) =>
    φ.app ⊤ s) (Stacks.AffineClosedUnion.twistedRestrict_eq_unitRestrict g u
      (tensorPowModule X L m))).trans ?_
  unfold resAlong
  rw [Stacks.PullbackUnitComparisonSection.pullbackGlobalSections_eq_pullbackUnit]
  exact Stacks.AffineClosedUnion.unitRestrict_app_apply g u _ (op ⊤) s

end GU

/-- **Gluing on the union** (EXTERNAL; see the module docstring). -/
theorem exists_glue_union (L : X.Modules) [IsInvertibleModule X L] (Z W : Set X) {m : ℕ}
    (sZ : SecAlong (redSubι Z) L m) (sW : SecAlong (redSubι W) L m)
    (hsZW : resZ L m Z W sZ = resW L m Z W sW) :
    ∃ sU : SecAlong (unionι Z W) L m, resUZ L m Z W sU = sZ ∧ resUW L m Z W sU = sW := by
  classical
  have hP : IsPullback (Limits.pullback.fst (redSubι Z) (redSubι W))
      (Limits.pullback.snd (redSubι Z) (redSubι W)) (unionJZ Z W) (unionJW Z W) := by
    refine GU.isPullback_of_mono (unionι Z W) ?_
    rw [unionJZ_ι, unionJW_ι]
    exact IsPullback.of_hasPullback _ _
  have H := GU.isPullback_glue (tensorPowModule X L m) (unionι Z W) (unionJZ Z W) (unionJW Z W)
    _ _ hP (GU.ker_inf_ker_union Z W) (unionJZ_ι Z W) (unionJW_ι Z W)
    (rfl : Limits.pullback.fst (redSubι Z) (redSubι W) ≫ redSubι Z = ιT Z W) (snd_comp_eq Z W)
  have H' := ((H.map (Scheme.Modules.toPresheaf X)).app (Opposite.op ⊤)).map
    (forget AddCommGrpCat)
  have hab : (GU.tR (tensorPowModule X L m) (Limits.pullback.fst (redSubι Z) (redSubι W))
      (redSubι Z) (rfl : _ = ιT Z W)).app ⊤ sZ =
      (GU.tR (tensorPowModule X L m) (Limits.pullback.snd (redSubι Z) (redSubι W))
      (redSubι W) (snd_comp_eq Z W)).app ⊤ sW := by
    have h1 := GU.tR_app_top L m (Limits.pullback.fst (redSubι Z) (redSubι W)) (redSubι Z)
      (rfl : _ = ιT Z W) sZ
    have h2 := GU.tR_app_top L m (Limits.pullback.snd (redSubι Z) (redSubι W)) (redSubι W)
      (snd_comp_eq Z W) sW
    exact h1.trans (hsZW.trans h2.symm)
  obtain ⟨c, hc₁, hc₂⟩ := CategoryTheory.Limits.Types.exists_of_isPullback H' sZ sW hab
  refine ⟨c, ?_, ?_⟩
  · refine Eq.trans ?_ hc₁
    exact (GU.tR_app_top L m (unionJZ Z W) (unionι Z W) (unionJZ_ι Z W) c).symm
  · refine Eq.trans ?_ hc₂
    exact (GU.tR_app_top L m (unionJW Z W) (unionι Z W) (unionJW_ι Z W) c).symm

end KLOS.Link.Lift

end
