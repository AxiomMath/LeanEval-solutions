module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GaloisFiniteTriv

set_option maxSynthPendingDepth 3

/-!
# Torsion of the kernel `Pic(T_K) → Pic(T_{K'})` for `K'/K` algebraic (field-tower form)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace KLOS.Descent

/-- Let `T` be separated and quasi-compact over `k`, and `k ⊆ K ⊆ K'` with `K'/K` algebraic. The
canonical map `h : T_{K'} → T_K` has the property that a class of `Pic(T_K)` pulling back to `0`
along `h` has finite additive order. -/
theorem exists_towerMap_torsion {k K K' : Type u} [Field k] [Field K] [Field K']
    [Algebra k K] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] [Algebra.IsAlgebraic K K']
    {T : Scheme.{u}} (P : T ⟶ Spec (CommRingCat.of k)) [IsSeparated P] [CompactSpace T] :
    ∃ h : pullback P (Spec.map (CommRingCat.ofHom (algebraMap k K'))) ⟶
        pullback P (Spec.map (CommRingCat.ofHom (algebraMap k K))),
      h ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      h ≫ pullback.snd _ _ = pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K')) ∧
      ∀ x : (pullback P (Spec.map (CommRingCat.ofHom (algebraMap k K)))).picardGroup,
        Stacks.SheafOfModules.pullbackPicardHom h x = 0 → IsOfFinAddOrder x := by
  obtain ⟨h, hg, hk, -, hP⟩ := exists_tower_map (K := k) (K' := K') K P (pullback.fst _ _)
    (pullback.snd _ _) (IsPullback.of_hasPullback P (Spec.map (CommRingCat.ofHom (algebraMap k K'))))
  refine ⟨h, hg, hk, fun x hx => ?_⟩
  have : IsSeparated (pullback.snd P (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := inferInstance
  have : QuasiCompact P := inferInstance
  have : CompactSpace ↥(pullback P (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme.{u}) :=
    inferInstance
  exact isOfFinAddOrder_of_pullback_algebraic _ h _ hP x hx

end KLOS.Descent

end
