module

public import Mathlib.RingTheory.TotallySplit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.NonUnit
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.SplitProofs.Leaf1.CompMax

set_option maxSynthPendingDepth 3

/-!
# A maximal ideal avoiding `g` through a `k`-point of the transcendental element `ϑ`
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Split.L1

theorem exists_maximal_avoiding {k C : Type u} [Field k] [Infinite k] [CommRing C] [IsDomain C]
    [Algebra k C] [Algebra.FiniteType k C] (ϑ : C) (hϑ : Transcendental k ϑ) (g : C) (hg : g ≠ 0) :
    ∃ n : Ideal C, n.IsMaximal ∧ g ∉ n ∧ ∃ c : k, ϑ - algebraMap k C c ∈ n := by
  classical
  let R := Localization.Away g
  haveI : IsDomain R := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  haveI : Algebra.FiniteType C R := instFiniteTypeAway g
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := C) inferInstance inferInstance
  have hinj : Function.Injective (algebraMap C R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hg)
  have htr : Transcendental k (algebraMap C R ϑ) := (transcendental_algebraMap_iff hinj).2 hϑ
  obtain ⟨c, hc⟩ := exists_nonunit_sub_algebraMap (algebraMap C R ϑ) htr
  obtain ⟨N, hN, hNle⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap C R ϑ - algebraMap k R c})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  refine ⟨N.comap (algebraMap C R), ?_, ?_, c, ?_⟩
  · haveI : N.IsMaximal := hN
    exact comap_isMaximal_of_finiteType (IsScalarTower.toAlgHom k C R) N
  · intro hmem
    exact hN.ne_top (Ideal.eq_top_of_isUnit_mem N (Ideal.mem_comap.1 hmem)
      (IsLocalization.map_units R (⟨g, Submonoid.mem_powers g⟩ : Submonoid.powers g)))
  · rw [Ideal.mem_comap, map_sub, ← IsScalarTower.algebraMap_apply]
    exact hNle (Ideal.subset_span rfl)

end KLOS.Split.L1

end
