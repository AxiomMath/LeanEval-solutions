module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Codimension

set_option maxSynthPendingDepth 3

/-!
# Layer A: the exceptional set `Σ(Y)` and codimension-one points

Dimension facts for points of a locally Noetherian scheme: minimal points correspond to stalks
of dimension zero, and if the zero set of a section avoids `Σ(Y)`, its minimal points have regular local
rings of dimension one. These feed the DVR comparison in `Orbits`.

## Main results
* `KLOS.Lsim.coheight_eq_zero_iff_isMinPt` : coheight zero iff minimal point.
* `KLOS.Lsim.ringKrullDim_stalk_le_one_of_isMinPt` : minimal points of a zero set have stalk dimension `≤ 1`.
* `KLOS.Lsim.one_le_ringKrullDim_stalk` : non-minimal points have stalk dimension `≥ 1`.
* `KLOS.Lsim.minPt_dim_one_regular` : minimal points of `Z(s)` off `Σ(Y)` are regular of dimension one.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

theorem zeroSetOf_eq_supportSet' (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (s : Γ(L, ⊤)) :
    zeroSetOf L s = (Stacks.Chow.zeroSchemeOfSection Y L s).supportSet := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  rw [Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
  ext x
  haveI : Stacks.Ample.IsInvertibleModule Y L := inferInstance
  have := mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x
  simp only [zeroSetOf, Set.mem_compl_iff, this, not_not]

theorem coheight_eq_zero_iff_isMinPt (y : Y) : coheight y = 0 ↔ IsMinPt Set.univ y := by
  rw [coheight_eq_zero]
  constructor
  · intro h
    exact ⟨trivial, fun z _ hz => (hz.antisymm (h hz)).eq⟩
  · rintro ⟨-, h⟩ z hz
    exact (h z trivial hz) ▸ le_rfl

theorem ringKrullDim_stalk_eq_zero_iff [IsLocallyNoetherian Y] (y : Y) :
    ringKrullDim (Y.presheaf.stalk y) = 0 ↔ IsMinPt Set.univ y := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, ← coheight_eq_zero_iff_isMinPt]
  exact_mod_cast Iff.rfl

theorem ringKrullDim_stalk_le_one_of_isMinPt [IsLocallyNoetherian Y] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (s : Γ(L, ⊤)) (y : Y)
    (hy : IsMinPt (zeroSetOf L s) y) : ringKrullDim (Y.presheaf.stalk y) ≤ 1 := by
  haveI : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := ‹_›
  set I := Stacks.Chow.zeroSchemeOfSection Y L s with hI
  have hloc : Stacks.Divisors.IsLocallyPrincipal I := by
    rw [hI, Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
    exact Stacks.Divisors.isLocallyPrincipal_zeroScheme _ _ _
  have hZ : zeroSetOf L s = Set.range I.subschemeι := by
    rw [zeroSetOf_eq_supportSet']; ext x
    rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact Iff.of_eq (congrArg (x ∈ ·) I.range_subschemeι.symm)
  obtain ⟨hyZ, hmin⟩ := hy
  rw [hZ] at hyZ hmin
  obtain ⟨ξ, rfl⟩ := hyZ
  refine AlgebraicGeometry.ringKrullDim_stalk_le_one_of_isLocallyPrincipal I hloc ξ ⟨⟨closure {ξ}, ?_⟩, isGenericPoint_closure⟩
  refine ⟨isIrreducible_singleton.closure, ?_⟩
  intro T hT hle
  obtain ⟨η, hη⟩ := QuasiSober.sober hT.closure isClosed_closure
  have hξT : ξ ∈ closure T := subset_closure (hle (subset_closure rfl))
  have hηξ : η ⤳ ξ := hη.specializes hξT
  have h1 := hmin (I.subschemeι η) ⟨η, rfl⟩ (hηξ.map I.subschemeι.continuous)
  have h2 : η = ξ := I.subschemeι.isClosedEmbedding.injective h1
  subst h2
  intro t ht
  have := hη.def
  rw [← this] at *
  exact (subset_closure ht |> fun h => by rw [← hη.def] at h; exact h)

theorem one_le_ringKrullDim_stalk [IsLocallyNoetherian Y] (y : Y)
    (h : ¬ IsMinPt Set.univ y) : 1 ≤ ringKrullDim (Y.presheaf.stalk y) := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  have : coheight y ≠ 0 := fun h0 => h ((coheight_eq_zero_iff_isMinPt y).1 h0)
  have h1 : (1 : ℕ∞) ≤ coheight y := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 this)
  exact_mod_cast h1

theorem isMinPt_univ_of_specializes_of_ne [IsLocallyNoetherian Y] {y z : Y}
    (hy : ringKrullDim (Y.presheaf.stalk y) = 1) (hzy : z ⤳ y) (hne : z ≠ y) :
    IsMinPt Set.univ z := by
  rw [← ringKrullDim_stalk_eq_zero_iff, AlgebraicGeometry.ringKrullDim_stalk_eq_coheight]
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at hy
  have hlt : y < z := lt_of_le_not_ge (show y ≤ z from hzy) (fun h => hne (hzy.antisymm h).eq)
  have hy' : coheight y = 1 := by exact_mod_cast hy
  have hfin : coheight z < ⊤ := lt_of_le_of_lt (coheight_anti hlt.le) (by rw [hy']; exact ENat.one_lt_top)
  have h2 := coheight_strictAnti hlt hfin
  rw [hy'] at h2
  have h0 : coheight z = 0 := ENat.lt_one_iff_eq_zero.1 h2
  rw [h0]; rfl

theorem minPt_dim_one_regular [IsLocallyNoetherian Y] (L : Y.Modules)
    [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 L] (s : Γ(L, ⊤))
    (h : Disjoint (zeroSetOf L s) (Sigma Y)) (y : Y) (hy : IsMinPt (zeroSetOf L s) y) :
    ringKrullDim (Y.presheaf.stalk y) = 1 ∧ IsRegularLocalRing (Y.presheaf.stalk y) := by
  have hns : y ∉ Sigma Y := Set.disjoint_left.1 h hy.1
  simp only [Sigma, Set.mem_setOf_eq, not_or, not_not] at hns
  have hle := ringKrullDim_stalk_le_one_of_isMinPt L s y hy
  have hge : 1 ≤ ringKrullDim (Y.presheaf.stalk y) := by
    apply one_le_ringKrullDim_stalk
    intro hm
    exact hns.1 ((ringKrullDim_stalk_eq_zero_iff y).2 hm)
  have h1 : ringKrullDim (Y.presheaf.stalk y) = 1 := le_antisymm hle hge
  exact ⟨h1, by by_contra hr; exact hns.2.1 ⟨h1, hr⟩⟩

end KLOS.Lsim

end
