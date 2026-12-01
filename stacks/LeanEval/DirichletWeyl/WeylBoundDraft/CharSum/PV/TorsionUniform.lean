module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.FlatStalkTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.TorsionFreeModel
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StalkLocus
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.StageFaithfulnessModules
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricFrobeniusClosedPoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicHigherDirectImageShriekEnd
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekBaseChangeIsogeny
public import StacksFrontier.Topology.Constructible.NormalForm

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Uniform torsion from vanishing rational stalks at closed points

A constructible `ℓ`-adic sheaf `G` on a noetherian Jacobson scheme whose rational stalks vanish at all
closed points is killed by a power of `ℓ`.  Proof: the torsion-free model `G' = ℓᴺ G` (`N` beyond
the torsion bound) has flat levels, so its stalks are free; its rational stalks vanish at closed
points (isogeny), hence so do its level-`0` stalks; the support of the constructible level `0` is
constructible, hence empty by the Jacobson property; so all stalks of `G'` vanish, `G' = 0`, and
`ℓᴺ • 𝟙 G` factors through `G'`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.ZModPrimePower

namespace DirichletWeylBound.CharSum.PV

/-- A nonempty constructible subset of a Jacobson space meets the closed points. -/
theorem _root_.Topology.IsConstructible.inter_closedPoints_nonempty {X : Type*}
    [TopologicalSpace X] [JacobsonSpace X] {s : Set X} (hs : Topology.IsConstructible s)
    (hne : s.Nonempty) : (s ∩ closedPoints X).Nonempty := by
  obtain ⟨t, ht, rfl⟩ := Topology.isConstructible_iff_exists_finset_biUnion_inter_compl.mp hs
  obtain ⟨x, hx⟩ := hne
  simp only [Set.mem_iUnion] at hx
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨hU, -, hV, -⟩ := ht p hp
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints (X := X) (Z := p.1 ∩ p.2ᶜ) ⟨x, hxp⟩
    (hU.isLocallyClosed.inter hV.isClosed_compl.isLocallyClosed)
  exact ⟨y, Set.mem_iUnion₂.2 ⟨p, hp, hy⟩, hyc⟩

/-- The forgetful functor from `ModuleCat.{1} R`, `R : Type`, preserves `1`-small filtered colimits. -/
theorem preservesFilteredColimitsOfSize_forget_moduleCat_one (R : Type) [CommRing R] :
    PreservesFilteredColimitsOfSize.{1, 1} (forget (ModuleCat.{1} R)) := by
  let : PreservesColimits (forget₂ (ModuleCat.{1} R) AddCommGrpCat) :=
    ModuleCat.forget₂PreservesColimitsOfSize.{1, 0, 1, 1} R
  let : PreservesFilteredColimits (forget (ModuleCat.{1} R)) :=
    comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} R) AddCommGrpCat) (forget AddCommGrpCat)
  infer_instance

theorem preservesFilteredColimitsOfSize_forget_moduleCat_zero (R : Type) [CommRing R] :
    PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{1} R)) := by
  have := preservesFilteredColimitsOfSize_forget_moduleCat_one R
  exact preservesFilteredColimitsOfSize_shrink.{0, 1, 0, 1} (forget (ModuleCat.{1} R))

variable {B : BigEtaleSite.{0}} {ℓ : ℕ} [Fact ℓ.Prime]
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))
      (SmallEtale.topology B S.1 S.property)
      (SmallEtale.topology B T.1 T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.1 T.property),
    HasWeakSheafify ((SmallEtale.topology B T.1 T.property).over V)
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.1 T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  {W : B.Scheme} [IsNoetherian W.1]

/-- If the level-`0` stalks of an `ℓ`-adic sheaf vanish at the geometric points
`geometricPointAt w` for all closed points `w` of a Jacobson noetherian `W`, they vanish at every
geometric point. -/
theorem LAdicSheaf.isZero_finiteLevelStalk_zero_of_closedPoints [JacobsonSpace W.1]
    (F : LAdicSheaf B W ℓ)
    (h : ∀ w : closedPoints W.1,
      IsZero (finiteLevelStalk B W ℓ F (Stacks.Frobenius.geometricPointAt W.1 w.1) 0))
    (s : GeometricPoint W.1) : IsZero (finiteLevelStalk B W ℓ F s 0) := by
  by_contra hs
  haveI : IsLocallyNoetherian W.1 := ‹IsNoetherian W.1›.toIsLocallyNoetherian
  haveI : CompactSpace W.1 := ‹IsNoetherian W.1›.toCompactSpace
  haveI : QuasiSeparatedSpace W.1 := IsLocallyNoetherian.quasiSeparatedSpace (X := W.1)
  let R := ZMod (ℓ ^ (0 + 1))
  have : PreservesFilteredColimitsOfSize.{1, 1} (forget (ModuleCat.{1} R)) :=
    preservesFilteredColimitsOfSize_forget_moduleCat_one R
  have hW : ∀ (Z : B.Scheme) (V : SmallEtale B Z.obj Z.property),
      ((SmallEtale.topology B Z.obj Z.property).over V).WEqualsLocallyBijective (ModuleCat.{1} R) :=
    fun Z V => Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0, 1, 1, 0} _ R
  have hcons := isConstructible_support_moduleSheaf.{1, 0, 0} B W (ZMod (ℓ ^ (0 + 1)))
    (F.level 0) (F.constructible 0)
  obtain ⟨x, ⟨t, ht, hnz⟩, hx⟩ := Topology.IsConstructible.inter_closedPoints_nonempty hcons
    ⟨s.hom default, s, rfl, hs⟩
  apply hnz
  have hgp := Stacks.Frobenius.geometricPointAt_liesOver W.1 x
  exact IsZero.of_iso (h ⟨x, hx⟩)
    ((etaleStalkPresheafFunctorIsoOfEqBase B W.1 W.2 (ht.trans hgp.symm)
      (ModuleCat.{1} (ZMod (ℓ ^ (0 + 1))))).app (F.level 0).obj)

/-- A sheaf of `ZMod (ℓ ^ (n + 1))`-modules on the small étale site whose geometric stalks all
vanish is zero (Tag 03PU), for coefficients in a ring of universe `0`. -/
theorem isZero_of_forall_isZero_etaleStalk_zmod (n : ℕ) (T : B.Scheme)
    (F : Sheaf (SmallEtale.topology B T.1 T.property) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))))
    (h : ∀ t : GeometricPoint T.1, IsZero (etaleStalk B T.1 T.property t F.obj)) : IsZero F := by
  let R := ZMod (ℓ ^ (n + 1))
  have hW : ((SmallEtale.topology B T.1 T.property)).WEqualsLocallyBijective (ModuleCat.{1} R) :=
    Stacks.ConstantSheaf.wEqualsLocallyBijective_moduleCat.{0, 1, 1, 0} _ R
  have : PreservesFilteredColimitsOfSize.{1, 1} (forget (ModuleCat.{1} R)) :=
    preservesFilteredColimitsOfSize_forget_moduleCat_one R
  have : PreservesFilteredColimitsOfSize.{0, 0} (forget (ModuleCat.{1} R)) :=
    preservesFilteredColimitsOfSize_forget_moduleCat_zero R
  have hsurj : ∀ t : GeometricPoint T.1, Function.Surjective
      ((etaleStalkPresheafFunctor B T.1 T.property t (ModuleCat.{1} R)).map
        (0 : F ⟶ F).hom) := by
    intro t y
    have hsub : Subsingleton
        ((etaleStalkPresheafFunctor B T.1 T.property t (ModuleCat.{1} R)).obj F.obj) :=
      ModuleCat.subsingleton_of_isZero (h t)
    exact ⟨0, hsub.elim _ _⟩
  have hls := isLocallySurjective_of_surjective_etaleStalkMapOfCoefficients B T.1 T.property
    (ModuleCat.{1} R) (0 : F ⟶ F) hsurj
  have hepi : Epi (0 : F ⟶ F) := by
    have := hls
    exact Sheaf.epi_of_isLocallySurjective _
  refine (IsZero.iff_id_eq_zero F).2 ?_
  refine (cancel_epi (0 : F ⟶ F)).mp ?_
  rw [comp_zero, Category.comp_id]

/-- Isogenous `ℓ`-adic sheaves: if the rational stalk of `F` at `s` vanishes, so does that of the
torsion-free model `ℓᴺ F`. -/
theorem LAdicSheaf.subsingleton_rationalStalkLeft_torsionFreeModel (F : LAdicSheaf B W ℓ) (N : ℕ)
    (s : GeometricPoint W.1) (h : Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ F s)) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ (LAdicSheaf.torsionFreeModel F N) s) := by
  have hc : ((ℓ ^ N : ℕ) : ℚ_[ℓ]) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  have hcomp : LAdicSheaf.rationalStalkMap (LAdicSheaf.toTorsionFreeModel F N) s ∘ₗ
      LAdicSheaf.rationalStalkMap (LAdicSheaf.fromTorsionFreeModel F N) s =
        ((ℓ ^ N : ℕ) : ℚ_[ℓ]) • LinearMap.id := by
    rw [← LAdicSheaf.rationalStalkMap_nsmul_id,
      ← LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel]
    simp only [LAdicSheaf.rationalStalkMap, LAdicSheaf.stalkMap_comp, LinearMap.baseChange_comp]
  have key : ∀ x : LAdicSheaf.rationalStalkLeft B W ℓ (LAdicSheaf.torsionFreeModel F N) s,
      x = 0 := by
    intro x
    have h1 := LinearMap.congr_fun hcomp x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
    rw [Subsingleton.elim (LAdicSheaf.rationalStalkMap (LAdicSheaf.fromTorsionFreeModel F N) s x) 0,
      map_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hc
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- For flat finite-level stalks, a vanishing rational stalk forces rank `0`. -/
theorem LAdicSheaf.isEmpty_flatStalkRank_of_subsingleton (G : LAdicSheaf B W ℓ)
    (s : GeometricPoint W.1)
    (hF : ∀ n, IsPowExact ℓ (n + 1) (finiteLevelStalk B W ℓ G s n))
    (h : Subsingleton (LAdicSheaf.rationalStalkLeft B W ℓ G s)) :
    IsEmpty (Fin (LAdicSheaf.flatStalkRank G s)) := by
  by_contra hne
  obtain ⟨i⟩ := not_isEmpty_iff.1 hne
  let T := LAdicSheaf.flatLevelTrivialization G s hF
  let e := T.stalkEquiv
  let f : LAdicSheaf.stalk B W ℓ G s →ₗ[ℤ_[ℓ]] ℚ_[ℓ] :=
    (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]) ∘ₗ (LinearMap.proj i) ∘ₗ e.toLinearMap
  let x0 := e.symm (Pi.single i 1)
  have hf : f x0 = 1 := by simp [f, x0]
  let g : LAdicSheaf.rationalStalkLeft B W ℓ G s →ₗ[ℤ_[ℓ]] ℚ_[ℓ] :=
    LinearMap.mul' ℤ_[ℓ] ℚ_[ℓ] ∘ₗ TensorProduct.map LinearMap.id f
  have hg : g ((1 : ℚ_[ℓ]) ⊗ₜ x0) = 1 := by simp [g, hf]
  have h0 : ((1 : ℚ_[ℓ]) ⊗ₜ x0 : LAdicSheaf.rationalStalkLeft B W ℓ G s) = 0 :=
    Subsingleton.elim _ _
  rw [h0, map_zero] at hg
  exact zero_ne_one hg

/-- If the level-`0` stalk vanishes, the flat rank is `0`. -/
theorem LAdicSheaf.isEmpty_flatStalkRank_of_isZero (G : LAdicSheaf B W ℓ)
    (s : GeometricPoint W.1)
    (hF : ∀ n, IsPowExact ℓ (n + 1) (finiteLevelStalk B W ℓ G s n))
    (h : IsZero (finiteLevelStalk B W ℓ G s 0)) :
    IsEmpty (Fin (LAdicSheaf.flatStalkRank G s)) := by
  refine ⟨fun i => ?_⟩
  let T := LAdicSheaf.flatLevelTrivialization G s hF
  haveI : Fact (1 < ℓ ^ (0 + 1)) := ⟨by simpa using (Fact.out : ℓ.Prime).one_lt⟩
  haveI : Subsingleton (finiteLevelStalk B W ℓ G s 0) := ModuleCat.subsingleton_of_isZero h
  have hsub : Subsingleton (Fin (LAdicSheaf.flatStalkRank G s) → ZMod (ℓ ^ (0 + 1))) :=
    (T.equiv 0).surjective.subsingleton
  have := hsub.elim (Pi.single i 1) 0
  have h2 := congrFun this i
  simp at h2

/-- If the flat rank is `0`, all finite-level stalks vanish. -/
theorem LAdicSheaf.isZero_finiteLevelStalk_of_isEmpty (G : LAdicSheaf B W ℓ)
    (s : GeometricPoint W.1)
    (hF : ∀ n, IsPowExact ℓ (n + 1) (finiteLevelStalk B W ℓ G s n))
    (h : IsEmpty (Fin (LAdicSheaf.flatStalkRank G s))) (n : ℕ) :
    IsZero (finiteLevelStalk B W ℓ G s n) := by
  let T := LAdicSheaf.flatLevelTrivialization G s hF
  haveI : Subsingleton (finiteLevelStalk B W ℓ G s n) :=
    (T.equiv n).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **Auxiliary form of** for the sheaf itself. -/
theorem LAdicSheaf.exists_pow_smul_id_eq_zero_aux [JacobsonSpace W.1] (G : LAdicSheaf B W ℓ)
    (h : ∀ w : closedPoints W.1, Subsingleton
      (LAdicSheaf.rationalStalkLeft B W ℓ G (Stacks.Frobenius.geometricPointAt W.1 w.1))) :
    ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0 := by
  let N := LAdicSheaf.torsionBound G
  let F' := LAdicSheaf.torsionFreeModel G N
  have hflat : ∀ (s : GeometricPoint W.1) (n : ℕ),
      IsPowExact ℓ (n + 1) (finiteLevelStalk B W ℓ F' s n) := fun s n =>
    LAdicSheaf.isPowExact_finiteLevelStalk F' s n
      (LAdicSheaf.powExact_torsionFreeModel_level G le_rfl n)
  have h0 : ∀ w : closedPoints W.1,
      IsZero (finiteLevelStalk B W ℓ F' (Stacks.Frobenius.geometricPointAt W.1 w.1) 0) :=
    fun w => LAdicSheaf.isZero_finiteLevelStalk_of_isEmpty F' _ (hflat _)
      (LAdicSheaf.isEmpty_flatStalkRank_of_subsingleton F' _ (hflat _)
        (LAdicSheaf.subsingleton_rationalStalkLeft_torsionFreeModel G N _ (h w))) 0
  have hall := LAdicSheaf.isZero_finiteLevelStalk_zero_of_closedPoints F' h0
  have hz : ∀ (s : GeometricPoint W.1) (n : ℕ), IsZero (finiteLevelStalk B W ℓ F' s n) :=
    fun s n => LAdicSheaf.isZero_finiteLevelStalk_of_isEmpty F' s (hflat s)
      (LAdicSheaf.isEmpty_flatStalkRank_of_isZero F' s (hflat s) (hall s)) n
  have hFz : ∀ n, IsZero (F'.level n) := fun n =>
    isZero_of_forall_isZero_etaleStalk_zmod n W (F'.level n) fun t => hz t n
  refine ⟨N, ?_⟩
  rw [← LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel G N]
  have : LAdicSheaf.toTorsionFreeModel G N = 0 :=
    LAdicSheaf.Hom.ext B W ℓ (fun n => (hFz n).eq_of_tgt _ _)
  rw [this, zero_comp]

end DirichletWeylBound.CharSum.PV

end
