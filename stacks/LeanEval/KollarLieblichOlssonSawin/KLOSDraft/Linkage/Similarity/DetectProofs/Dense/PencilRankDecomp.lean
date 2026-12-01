module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Sigma
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.Decomposition
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeRegularSection
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic

set_option maxSynthPendingDepth 3

/-!
# Decomposition of the zero scheme of a section on a factorial scheme, and its pullback to a curve

Helpers for `fibre_relation` (`PencilRank.lean`).

* `zeroScheme_eq_prod`: on an integral noetherian scheme with UFD stalks, the zero scheme of a
  nonzero section of an invertible module whose zero set is covered by prime divisors `D i` is
  `∏ (D i).idealSheaf ^ a i` (Stacks 0BCP).
* `zeroScheme_eq_pow`: same for a single prime divisor.
* `length_comap_prod`: the length of `𝒪_{C,y} / (pullback of ∏ I_i ^ a_i)` is `Σ a_i · i_y(D_i, C)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]

/-- **Leaf A1.** -/
theorem zeroScheme_eq_prod (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    {ι : Type*} (D : ι → PrimeDivisor Y) (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (hcov : zeroSetOf M t ⊆ ⋃ i, closure {(D i).genericPoint}) :
    ∃ a : ι →₀ ℕ, Stacks.Divisors.zeroScheme Y M t = a.prod fun i n => (D i).idealSheaf ^ n := by
  have hI := AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := Y) M t ht
  refine AlgebraicGeometry.exists_finsupp_eq_prod_of_support_cover _ hI
    (fun i => (D i).idealSheaf)
    (fun i => ⟨(D i).integral, PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY (D i)⟩) ?_
  intro x hx
  have hx' : x ∈ zeroSetOf M t := by
    haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M := ‹_›
    rw [KLOS.Lsim.zeroSetOf_eq_supportSet', Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
    exact hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov hx')
  refine ⟨i, ?_⟩
  have := (D i).support_eq_closure
  show x ∈ (D i).support
  rw [this]; exact hi

/-- **Leaf A1'.** -/
theorem zeroScheme_eq_pow (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (D : PrimeDivisor Y) (M : Y.Modules)
    [AlgebraicGeometry.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] (t : Γ(M, ⊤)) (ht : t ≠ 0)
    (hcov : zeroSetOf M t ⊆ closure {D.genericPoint}) :
    ∃ μ : ℕ, Stacks.Divisors.zeroScheme Y M t = D.idealSheaf ^ μ := by
  have hI := AlgebraicGeometry.isEffectiveCartierDivisor_zeroScheme_of_ne_zero (X := Y) M t ht
  refine AlgebraicGeometry.exists_pow_eq_of_supportSet_subset _ _ hI D.integral
    (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY D) ?_
  intro x hx
  have hx' : x ∈ zeroSetOf M t := by
    haveI : SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M := ‹_›
    rw [KLOS.Lsim.zeroSetOf_eq_supportSet', Stacks.Chow.zeroSchemeOfSection_eq_zeroScheme]
    exact hx
  show x ∈ D.support
  rw [D.support_eq_closure]; exact hcov hx'


end

section

variable {Y C : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
  [IsIntegral C] [IsLocallyNoetherian C]

/-- **Leaf A4.** -/
theorem length_comap_prod (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y))
    (g : C ⟶ Y) [IsClosedImmersion g] {ι : Type*} (D : ι → PrimeDivisor Y) (a : ι →₀ ℕ)
    (hD : ∀ i, g (genericPoint C) ∉ closure {(D i).genericPoint})
    (y : C) (hy : Order.coheight y = 1) :
    (Module.length (C.presheaf.stalk y)
        (C.presheaf.stalk y ⧸ IdealSheafData.stalk ((a.prod fun i n => (D i).idealSheaf ^ n).comap g) y)).toNat =
      ∑ i ∈ a.support, a i * (KLOS.intersMult g y (D i).genericPoint).toNat := by
  classical
  choose f hf using fun i : ι =>
    exists_stalk_eq_span_of_isEffectiveCartierDivisor
      (PrimeDivisor.isEffectiveCartierDivisor_idealSheaf hY (D i)) (g y)
  have hst : IdealSheafData.stalk ((a.prod fun i n => (D i).idealSheaf ^ n).comap g) y =
      Ideal.span {∏ i ∈ a.support, ((g.stalkMap y).hom (f i)) ^ a i} := by
    rw [IdealSheafData.stalk_comap, Finsupp.prod, stalk_finsetProd_pow,
      show Ideal.map (g.stalkMap y).hom
          (∏ i ∈ a.support, IdealSheafData.stalk (D i).idealSheaf (g y) ^ a i) =
        ∏ i ∈ a.support, (IdealSheafData.stalk (D i).idealSheaf (g y) ^ a i).map
          (g.stalkMap y).hom from map_prod (Ideal.mapHom _) _ _]
    simp_rw [Ideal.map_pow, fun i => (hf i).1, Ideal.map_span, Set.image_singleton,
      Ideal.span_singleton_pow]
    rw [Ideal.prod_span_singleton]
  have : Ring.KrullDimLE 1 (C.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  rw [hst]
  have h1 : Module.length (C.presheaf.stalk y)
      (C.presheaf.stalk y ⧸ Ideal.span {∏ i ∈ a.support, ((g.stalkMap y).hom (f i)) ^ a i}) =
      Ring.ord _ (∏ i ∈ a.support, ((g.stalkMap y).hom (f i)) ^ a i) := rfl
  rw [h1]
  have h2 := ord_finsetProd_pow_toNat a.support (fun i => (g.stalkMap y).hom (f i)) (fun i => a i)
    fun i _ => stalkMap_ne_zero_of_notMem g y (D i) (hD i) _ (hf i).1
  have h3 : ∀ i, KLOS.intersMult g y (D i).genericPoint = Ring.ord _ ((g.stalkMap y).hom (f i)) :=
    fun i => intersMult_eq_ord g y (D i) _ (hf i).1
  simp_rw [h3]
  exact_mod_cast h2

end

end KLOS.Lsim.Dense.Rk

end
