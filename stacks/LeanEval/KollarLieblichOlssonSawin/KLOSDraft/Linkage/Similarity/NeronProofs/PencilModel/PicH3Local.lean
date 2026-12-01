module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.CoreAux
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.FactorialOfSurjective
public import StacksFrontier.RingTheory.UniqueFactorizationDomain.HeightOneOrders
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.PicH3LocalRing

set_option maxSynthPendingDepth 3

/-!
# `PicH3Local`: local factorisation of a rational function at a point of a factorial scheme

If the divisor of `f` near `p` is supported on the prime divisors `T`, then in the factorial local
ring `𝒪_{Y,p}` we have `f = u ∏ π_b^{ord_b f}` with `u` a unit and `π_b` a generator of the height
one prime of `b`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace KLOS.Lsim

/-- Two prime divisors specializing to `p` with the same stalk ideal at `p` coincide. -/
theorem PrimeDivisor.eq_of_stalk_eq {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    {p : Y} {b Z : PrimeDivisor Y} (hb : b.genericPoint ⤳ p) (hZ : Z.genericPoint ⤳ p)
    (h : IdealSheafData.stalk b.idealSheaf p = IdealSheafData.stalk Z.idealSheaf p) : b = Z := by
  have key : ∀ {b Z : PrimeDivisor Y}, b.genericPoint ⤳ p → Z.genericPoint ⤳ p →
      IdealSheafData.stalk b.idealSheaf p = IdealSheafData.stalk Z.idealSheaf p →
      b.genericPoint ⤳ Z.genericPoint := by
    intro b Z hb hZ h
    have e1 := Stacks.Chow.idealStalk_eq_map_stalkSpecializes b.idealSheaf hZ
    have e2 := Stacks.Chow.idealStalk_eq_map_stalkSpecializes Z.idealSheaf hZ
    have hZsupp : Z.genericPoint ∈ Z.support := by
      rw [PrimeDivisor.support_eq_closure]; exact subset_closure rfl
    have hne : IdealSheafData.stalk b.idealSheaf Z.genericPoint ≠ ⊤ := by
      rw [e1, h, ← e2]
      exact fun ht => ((IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mp ht) hZsupp
    have hmem : Z.genericPoint ∈ b.support := by
      by_contra hn
      exact hne ((IdealSheafData.stalk_eq_top_iff_notMem_support _ _).mpr hn)
    rw [PrimeDivisor.support_eq_closure] at hmem
    exact specializes_iff_mem_closure.mpr hmem
  exact PrimeDivisor.genericPoint_injective
    (Specializes.antisymm (key hb hZ h) (key hZ hb h.symm)).eq


/-- The order of a nonzero rational function in the local ring at a prime divisor `Z`, computed in
any ring isomorphic to that local ring over the function field, is `exp` of its order along `Z`. -/
theorem ordFrac_eq_exp_of_ord_eq' {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [Ring.KrullDimLE 1 A] [Algebra A X.functionField] [IsFractionRing A X.functionField]
    (Z : PrimeDivisor X) (e : A ≃+* X.presheaf.stalk Z.genericPoint)
    (he : ∀ a, algebraMap (X.presheaf.stalk Z.genericPoint) X.functionField (e a) =
      algebraMap A X.functionField a)
    {z : X.functionField} (hz : z ≠ 0) {n : ℤ} (hn : X.ord z Z.genericPoint = n) :
    Ring.ordFrac A z = WithZero.exp n := by
  have hcoh : coheight Z.genericPoint = 1 := PrimeDivisor.coheight_genericPoint Z
  have : Ring.KrullDimLE 1 (X.presheaf.stalk Z.genericPoint) :=
    krullDimLE_of_coheight_le hcoh.le
  have ht := Stacks.RingTheory.HeightOneOrders.ordFrac_ringEquiv e he z
  change X.ordHom Z.genericPoint hcoh z = _ at ht
  rw [← ht, (X.ord_eq_iff hcoh hz).mp hn]
  simp [WithZero.exp]

open Classical in
/-- **Local factorisation.** -/
theorem exists_unit_decomp {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (hY : ∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)) (p : Y)
    (T : Finset (PrimeDivisor Y)) (π : PrimeDivisor Y → Y.presheaf.stalk p)
    (hπ : ∀ b ∈ T, b.genericPoint ⤳ p →
      IdealSheafData.stalk b.idealSheaf p = Ideal.span {π b})
    (hπ0 : ∀ b ∈ T, π b ≠ 0)
    (f : Y.functionField) (hf : f ≠ 0)
    (hsupp : ∀ b : PrimeDivisor Y, b.genericPoint ⤳ p → b ∉ T → Y.ord f b.genericPoint = 0) :
    ∃ u : (Y.presheaf.stalk p)ˣ,
      f = algebraMap (Y.presheaf.stalk p) Y.functionField (u : Y.presheaf.stalk p) *
        ∏ b ∈ T.filter (fun b => b.genericPoint ⤳ p),
          (algebraMap (Y.presheaf.stalk p) Y.functionField (π b)) ^ (Y.ord f b.genericPoint) := by
  have : IsIntegrallyClosed (Y.presheaf.stalk p) := by
    have := hY p
    infer_instance
  have : IsNoetherianRing (Y.presheaf.stalk p) := inferInstance
  have : IsFractionRing (Y.presheaf.stalk p) Y.functionField := inferInstance
  refine exists_unit_decomp_of_ordFrac (T.filter (fun b => b.genericPoint ⤳ p)) π
    (fun b => Y.ord f b.genericPoint) ?_ ?_ f hf ?_
  · intro b hb
    exact hπ0 b (Finset.mem_filter.mp hb).1
  · intro b hb
    obtain ⟨hbT, hbs⟩ := Finset.mem_filter.mp hb
    rw [← hπ b hbT hbs, PrimeDivisor.stalk_idealSheaf_eq_divisorIdealAt b hbs]
    haveI : (IsLocalRing.maximalIdeal (Y.presheaf.stalk b.genericPoint)).IsPrime := inferInstance
    exact Ideal.comap_isPrime _ _
  · intro q hq
    haveI := q.isPrime
    obtain ⟨Z, hZx, -, hZq, e, he⟩ :=
      exists_primeDivisor_stalk_eq_of_height_eq_one Y p q.asIdeal hq ⊤ trivial
    letI : IsDiscreteValuationRing
        (Localization.subalgebra.ofField Y.functionField _
          q.asIdeal.primeCompl_le_nonZeroDivisors) :=
      Stacks.RingTheory.HeightOneOrders.isDiscreteValuationRing_of_height_eq_one q.asIdeal hq _
    have hfZ := ordFrac_eq_exp_of_ord_eq' Z e he hf (n := Y.ord f Z.genericPoint) rfl
    rw [hfZ]
    have hiff : ∀ b ∈ T.filter (fun b => b.genericPoint ⤳ p),
        Ideal.span {π b} = q.asIdeal ↔ b = Z := by
      intro b hb
      obtain ⟨hbT, hbs⟩ := Finset.mem_filter.mp hb
      constructor
      · intro h
        exact PrimeDivisor.eq_of_stalk_eq hbs hZx ((hπ b hbT hbs).trans (h.trans hZq.symm))
      · rintro rfl
        rw [← hπ b hbT hbs, hZq]
    by_cases hZT : Z ∈ T.filter (fun b => b.genericPoint ⤳ p)
    · rw [Finset.prod_eq_single Z]
      · rw [if_pos ((hiff Z hZT).mpr rfl)]
      · intro b hb hne
        rw [if_neg (fun h => hne ((hiff b hb).mp h))]
      · intro h; exact absurd hZT h
    · rw [Finset.prod_eq_one]
      · rw [hsupp Z hZx (fun h => hZT (Finset.mem_filter.mpr ⟨h, hZx⟩))]
        simp
      · intro b hb
        rw [if_neg (fun h => hZT (by rw [← (hiff b hb).mp h]; exact hb))]

end KLOS.Lsim

end
