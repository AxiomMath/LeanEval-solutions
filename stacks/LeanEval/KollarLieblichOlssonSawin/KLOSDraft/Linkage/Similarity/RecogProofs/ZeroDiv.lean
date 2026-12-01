module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.SectionOrd
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureHeightOneCorrespondence
public import StacksFrontier.AlgebraicGeometry.NonvanishingOpen.Basic

set_option maxSynthPendingDepth 3

/-!
# Zero sets of sections as unions of prime divisors (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Divisors

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {L : X.Modules}
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

theorem algebraMap_stalkSpecializes {y z : X} (h : y ⤳ z) (a : X.presheaf.stalk z) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.stalkSpecializes h a) =
      algebraMap (X.presheaf.stalk z) X.functionField a := by
  change X.presheaf.stalkSpecializes _ (X.presheaf.stalkSpecializes h a) =
    X.presheaf.stalkSpecializes _ a
  rw [← CategoryTheory.ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

/-- Coordinates of a meromorphic section are compatible with generization. -/
theorem isCoordinateAt_stalkSpecializes {y z : X} (h : y ⤳ z) {s : L.presheaf.stalk (genericPoint X)}
    {a : X.presheaf.stalk z}
    (ha : IsCoordinateAt L z s (algebraMap (X.presheaf.stalk z) X.functionField a)) :
    IsCoordinateAt L y s
      (algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.stalkSpecializes h a)) := by
  obtain ⟨m, hm, hs⟩ := ha
  obtain ⟨W, hzW, e, he⟩ := isTrivializedNear_of_isInvertible L z
  obtain ⟨u, hu, hmu⟩ := exists_isUnit_smul_eq (he z hzW) hm
  have hyW : y ∈ W := h.mem_open W.isOpen hzW
  refine ⟨L.presheaf.stalkSpecializes h m, ?_, ?_⟩
  · rw [hmu, Scheme.Modules.stalkSpecializes_smul, TopCat.Presheaf.germ_stalkSpecializes_apply]
    exact (he y hyW).smul_of_isUnit (hu.map _)
  · have : toGenericStalk L y (L.presheaf.stalkSpecializes h m) = toGenericStalk L z m := by
      unfold toGenericStalk
      rw [← CategoryTheory.ConcreteCategory.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]
    rw [algebraMap_stalkSpecializes, this, hs]

theorem isClosed_zeroSetOf (t : Γ(L, ⊤)) : IsClosed (zeroSetOf L t) := by
  unfold zeroSetOf
  rw [isClosed_compl_iff]
  exact Stacks.NonvanishingOpen.isOpen_nonvanishingLocus X L t

/-- The zero set of a nonzero section is the union of the closures of the codimension-one points
in it (Krull's Hauptidealsatz). -/
theorem zeroSetOf_eq_iUnion {t : Γ(L, ⊤)} (ht : genVal L t ≠ 0) :
    zeroSetOf L t = ⋃ y ∈ {y : CodimOne X | y.1 ∈ zeroSetOf L t}, closure {y.1} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨a, ha⟩ := exists_coordinate_genVal t z
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha.ne_zero ht (by simp)
    have hna : ¬ IsUnit a := (mem_zeroSetOf_iff_of_coordinate ha).1 hz
    obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span {a})
      (J := IsLocalRing.maximalIdeal (X.presheaf.stalk z))
      (Ideal.span_le.mpr (by simpa using hna))
    have hqp : q.IsPrime := hq.isPrime
    have haq : a ∈ q := hq.1.2 (Ideal.subset_span rfl)
    have h1 : q.height = 1 := by
      refine le_antisymm
        (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {a}) q hq) ?_
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      rintro rfl
      exact ha0 (by simpa using haq)
    let q' : {q : Ideal (X.presheaf.stalk z) // q.IsPrime ∧ q.height = 1} := ⟨q, hqp, h1⟩
    let y := Stacks.Chow.intermediatePointOfHeightOnePrime z q'
    have hyz : y ⤳ z := Stacks.Chow.specializes_intermediatePointOfHeightOnePrime z q'
    have hy1 : Order.coheight y = 1 := by
      have := Stacks.Chow.coheight_fromSpecStalk_eq_height z ⟨q, hqp⟩
      rw [h1] at this
      exact this
    have hyZ : y ∈ zeroSetOf L t := by
      rw [mem_zeroSetOf_iff_of_coordinate (isCoordinateAt_stalkSpecializes hyz ha)]
      have hloc := Stacks.Chow.isLocalization_stalk_heightOnePrime z q'
      letI : Algebra (X.presheaf.stalk z) (X.presheaf.stalk y) :=
        (X.presheaf.stalkSpecializes hyz).hom.toAlgebra
      intro hu
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk y) q a).1 hu) haq
    exact Set.mem_iUnion₂.mpr ⟨⟨y, hy1⟩, hyZ, specializes_iff_mem_closure.mp hyz⟩
  · intro z hz
    obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp hz
    exact (isClosed_zeroSetOf t).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hy) hzy

theorem finite_codimOne_mem_zeroSetOf [CompactSpace X] {t : Γ(L, ⊤)} (ht : genVal L t ≠ 0) :
    {y : CodimOne X | y.1 ∈ zeroSetOf L t}.Finite := by
  classical
  have hZ := isClosed_zeroSetOf t
  have hη : genericPoint X ∉ zeroSetOf L t := by
    obtain ⟨a, ha⟩ := exists_coordinate_genVal t (genericPoint X)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact ha.ne_zero ht (by simp)
    exact fun h => (mem_zeroSetOf_iff_of_coordinate ha).1 h (isUnit_iff_ne_zero.2 ha0)
  haveI : IsNoetherian X := {}
  haveI : TopologicalSpace.NoetherianSpace X := inferInstance
  obtain ⟨S, hSfin, hScl, hSirr, hSU⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  let g : Set X → X := fun C => if h : IsIrreducible C then h.genericPoint else genericPoint X
  refine (Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn
    (hSfin.image g)).subset ?_
  intro y hy
  have hy' : y.1 ∈ zeroSetOf L t := hy
  rw [hSU] at hy'
  obtain ⟨C, hC, hyC⟩ := hy'
  have hgen := (hSirr C hC).isGenericPoint_genericPoint (hScl C hC)
  have hcZ : (hSirr C hC).genericPoint ∈ zeroSetOf L t :=
    hSU ▸ ⟨C, hC, hgen.mem⟩
  refine ⟨C, hC, ?_⟩
  simp only [g, dif_pos (hSirr C hC)]
  have hsp : (hSirr C hC).genericPoint ⤳ y.1 := hgen.specializes hyC
  have hle : y.1 ≤ (hSirr C hC).genericPoint := Scheme.le_iff_specializes.mpr hsp
  by_contra hne
  have hlt : y.1 < (hSirr C hC).genericPoint := lt_of_le_not_ge hle fun h' =>
    hne ((hsp.antisymm (Scheme.le_iff_specializes.mp h')).eq)
  have h1 := Order.coheight_add_one_le hlt
  rw [y.2] at h1
  have h0 : Order.coheight (hSirr C hC).genericPoint = 0 := by
    generalize Order.coheight (hSirr C hC).genericPoint = k at h1
    cases k using ENat.recTopCoe with
    | top => simp at h1
    | coe k => 
      have : (k : ℕ∞) + 1 ≤ 1 := h1
      have : k + 1 ≤ 1 := by exact_mod_cast this
      have : k = 0 := by omega
      simp [this]
  have hmax := Order.coheight_eq_zero.mp h0
  have hηle : (hSirr C hC).genericPoint ≤ genericPoint X :=
    Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes trivial)
  have hle2 := hmax hηle
  have heq : (hSirr C hC).genericPoint = genericPoint X :=
    ((Scheme.le_iff_specializes.mp hle2).antisymm (Scheme.le_iff_specializes.mp hηle)).eq
  exact hη (heq ▸ hcZ)

/-- Two nonzero sections of the same invertible sheaf differ by a rational function whose
divisor is the difference of the orders. -/
theorem exists_ratio (S₁ S₂ : Γ(L, ⊤)) (h₁ : genVal L S₁ ≠ 0) (h₂ : genVal L S₂ ≠ 0) :
    ∃ f : X.functionField, f ≠ 0 ∧ ∀ y : X,
      ordAt L (genVal L S₁) y = ordAt L (genVal L S₂) y + X.ord f y := by
  obtain ⟨f, hf, -⟩ := existsUnique_smul_eq (isTrivializedNear_of_isInvertible L (genericPoint X)) h₂
    (s := genVal L S₁)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h₁ (by simpa using hf)
  exact ⟨f, hf0, fun y => by rw [hf, ordAt_smul hf0 h₂, add_comm]⟩

end KLOS.Lsim

end
