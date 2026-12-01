module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.MeromorphicOrder
public import StacksFrontier.AlgebraicGeometry.Chow.ChernComponent.Trivialization

set_option maxSynthPendingDepth 3

/-!
# Orders of vanishing of global sections of invertible sheaves (helpers for `Recog.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order Stacks.Divisors

universe u

namespace KLOS.Lsim

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (L : X.Modules)
  [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- The generic value of a global section. -/
def genVal (t : Γ(L, ⊤)) : L.presheaf.stalk (genericPoint X) :=
  L.presheaf.germ ⊤ (genericPoint X) trivial t

open Classical in
/-- The order of vanishing at a point `y` of a meromorphic section `s ∈ L_η`. -/
def ordAt (s : L.presheaf.stalk (genericPoint X)) (y : X) : ℤ :=
  if h : ∃ a : X.functionField, IsCoordinateAt L y s a then X.ord h.choose y else 0

variable {L}

theorem ordAt_eq {s : L.presheaf.stalk (genericPoint X)} {y : X}
    {a : X.functionField} (ha : IsCoordinateAt L y s a) :
    ordAt L s y = X.ord a y := by
  have h : ∃ a : X.functionField, IsCoordinateAt L y s a := ⟨a, ha⟩
  have hL := isTrivializedNear_of_isInvertible L y
  exact (dite_eq_left h).trans (ord_eq_ord_of_isCoordinateAt hL h.choose_spec ha)

/-- Powers of an invertible sheaf are invertible (in the spelling used by `ordAt`). -/
instance isInvertible_tpow_ordAt (n : ℕ) :
    SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (tpow X L n) := by
  unfold tpow
  infer_instance

/-- `ordAt` is additive under rescaling by a nonzero rational function. -/
theorem ordAt_smul {c : X.functionField} (hc : c ≠ 0) {s : L.presheaf.stalk (genericPoint X)}
    (hs : s ≠ 0) (y : X) : ordAt L (c • s) y = X.ord c y + ordAt L s y := by
  obtain ⟨a, m, hm, hsa⟩ := exists_isCoordinateAt (isTrivializedNear_of_isInvertible L y) s
  rw [ordAt_eq ⟨m, hm, hsa⟩,
    ordAt_eq (a := c * a) ⟨m, hm, by rw [hsa, smul_smul]⟩]
  exact X.ord_mul hc (IsCoordinateAt.ne_zero ⟨m, hm, hsa⟩ hs)

/-- Every global section has a coordinate in the local ring at every point. -/
theorem exists_coordinate_genVal (t : Γ(L, ⊤)) (y : X) :
    ∃ a : X.presheaf.stalk y,
      IsCoordinateAt L y (genVal L t) (algebraMap (X.presheaf.stalk y) X.functionField a) := by
  obtain ⟨W, hyW, t0, ht0⟩ := isTrivializedNear_of_isInvertible L y
  obtain ⟨a, ha⟩ := (ht0 y hyW).surjective (L.presheaf.germ ⊤ y trivial t)
  refine ⟨a, L.presheaf.germ W y hyW t0, ht0 y hyW, ?_⟩
  have h1 : a • L.presheaf.germ W y hyW t0 = L.presheaf.germ ⊤ y trivial t := ha
  have h2 := congrArg (toGenericStalk L y) h1
  rw [toGenericStalk_smul, toGenericStalk_germ hyW (genericPoint_mem_of_mem hyW),
    toGenericStalk_germ (W := ⊤) (Set.mem_univ _) (Set.mem_univ _)] at h2
  rw [toGenericStalk_germ hyW (genericPoint_mem_of_mem hyW)]
  exact h2.symm

/-- The germ at `y` of a section is the coordinate times the basis. -/
theorem germ_eq_of_coordinate {t : Γ(L, ⊤)} {y : X} {a : X.presheaf.stalk y}
    (h : IsCoordinateAt L y (genVal L t) (algebraMap (X.presheaf.stalk y) X.functionField a)) :
    ∃ m : L.presheaf.stalk y, IsStalkBasis L y m ∧ L.presheaf.germ ⊤ y trivial t = a • m := by
  obtain ⟨m, hm, hsa⟩ := h
  refine ⟨m, hm, ?_⟩
  obtain ⟨b, hb⟩ := hm.surjective (L.presheaf.germ ⊤ y trivial t)
  have hb' : b • m = L.presheaf.germ ⊤ y trivial t := hb
  have h2 : algebraMap (X.presheaf.stalk y) X.functionField b • toGenericStalk L y m =
      algebraMap (X.presheaf.stalk y) X.functionField a • toGenericStalk L y m := by
    rw [← toGenericStalk_smul, hb', ← hsa, genVal, toGenericStalk_germ (W := ⊤) (Set.mem_univ _) (Set.mem_univ _)]
  have h3 := (hm.toGenericStalk (isTrivializedNear_of_isInvertible L y)).injective h2
  rw [← hb', IsFractionRing.injective (X.presheaf.stalk y) X.functionField h3]

/-- At a height-one point, the order of a nonzero element of the local ring is the length of the
quotient by it. -/
theorem ord_algebraMap_stalk {y : X} (hy : coheight y = 1) {a : X.presheaf.stalk y}
    (ha : a ≠ 0) :
    ∃ n : ℕ, Ring.ord (X.presheaf.stalk y) a = n ∧
      X.ord (algebraMap (X.presheaf.stalk y) X.functionField a) y = n := by
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y) := krullDimLE_of_coheight_le hy.le
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp
    (Ring.ord_ne_top (a := a) (mem_nonZeroDivisors_iff_ne_zero.mpr ha))
  refine ⟨n, hn.symm, ?_⟩
  refine (X.ord_eq_iff hy ((map_ne_zero_iff _
    (IsFractionRing.injective (X.presheaf.stalk y) X.functionField)).mpr ha)).mpr ?_
  show Ring.ordFrac (X.presheaf.stalk y) _ = _
  rw [Ring.ordFrac_eq_ord _ ha]
  exact Ring.ordMonoidWithZeroHom_eq_coe _ (mem_nonZeroDivisors_iff_ne_zero.mpr ha) hn.symm

theorem ord_algebraMap_stalk_nonneg (y : X) (a : X.presheaf.stalk y) :
    0 ≤ X.ord (algebraMap (X.presheaf.stalk y) X.functionField a) y := by
  by_cases hy : coheight y = 1
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · obtain ⟨n, -, hn⟩ := ord_algebraMap_stalk hy ha
      rw [hn]; exact Int.natCast_nonneg n
  · simp [hy]

theorem ordAt_genVal_nonneg (t : Γ(L, ⊤)) (y : X) : 0 ≤ ordAt L (genVal L t) y := by
  obtain ⟨a, ha⟩ := exists_coordinate_genVal t y
  rw [ordAt_eq ha]
  exact ord_algebraMap_stalk_nonneg y a

/-- A point is in the zero set iff the coordinate of the section there is a non-unit. -/
theorem mem_zeroSetOf_iff_of_coordinate {t : Γ(L, ⊤)} {y : X} {a : X.presheaf.stalk y}
    (h : IsCoordinateAt L y (genVal L t) (algebraMap (X.presheaf.stalk y) X.functionField a)) :
    y ∈ zeroSetOf L t ↔ ¬ IsUnit a := by
  obtain ⟨m, hm, hgerm⟩ := germ_eq_of_coordinate h
  have hm' : m ∉ Stacks.ModuleStalk.maximalSmul L y :=
    Stacks.SectionProduct.notMem_maximalSmul_of_generates L y fun w => by
      obtain ⟨r, hr⟩ := hm.surjective w
      exact ⟨r, hr.symm⟩
  rw [zeroSetOf, Set.mem_compl_iff, Stacks.Ample.mem_nonvanishingLocus_iff, not_not]
  change L.presheaf.germ ⊤ y trivial t ∈ _ ↔ _
  rw [hgerm, Stacks.ModuleStalk.smul_mem_maximalSmul_iff]
  tauto

/-- A section not vanishing at some point has nonzero generic value. -/
theorem genVal_ne_zero_of_notMem_zeroSetOf {t : Γ(L, ⊤)} {y : X} (hy : y ∉ zeroSetOf L t) :
    genVal L t ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_coordinate_genVal t y
  have hu : IsUnit a := by
    by_contra hna
    exact hy ((mem_zeroSetOf_iff_of_coordinate ha).mpr hna)
  obtain ⟨m, hm, hsa⟩ := ha
  have hb := (hm.smul_of_isUnit hu).toGenericStalk (isTrivializedNear_of_isInvertible L y)
  rw [toGenericStalk_smul, ← hsa] at hb
  intro h0
  rw [h0] at hb
  exact one_ne_zero (hb.injective (a₁ := (1 : X.functionField)) (a₂ := 0) (by simp))

/-- For a nonzero section, a codimension-one point is in the zero set iff the order is positive. -/
theorem ordAt_pos_iff_mem_zeroSetOf {t : Γ(L, ⊤)} (ht : genVal L t ≠ 0) (y : CodimOne X) :
    0 < ordAt L (genVal L t) y.1 ↔ y.1 ∈ zeroSetOf L t := by
  obtain ⟨a, ha⟩ := exists_coordinate_genVal t y.1
  have ha0 : a ≠ 0 := by
    intro h
    exact (ha.ne_zero ht) (by simp [h])
  have hy : coheight y.1 = 1 := y.2
  rw [mem_zeroSetOf_iff_of_coordinate ha, ordAt_eq ha]
  obtain ⟨n, hn, hn'⟩ := ord_algebraMap_stalk hy ha0
  rw [hn']
  have : Ring.KrullDimLE 1 (X.presheaf.stalk y.1) := krullDimLE_of_coheight_le hy.le
  constructor
  · intro hpos hu
    rw [Ring.ord_of_isUnit hu] at hn
    have : n = 0 := by exact_mod_cast hn.symm
    omega
  · intro hnu
    have hlen : 0 < Module.length (X.presheaf.stalk y.1)
        (X.presheaf.stalk y.1 ⧸ Ideal.span {a}) := by
      haveI : Nontrivial (X.presheaf.stalk y.1 ⧸ Ideal.span {a}) := by
        rw [Ideal.Quotient.nontrivial_iff]
        rwa [Ne, Ideal.span_singleton_eq_top]
      exact Module.length_pos
    have h2 : (0 : ℕ∞) < n := hn ▸ hlen
    exact_mod_cast (by exact_mod_cast h2 : 0 < n)

end KLOS.Lsim

end
