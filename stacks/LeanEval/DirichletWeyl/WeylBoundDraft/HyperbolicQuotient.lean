module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.HyperbolicQuotient

open Complex MeasureTheory Matrix.SpecialLinearGroup
open scoped MatrixGroups Pointwise ENNReal NNReal

abbrev SL2 := SL(2, ℤ)

instance countableSL2 : Countable SL2 := Function.Injective.countable
  (f := fun g : SL2 => (g 0 0, g 0 1, g 1 0, g 1 1)) (by
    intro g h he
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> grind)

/-- The genuine effective image of the modular action, so that the center is removed. -/
def effectiveSubgroup : Subgroup (Equiv.Perm UpperHalfPlane) :=
  (MulAction.toPermHom SL2 UpperHalfPlane).range

abbrev EffectiveModular := effectiveSubgroup

def effectiveProjection : SL2 →* EffectiveModular :=
  (MulAction.toPermHom SL2 UpperHalfPlane).rangeRestrict

@[simp] theorem effectiveProjection_smul (g : SL2) (z : UpperHalfPlane) :
    effectiveProjection g • z = g • z := rfl

theorem effectiveProjection_surjective : Function.Surjective effectiveProjection :=
  MonoidHom.rangeRestrict_surjective _

instance countableEffectiveModular : Countable EffectiveModular :=
  Function.Surjective.countable effectiveProjection_surjective

instance sl2Invariant : SMulInvariantMeasure SL2 UpperHalfPlane volume where
  measure_preimage_smul g s hs := by
    exact measure_preimage_smul volume (g : GL (Fin 2) ℝ) s

instance effectiveMeasurable : MeasurableConstSMul EffectiveModular UpperHalfPlane where
  measurable_const_smul g := by
    obtain ⟨a, rfl⟩ := effectiveProjection_surjective g
    change Measurable (fun z : UpperHalfPlane => a • z)
    exact (continuous_const_smul (a : GL (Fin 2) ℝ)).measurable

instance effectiveInvariant : SMulInvariantMeasure EffectiveModular UpperHalfPlane volume where
  measure_preimage_smul g s hs := by
    obtain ⟨a, rfl⟩ := effectiveProjection_surjective g
    exact measure_preimage_smul volume a s

@[simp] theorem effectiveProjection_neg (g : SL2) :
    effectiveProjection (-g) = effectiveProjection g := by
  apply Subtype.ext
  apply Equiv.ext
  intro z
  exact ModularGroup.SL_neg_smul g z

theorem volume_eq_zero_of_coe_image {s : Set UpperHalfPlane}
    (h : volume (UpperHalfPlane.coe '' s) = 0) : volume s = 0 := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  exact setLIntegral_measure_zero _ _ h

theorem complex_vertical_null (a : ℝ) : volume {z : ℂ | z.re = a} = 0 := by
  have h := Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv
    ({a} ×ˢ (Set.univ : Set ℝ))
  simpa [Set.preimage, Measure.volume_eq_prod, Measure.prod_prod] using h

theorem boundary_null : volume (ModularGroup.fd \ ModularGroup.fdo) = 0 := by
  apply volume_eq_zero_of_coe_image
  apply measure_mono_null (t := Metric.sphere (0 : ℂ) 1 ∪
    {z : ℂ | z.re = 1/2} ∪ {z : ℂ | z.re = -(1/2)})
  · rintro z ⟨w, ⟨hw, hn⟩, rfl⟩
    have hw' : 1 ≤ ‖(w : ℂ)‖ ∧ |w.re| ≤ 1/2 := by
      simpa only [ModularGroup.fd, Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq,
        one_le_sq_iff_one_le_abs, abs_norm] using hw
    have hn' : ¬ (1 < ‖(w : ℂ)‖ ∧ |w.re| < 1/2) := by
      simpa only [ModularGroup.fdo, Set.mem_ofPred_eq, Complex.normSq_eq_norm_sq,
        one_lt_sq_iff_one_lt_abs, abs_norm] using hn
    simp only [Set.mem_union, Metric.mem_sphere, dist_zero_right, Set.mem_ofPred_eq]
    rcases eq_or_lt_of_le hw'.1 with h | h
    · exact Or.inl (Or.inl h.symm)
    · have he : |w.re| = 1/2 := le_antisymm hw'.2 (not_lt.mp (fun hlt => hn' ⟨h,hlt⟩))
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1/2) |>.mp he with he | he
      · exact Or.inl (Or.inr he)
      · exact Or.inr he
  · apply measure_union_null
    · exact measure_union_null (volume.addHaar_sphere _ _) (complex_vertical_null _)
    · exact complex_vertical_null _

/-- Kernel of the action is exactly the central pair, with no generic faithfulness assumption. -/
theorem effectiveProjection_eq_one_iff (g : SL2) :
    effectiveProjection g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    let z : UpperHalfPlane := ⟨⟨0,2⟩, by norm_num⟩
    have hz : z ∈ ModularGroup.fdo := by norm_num [ModularGroup.fdo, Complex.normSq, z]
    apply ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz
    have he : g • z = z := by
      simpa using congrArg (fun a : EffectiveModular => a • z) h
    simpa [he] using hz
  · rintro (rfl | rfl)
    · exact map_one _
    · rw [effectiveProjection_neg, map_one]

theorem effective_eq_one_of_fdo {g : EffectiveModular} {z : UpperHalfPlane}
    (hz : z ∈ ModularGroup.fdo) (hg : g • z ∈ ModularGroup.fdo) : g = 1 := by
  obtain ⟨a,rfl⟩ := effectiveProjection_surjective g
  exact (effectiveProjection_eq_one_iff a).mpr
    (ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hg)

theorem ae_covers_fdo : ∀ᵐ z : UpperHalfPlane,
    ∃ g : EffectiveModular, g • z ∈ ModularGroup.fdo := by
  have h : ∀ᵐ z : UpperHalfPlane, ∀ g : SL2,
      g • z ∉ ModularGroup.fd \ ModularGroup.fdo := by
    rw [ae_all_iff]
    intro g
    apply ae_iff.mpr
    convert measure_preimage_smul_null boundary_null g using 1
    congr 1
    ext z
    simp
  filter_upwards [h] with z hz
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  refine ⟨effectiveProjection g, ?_⟩
  change g • z ∈ ModularGroup.fdo
  by_contra hn
  exact hz g ⟨hg,hn⟩

theorem disjoint_fdo (g : EffectiveModular) (hg : g ≠ 1) :
    Disjoint (g • ModularGroup.fdo) ModularGroup.fdo := by
  apply Set.disjoint_left.mpr
  rintro z ⟨w,hw,rfl⟩ hz
  exact hg (effective_eq_one_of_fdo hw hz)

theorem fdo_fundamental : IsFundamentalDomain EffectiveModular ModularGroup.fdo volume := by
  apply IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    ae_covers_fdo
  · intro g hg
    exact (disjoint_fdo g hg).aedisjoint
  · intro g
    exact (measurePreserving_smul g volume).quasiMeasurePreserving

theorem volume_null_iff_coe_image (s : Set UpperHalfPlane) :
    volume s = 0 ↔ volume (UpperHalfPlane.coe '' s) = 0 := by
  rw [UpperHalfPlane.volume_def, withDensity_apply_eq_zero]
  · have he : {z : UpperHalfPlane |
        (↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ≥0∞) ≠ 0} = Set.univ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hz : (NNReal.mk z.im z.im_pos.le) ≠ 0 := by
        intro hz
        exact z.im_ne_zero (congrArg (fun x : ℝ≥0 => (x : ℝ)) hz)
      exact_mod_cast pow_ne_zero 2 (div_ne_zero one_ne_zero hz)
    rw [he, Set.univ_inter, UpperHalfPlane.measurableEmbedding_coe.comap_apply]
  · fun_prop

theorem fdo_volume_pos : 0 < volume ModularGroup.fdo := by
  apply pos_iff_ne_zero.mpr
  intro h
  have hn := (volume_null_iff_coe_image ModularGroup.fdo).mp h
  have hp : 0 < volume (UpperHalfPlane.coe '' ModularGroup.fdo) := by
    apply IsOpen.measure_pos volume (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ ModularGroup.isOpen_fdo)
    refine ⟨(⟨0,2⟩ : ℂ), ?_⟩
    exact ⟨⟨⟨0,2⟩,by norm_num⟩, by norm_num [ModularGroup.fdo, Complex.normSq], rfl⟩
  exact (ne_of_gt hp) hn
def rectangle (a b h : ℝ) : Set ℂ :=
  Complex.measurableEquivRealProd ⁻¹' (Set.Icc a b ×ˢ Set.Ioi h)

theorem integrable_inverse_square_rectangle (a b h : ℝ) (hh : 0 < h) :
    IntegrableOn (fun z : ℂ => (1 / z.im)^2) (rectangle a b h) := by
  have hy : IntegrableOn (fun y : ℝ => (1/y)^2) (Set.Ioi h) := by
    have H := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hh
    apply H.congr_fun _ measurableSet_Ioi
    intro y hy
    change y ^ (-2 : ℝ) = (1/y)^2
    rw [Real.rpow_neg (le_of_lt (lt_trans hh hy)), Real.rpow_two]
    simp [one_div, inv_pow]
  have hx : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc a b) :=
    integrableOn_const measure_Icc_lt_top.ne
  have hp := hx.mul_prod hy
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hp
  have H := (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
    Complex.measurableEquivRealProd.measurableEmbedding).mpr hp
  simpa [rectangle, Function.comp_def] using H

theorem volume_fdo_lt_top : volume ModularGroup.fdo < ⊤ := by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have hsub : UpperHalfPlane.coe '' ModularGroup.fdo ⊆ rectangle (-1/2) (1/2) (1/2) := by
    rintro _ ⟨z,hz,rfl⟩
    have H := ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz
    have hz' : |z.re| < 1/2 := hz.2
    change z.re ∈ Set.Icc (-1/2) (1/2) ∧ z.im ∈ Set.Ioi (1/2)
    refine ⟨⟨?_,(le_of_lt (abs_lt.mp hz').2)⟩,?_⟩
    · linarith [(abs_lt.mp hz').1]
    · have := z.im_pos
      change 1/2 < z.im
      nlinarith
  have hi := (integrable_inverse_square_rectangle (-1/2) (1/2) (1/2) (by norm_num)).mono_set hsub
  simpa only [HasFiniteIntegral, enorm_eq_nnnorm, nnnorm_pow, nnnorm_div,
    nnnorm_one] using hi.hasFiniteIntegral

instance countableEffectiveCosets (H : Subgroup EffectiveModular) : Countable (EffectiveModular ⧸ H) :=
  Function.Surjective.countable (Quotient.mk_surjective)

/-- Domain for a subgroup, using actual coset representatives in the effective modular group. -/
def subgroupDomain (H : Subgroup EffectiveModular) : Set UpperHalfPlane :=
  ⋃ i : EffectiveModular ⧸ H, (Quotient.out i)⁻¹ • ModularGroup.fdo

theorem measurableSet_subgroupDomain (H : Subgroup EffectiveModular) :
    MeasurableSet (subgroupDomain H) := by
  apply MeasurableSet.iUnion
  intro i
  exact ModularGroup.isOpen_fdo.measurableSet.const_smul _

theorem ae_covers_subgroupDomain (H : Subgroup EffectiveModular) :
    ∀ᵐ z : UpperHalfPlane, ∃ h : H, h • z ∈ subgroupDomain H := by
  filter_upwards [ae_covers_fdo] with z hz
  obtain ⟨g,hg⟩ := hz
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨h⁻¹,Set.mem_iUnion.mpr ⟨(g : EffectiveModular ⧸ H),?_⟩⟩
  rw [hh]
  refine ⟨g • z,hg,?_⟩
  simp only [mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

theorem eq_one_of_subgroupDomain (H : Subgroup EffectiveModular) (h : H)
    {z : UpperHalfPlane} (hz : z ∈ subgroupDomain H)
    (hhz : h • z ∈ subgroupDomain H) : h = 1 := by
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨j,v,hv,he⟩ := Set.mem_iUnion.mp hhz
  have hg : (Quotient.out j * h.val * (Quotient.out i)⁻¹) • u ∈ ModularGroup.fdo := by
    have Hhe := congrArg (fun z : UpperHalfPlane => Quotient.out j • z) he
    simp only [smul_inv_smul] at Hhe
    rw [mul_smul, mul_smul]
    change Quotient.out j • (h • ((Quotient.out i)⁻¹ • u)) ∈ ModularGroup.fdo
    rw [← Hhe]
    exact hv
  have heq := effective_eq_one_of_fdo hu hg
  have hrel : (Quotient.out j)⁻¹ * Quotient.out i = h.val := by
    have H := congrArg (fun a : EffectiveModular => (Quotient.out j)⁻¹ * a * Quotient.out i) heq
    simpa [mul_assoc] using H.symm
  have hij : j = i := by
    have hquot : ((Quotient.out j : EffectiveModular) : EffectiveModular ⧸ H) =
        ((Quotient.out i : EffectiveModular) : EffectiveModular ⧸ H) :=
      QuotientGroup.eq.mpr (hrel ▸ h.property)
    simpa using hquot
  subst j
  apply Subtype.ext
  simpa using hrel.symm

theorem subgroupDomain_fundamental (H : Subgroup EffectiveModular) :
    IsFundamentalDomain H (subgroupDomain H) volume := by
  apply IsFundamentalDomain.mk'' (measurableSet_subgroupDomain H).nullMeasurableSet
    (ae_covers_subgroupDomain H)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact hh (eq_one_of_subgroupDomain H h hw hz)
  · intro h
    exact (measurePreserving_smul h volume).quasiMeasurePreserving

theorem subgroupDomain_volume_pos (H : Subgroup EffectiveModular) :
    0 < volume (subgroupDomain H) := by
  have hs : (Quotient.out ((1 : EffectiveModular) : EffectiveModular ⧸ H))⁻¹ • ModularGroup.fdo ⊆
      subgroupDomain H := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨((1 : EffectiveModular) : EffectiveModular ⧸ H),hz⟩
  have hp : 0 < volume ((Quotient.out ((1 : EffectiveModular) : EffectiveModular ⧸ H))⁻¹ • ModularGroup.fdo) := by
    rw [measure_smul]
    exact fdo_volume_pos
  exact hp.trans_le (measure_mono hs)

theorem subgroupDomain_volume_lt_top (H : Subgroup EffectiveModular) [H.FiniteIndex] :
    volume (subgroupDomain H) < ⊤ := by
  let : Fintype (EffectiveModular ⧸ H) := Fintype.ofFinite _
  apply lt_of_le_of_lt (measure_iUnion_le _)
  rw [tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro i hi
  rw [measure_smul]
  exact volume_fdo_lt_top

/-- The effective congruence subgroup, using the actual existing Gamma0. -/
def effectiveGamma0 (q : ℕ) : Subgroup EffectiveModular :=
  (CongruenceSubgroup.Gamma0 q).map effectiveProjection

instance effectiveGamma0FiniteIndex (q : ℕ) [NeZero q] : (effectiveGamma0 q).FiniteIndex :=
  Subgroup.finiteIndex_iff.mpr fun h =>
    (Subgroup.FiniteIndex.index_ne_zero (H := CongruenceSubgroup.Gamma0 q)) <|
      Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd (CongruenceSubgroup.Gamma0 q) effectiveProjection_surjective)

def gamma0Domain (q : ℕ) : Set UpperHalfPlane := subgroupDomain (effectiveGamma0 q)

theorem gamma0Domain_fundamental (q : ℕ) :
    IsFundamentalDomain (effectiveGamma0 q) (gamma0Domain q) volume :=
  subgroupDomain_fundamental _

theorem gamma0Domain_finite_positive_volume (q : ℕ) [NeZero q] :
    0 < volume (gamma0Domain q) ∧ volume (gamma0Domain q) < ⊤ :=
  ⟨subgroupDomain_volume_pos _,subgroupDomain_volume_lt_top _⟩

def gamma0Projection (q : ℕ) : CongruenceSubgroup.Gamma0 q →* effectiveGamma0 q where
  toFun g := ⟨effectiveProjection g.val, ⟨g.val,g.property,rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

@[simp] theorem gamma0Projection_smul {q : ℕ} (g : CongruenceSubgroup.Gamma0 q)
    (z : UpperHalfPlane) : gamma0Projection q g • z = g • z := rfl

theorem gamma0Projection_surjective (q : ℕ) : Function.Surjective (gamma0Projection q) := by
  rintro ⟨g,hg⟩
  obtain ⟨a,ha,rfl⟩ := hg
  exact ⟨⟨a,ha⟩,rfl⟩

theorem gamma0Projection_eq_one_iff {q : ℕ} (g : CongruenceSubgroup.Gamma0 q) :
    gamma0Projection q g = 1 ↔ g.val = 1 ∨ g.val = -1 := by
  rw [Subtype.ext_iff]
  exact effectiveProjection_eq_one_iff g.val

theorem measurableSet_gamma0Domain (q : ℕ) : MeasurableSet (gamma0Domain q) :=
  measurableSet_subgroupDomain _

theorem gamma0Domain_disjoint {q : ℕ} (g : effectiveGamma0 q) (hg : g ≠ 1) :
    Disjoint (g • gamma0Domain q) (gamma0Domain q) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨w,hw,rfl⟩ hz
  exact hg (eq_one_of_subgroupDomain _ g hw hz)

/-- The orbit quotient is equipped with the pushforward of actual hyperbolic volume. -/
abbrev Gamma0Quotient (q : ℕ) :=
  Quotient (MulAction.orbitRel (effectiveGamma0 q) UpperHalfPlane)

def gamma0QuotientMeasure (q : ℕ) : Measure (Gamma0Quotient q) :=
  Measure.map (Quotient.mk (MulAction.orbitRel (effectiveGamma0 q) UpperHalfPlane))
    (volume.restrict (gamma0Domain q))

theorem gamma0QuotientMeasure_independent (q : ℕ) {D : Set UpperHalfPlane}
    (hD : IsFundamentalDomain (effectiveGamma0 q) D volume) :
    gamma0QuotientMeasure q =
      Measure.map (Quotient.mk (MulAction.orbitRel (effectiveGamma0 q) UpperHalfPlane))
        (volume.restrict D) :=
  (gamma0Domain_fundamental q).quotientMeasure_eq volume hD

theorem gamma0QuotientMeasure_univ (q : ℕ) :
    gamma0QuotientMeasure q Set.univ = volume (gamma0Domain q) := by
  have hm : Measurable (Quotient.mk (MulAction.orbitRel (effectiveGamma0 q) UpperHalfPlane)) :=
    measurable_quotient_mk' (s := MulAction.orbitRel (effectiveGamma0 q) UpperHalfPlane)
  rw [gamma0QuotientMeasure, Measure.map_apply hm MeasurableSet.univ]
  simp

instance gamma0QuotientFinite (q : ℕ) [NeZero q] : IsFiniteMeasure (gamma0QuotientMeasure q) :=
  ⟨by rw [gamma0QuotientMeasure_univ]; exact (gamma0Domain_finite_positive_volume q).2⟩

theorem gamma0QuotientMeasure_ne_zero (q : ℕ) : gamma0QuotientMeasure q ≠ 0 := by
  intro h
  have he := congrArg (fun μ : Measure (Gamma0Quotient q) => μ Set.univ) h
  rw [gamma0QuotientMeasure_univ] at he
  exact (ne_of_gt (subgroupDomain_volume_pos (effectiveGamma0 q))) he

end DirichletWeylBound.HyperbolicQuotient
