module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HyperbolicQuotient
public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareSeries
import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.PoincareUnfolding

open MeasureTheory Complex HyperbolicQuotient KloostermanCosets
open scoped Pointwise MatrixGroups ENNReal NNReal

section Geometry

variable {G X : Type*} [Group G] [Countable G] [MeasurableSpace X] [MulAction G X]
  [MeasurableConstSMul G X] {μ : Measure X} [SMulInvariantMeasure G X μ]

/-- Unfolded domain indexed by left cosets, with inverse representatives. -/
def cosetDomain (H : Subgroup G) (s : Set X) : Set X :=
  ⋃ i : G ⧸ H, (Quotient.out i)⁻¹ • s

local instance countableCosets (H : Subgroup G) : Countable (G ⧸ H) :=
  Function.Surjective.countable Quotient.mk_surjective

theorem cosetDomain_measurable (H : Subgroup G) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (cosetDomain H s) := by
  exact MeasurableSet.iUnion (fun _ => hs.const_smul _)

omit [Countable G] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ] in
theorem cosetDomain_ae_covers (H : Subgroup G) {s : Set X}
    (hs : IsFundamentalDomain G s μ) :
    ∀ᵐ z ∂μ, ∃ h : H, h • z ∈ cosetDomain H s := by
  filter_upwards [hs.ae_covers] with z hz
  obtain ⟨g,hg⟩ := hz
  obtain ⟨h,hh⟩ := QuotientGroup.mk_out_eq_mul H g
  refine ⟨h⁻¹,Set.mem_iUnion.mpr ⟨(g : G ⧸ H),?_⟩⟩
  rw [hh]
  refine ⟨g • z,hg,?_⟩
  simp only [mul_inv_rev, mul_smul, inv_smul_smul]
  rfl

omit [Countable G] [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem eq_one_of_disjoint {s : Set X}
    (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s)
    {g : G} {z : X} (hz : z ∈ s) (hg : g • z ∈ s) : g = 1 := by
  by_contra hn
  exact Set.disjoint_left.mp (hd g hn) ⟨z,hz,rfl⟩ hg

omit [Countable G] [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem cosetDomain_eq_one (H : Subgroup G) {s : Set X}
    (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s) (h : H)
    {z : X} (hz : z ∈ cosetDomain H s) (hhz : h • z ∈ cosetDomain H s) : h = 1 := by
  obtain ⟨i,u,hu,rfl⟩ := Set.mem_iUnion.mp hz
  obtain ⟨j,v,hv,he⟩ := Set.mem_iUnion.mp hhz
  have hg : (Quotient.out j * h.val * (Quotient.out i)⁻¹) • u ∈ s := by
    have Hhe := congrArg (fun z : X => Quotient.out j • z) he
    simp only [smul_inv_smul] at Hhe
    rw [mul_smul, mul_smul]
    change Quotient.out j • (h • ((Quotient.out i)⁻¹ • u)) ∈ s
    rw [← Hhe]
    exact hv
  have heq := eq_one_of_disjoint hd hu hg
  have hrel : (Quotient.out j)⁻¹ * Quotient.out i = h.val := by
    have he' := congrArg (fun a : G => (Quotient.out j)⁻¹ * a * Quotient.out i) heq
    simpa [mul_assoc] using he'.symm
  have hij : j = i := by
    have hquot : ((Quotient.out j : G) : G ⧸ H) = ((Quotient.out i : G) : G ⧸ H) :=
      QuotientGroup.eq.mpr (hrel ▸ h.property)
    simpa using hquot
  subst j
  apply Subtype.ext
  simpa using hrel.symm

theorem cosetDomain_fundamental (H : Subgroup G) {s : Set X} (hm : MeasurableSet s)
    (hs : IsFundamentalDomain G s μ) (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s) :
    IsFundamentalDomain H (cosetDomain H s) μ := by
  apply IsFundamentalDomain.mk'' (cosetDomain_measurable H hm).nullMeasurableSet
    (cosetDomain_ae_covers H hs)
  · intro h hh
    apply Disjoint.aedisjoint
    apply Set.disjoint_left.mpr
    rintro z ⟨w,hw,rfl⟩ hz
    exact hh (cosetDomain_eq_one H hd h hw hz)
  · intro h
    exact (measurePreserving_smul h μ).quasiMeasurePreserving

omit [Countable G] [MeasurableSpace X] [MeasurableConstSMul G X] in
theorem cosetDomain_pairwise (H : Subgroup G) {s : Set X}
    (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s) :
    Pairwise (fun i j : G ⧸ H => Disjoint ((Quotient.out i)⁻¹ • s) ((Quotient.out j)⁻¹ • s)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  have hg : (Quotient.out j * (Quotient.out i)⁻¹) • u ∈ s := by
    have he' := congrArg (fun z : X => Quotient.out j • z) he
    simp only [smul_inv_smul] at he'
    rw [mul_smul, ← he']
    exact hv
  have heq := eq_one_of_disjoint hd hu hg
  have ho : Quotient.out j = Quotient.out i := mul_inv_eq_one.mp heq
  have hi := congrArg (fun g : G => (g : G ⧸ H)) ho
  exact hij (by simpa using hi.symm)

/-- Absolute integrability transfers to the countable union of coset translates. -/
theorem cosetDomain_integrable (H : Subgroup G) {s t : Set X} (hm : MeasurableSet s)
    (hs : IsFundamentalDomain G s μ) (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s)
    (ht : IsFundamentalDomain H t μ) {f : X → ℂ}
    (hinv : ∀ (h : H) z, f (h • z) = f z) (hf : IntegrableOn f t μ) :
    IntegrableOn f (cosetDomain H s) μ :=
  ((cosetDomain_fundamental H hm hs hd).integrableOn_iff ht hinv).mpr hf

/-- Genuine coset unfolding, including the absolutely convergent sum-integral interchange. -/
theorem integral_coset_unfold (H : Subgroup G) {s t : Set X} (hm : MeasurableSet s)
    (hs : IsFundamentalDomain G s μ) (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s)
    (ht : IsFundamentalDomain H t μ) {f : X → ℂ}
    (hinv : ∀ (h : H) z, f (h • z) = f z) (hf : IntegrableOn f t μ) :
    (∫ z in s, ∑' i : G ⧸ H, f ((Quotient.out i)⁻¹ • z) ∂μ) = ∫ z in t, f z ∂μ := by
  have hu := cosetDomain_integrable H hm hs hd ht hinv hf
  have hi (i : G ⧸ H) : IntegrableOn f ((Quotient.out i)⁻¹ • s) μ :=
    hu.mono_set (fun _ hz => Set.mem_iUnion.mpr ⟨i,hz⟩)
  have hc (i : G ⧸ H) : IntegrableOn (fun z => f ((Quotient.out i)⁻¹ • z)) s μ :=
    ((measurePreserving_smul (Quotient.out i)⁻¹ μ).integrableOn_image
      (measurableEmbedding_const_smul _)).mp (hi i)
  have hnorm : Summable (fun i : G ⧸ H => ∫ z in s, ‖f ((Quotient.out i)⁻¹ • z)‖ ∂μ) := by
    have hsum := (hasSum_integral_iUnion (fun i => hm.const_smul (Quotient.out i)⁻¹)
      (cosetDomain_pairwise H hd) hu.norm).summable
    convert hsum using 1
    all_goals try rfl
    funext i
    exact ((measurePreserving_smul (Quotient.out i)⁻¹ μ).setIntegral_image_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖) s).symm
  rw [← integral_tsum_of_summable_integral_norm hc hnorm]
  calc
    (∑' i : G ⧸ H, ∫ z in s, f ((Quotient.out i)⁻¹ • z) ∂μ) =
        ∑' i : G ⧸ H, ∫ z in (Quotient.out i)⁻¹ • s, f z ∂μ := by
      apply tsum_congr
      intro i
      exact ((measurePreserving_smul (Quotient.out i)⁻¹ μ).setIntegral_image_emb
        (measurableEmbedding_const_smul _) f s).symm
    _ = ∫ z in cosetDomain H s, f z ∂μ :=
      (integral_iUnion (fun i => hm.const_smul (Quotient.out i)⁻¹)
        (cosetDomain_pairwise H hd) hu).symm
    _ = ∫ z in t, f z ∂μ := (cosetDomain_fundamental H hm hs hd).setIntegral_eq ht hinv

/-- The unfolded periodization is integrable; its absolute integral is controlled by the seed. -/
theorem coset_periodization_integrable (H : Subgroup G) {s t : Set X} (hm : MeasurableSet s)
    (hs : IsFundamentalDomain G s μ) (hd : ∀ g : G, g ≠ 1 → Disjoint (g • s) s)
    (ht : IsFundamentalDomain H t μ) {f : X → ℂ}
    (hinv : ∀ (h : H) z, f (h • z) = f z) (hf : IntegrableOn f t μ) :
    IntegrableOn (fun z => ∑' i : G ⧸ H, f ((Quotient.out i)⁻¹ • z)) s μ := by
  have hu := cosetDomain_integrable H hm hs hd ht hinv hf
  have hi (i : G ⧸ H) : IntegrableOn f ((Quotient.out i)⁻¹ • s) μ :=
    hu.mono_set (fun _ hz => Set.mem_iUnion.mpr ⟨i,hz⟩)
  have hc (i : G ⧸ H) : IntegrableOn (fun z => f ((Quotient.out i)⁻¹ • z)) s μ :=
    ((measurePreserving_smul (Quotient.out i)⁻¹ μ).integrableOn_image
      (measurableEmbedding_const_smul _)).mp (hi i)
  refine ⟨AEStronglyMeasurable.tsum (fun i => (hc i).aestronglyMeasurable),?_⟩
  apply lt_of_le_of_lt (lintegral_mono (fun z => enorm_tsum_le_tsum_enorm))
  rw [lintegral_tsum (fun i => (hc i).aestronglyMeasurable.enorm)]
  have he : (∑' i : G ⧸ H, ∫⁻ z in s, ‖f ((Quotient.out i)⁻¹ • z)‖ₑ ∂μ) =
      ∫⁻ z in cosetDomain H s, ‖f z‖ₑ ∂μ := by
    rw [cosetDomain,lintegral_iUnion (μ := μ)
      (fun i : G ⧸ H => hm.const_smul (Quotient.out i)⁻¹)
      (cosetDomain_pairwise H hd) (fun z => ‖f z‖ₑ)]
    apply tsum_congr
    intro i
    exact (measurePreserving_smul (Quotient.out i)⁻¹ μ).setLIntegral_comp_emb
      (measurableEmbedding_const_smul _) (fun z => ‖f z‖ₑ) s
  rw [he]
  exact hu.hasFiniteIntegral

end Geometry

open CongruenceSubgroup

/-- Actual image of the full integral cusp stabilizer in effective Gamma0. -/
def cuspSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  (PoincareSeries.GammaInfinity q).map (gamma0Projection q)

theorem projection_kernel_le_cusp (q : ℕ) :
    (gamma0Projection q).ker ≤ PoincareSeries.GammaInfinity q := by
  intro g hg
  rcases (gamma0Projection_eq_one_iff g).mp hg with hg | hg
  · change g.val 1 0 = 0
    simp [hg]
  · change g.val 1 0 = 0
    simp [hg]

theorem projection_mem_cusp_iff {q : ℕ} (g : Gamma0 q) :
    gamma0Projection q g ∈ cuspSubgroup q ↔ g ∈ PoincareSeries.GammaInfinity q := by
  have he := Subgroup.comap_map_eq_self (projection_kernel_le_cusp q)
  exact SetLike.ext_iff.mp he g

def cuspTranslation (q : ℕ) (n : ℤ) : cuspSubgroup q :=
  ⟨gamma0Projection q (translationGamma0 q n),
    ⟨translationGamma0 q n, by rfl, rfl⟩⟩

theorem cuspTranslation_re (q : ℕ) (n : ℤ) (z : UpperHalfPlane) :
    (cuspTranslation q n • z).re = z.re + n := by
  change (translation n • z).re = _
  rw [translation_eq_T_zpow]
  exact ModularGroup.re_T_zpow_smul z n

theorem cuspTranslation_im (q : ℕ) (n : ℤ) (z : UpperHalfPlane) :
    (cuspTranslation q n • z).im = z.im := by
  change (translation n • z).im = _
  rw [translation_eq_T_zpow]
  exact ModularGroup.im_T_zpow_smul z n

theorem cuspTranslation_surjective (q : ℕ) : Function.Surjective (cuspTranslation q) := by
  rintro ⟨g,hg⟩
  obtain ⟨a,ha,rfl⟩ := hg
  obtain ⟨n,hn | hn⟩ := (PoincareSeries.GammaInfinity_eq_signed_translation a).mp ha
  · subst a
    exact ⟨n,rfl⟩
  · subst a
    refine ⟨n,Subtype.ext ?_⟩
    change gamma0Projection q (translationGamma0 q n) =
      gamma0Projection q (minusIdentity q * translationGamma0 q n)
    rw [map_mul, (gamma0Projection_eq_one_iff (minusIdentity q)).mpr (Or.inr rfl), one_mul]

theorem cuspTranslation_injective (q : ℕ) : Function.Injective (cuspTranslation q) := by
  intro m n h
  have he := congrArg (fun g : cuspSubgroup q => (g • UpperHalfPlane.I).re) h
  simp only [cuspTranslation_re, add_right_inj] at he
  exact_mod_cast he

/-- The half-open unit strip is a literal fundamental domain of the effective cusp group. -/
def cuspStrip : Set UpperHalfPlane := {z | 0 ≤ z.re ∧ z.re < 1}

theorem measurableSet_cuspStrip : MeasurableSet cuspStrip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

theorem cuspStrip_fundamental (q : ℕ) :
    IsFundamentalDomain (cuspSubgroup q) cuspStrip volume := by
  apply IsFundamentalDomain.mk' measurableSet_cuspStrip.nullMeasurableSet
  intro z
  refine ⟨cuspTranslation q (-Int.floor z.re), ?_, ?_⟩
  · change 0 ≤ (cuspTranslation q (-Int.floor z.re) • z).re ∧
      (cuspTranslation q (-Int.floor z.re) • z).re < 1
    rw [cuspTranslation_re]
    push_cast
    constructor <;> linarith [Int.floor_le z.re, Int.lt_floor_add_one z.re]
  · intro h hh
    obtain ⟨n,rfl⟩ := cuspTranslation_surjective q h
    apply congrArg (cuspTranslation q)
    have h0 : 0 ≤ z.re + n ∧ z.re + n < 1 := by
      simpa only [cuspStrip, Set.mem_ofPred_eq, cuspTranslation_re] using hh
    have hn : Int.floor z.re = -n := by
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor <;> linarith
    omega

def effectiveCosetMap (q : ℕ) : PoincareSeries.LeftCoset q →
    effectiveGamma0 q ⧸ cuspSubgroup q :=
  Quotient.map (fun g => gamma0Projection q g⁻¹) (by
    intro a b hab
    change QuotientGroup.rightRel (PoincareSeries.GammaInfinity q) a b at hab
    rw [QuotientGroup.rightRel_apply] at hab
    change QuotientGroup.leftRel (cuspSubgroup q) _ _
    rw [QuotientGroup.leftRel_apply]
    rw [map_inv, inv_inv, ← map_mul, projection_mem_cusp_iff]
    simpa only [mul_inv_rev, inv_inv] using (PoincareSeries.GammaInfinity q).inv_mem hab)

@[simp] theorem effectiveCosetMap_coset {q : ℕ} (g : Gamma0 q) :
    effectiveCosetMap q (PoincareSeries.coset g) =
      (gamma0Projection q g⁻¹ : effectiveGamma0 q ⧸ cuspSubgroup q) := rfl

theorem effectiveCosetMap_bijective (q : ℕ) : Function.Bijective (effectiveCosetMap q) := by
  constructor
  · intro u v
    induction u using Quotient.inductionOn with | _ a =>
      induction v using Quotient.inductionOn with | _ b =>
        intro he
        apply Quotient.sound
        change (gamma0Projection q a⁻¹ : effectiveGamma0 q ⧸ cuspSubgroup q) =
          (gamma0Projection q b⁻¹ : effectiveGamma0 q ⧸ cuspSubgroup q) at he
        rw [QuotientGroup.eq, map_inv, inv_inv, ← map_mul,
          projection_mem_cusp_iff] at he
        change QuotientGroup.rightRel (PoincareSeries.GammaInfinity q) a b
        rw [QuotientGroup.rightRel_apply]
        simpa only [mul_inv_rev, inv_inv] using (PoincareSeries.GammaInfinity q).inv_mem he
  · intro i
    induction i using Quotient.inductionOn with | _ g =>
      obtain ⟨a,ha⟩ := gamma0Projection_surjective q g
      refine ⟨PoincareSeries.coset a⁻¹,?_⟩
      simp [ha]

def effectiveCosetEquiv (q : ℕ) : PoincareSeries.LeftCoset q ≃
    effectiveGamma0 q ⧸ cuspSubgroup q :=
  Equiv.ofBijective (effectiveCosetMap q) (effectiveCosetMap_bijective q)

/-- Unfolded seed paired with an automorphic test function. -/
def seedPair (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (z : UpperHalfPlane) : ℂ :=
  PoincareSeries.seed n φ z * starRingEnd ℂ (F z)

def IsAutomorphic {q : ℕ} (χ : DirichletCharacter ℂ q) (F : UpperHalfPlane → ℂ) : Prop :=
  ∀ (g : Gamma0 q) z, F (g • z) = nebentypus χ g * F z

theorem seedPair_cusp_invariant {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (g : cuspSubgroup q) (z : UpperHalfPlane) :
    seedPair n φ F (g • z) = seedPair n φ F z := by
  obtain ⟨a,ha,he⟩ := g.property
  have he' : (g • z) = a • z := by
    change g.val • z = a • z
    rw [← he, gamma0Projection_smul]
  rw [he',seedPair,seedPair,hF]
  have hn := PoincareSeries.nebentypus_GammaInfinity χ (⟨a,ha⟩ : PoincareSeries.GammaInfinity q)
  have hs := PoincareSeries.seed_GammaInfinity n φ (⟨a,ha⟩ : PoincareSeries.GammaInfinity q) z
  change PoincareSeries.seed n φ (a • z) = _ at hs
  rw [hs,hn,one_mul]

theorem term_pair_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (g : Gamma0 q) (z : UpperHalfPlane) :
    PoincareSeries.term χ n φ (PoincareSeries.coset g) z * starRingEnd ℂ (F z) =
      seedPair n φ F (g • z) := by
  rw [PoincareSeries.term_coset]
  change (nebentypus χ g)⁻¹ * PoincareSeries.seed n φ (g • z) * starRingEnd ℂ (F z) = _
  rw [seedPair,hF,map_mul,← Complex.inv_eq_conj (norm_nebentypus χ g)]
  ring

theorem coset_representative_pair {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (g : Gamma0 q) (z : UpperHalfPlane) :
    seedPair n φ F ((Quotient.out (effectiveCosetEquiv q (PoincareSeries.coset g)))⁻¹ • z) =
      seedPair n φ F (g • z) := by
  let r := Quotient.out (effectiveCosetEquiv q (PoincareSeries.coset g))
  have he : (r : effectiveGamma0 q ⧸ cuspSubgroup q) =
      (gamma0Projection q g⁻¹ : effectiveGamma0 q ⧸ cuspSubgroup q) := by
    exact Quotient.out_eq _
  have hk : r⁻¹ * (gamma0Projection q g)⁻¹ ∈ cuspSubgroup q := by
    simpa only [QuotientGroup.eq,map_inv] using he
  have h := seedPair_cusp_invariant χ n φ F hF
    (⟨r⁻¹ * (gamma0Projection q g)⁻¹,hk⟩ : cuspSubgroup q) (gamma0Projection q g • z)
  change seedPair n φ F ((r⁻¹ * (gamma0Projection q g)⁻¹) • (gamma0Projection q g • z)) =
    seedPair n φ F (gamma0Projection q g • z) at h
  simp only [mul_smul, inv_smul_smul] at h
  simpa only [r,gamma0Projection_smul] using h

theorem series_pair_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F) (z : UpperHalfPlane) :
    PoincareSeries.series χ n φ z * starRingEnd ℂ (F z) =
      ∑' i : effectiveGamma0 q ⧸ cuspSubgroup q,
        seedPair n φ F ((Quotient.out i)⁻¹ • z) := by
  rw [← (effectiveCosetEquiv q).tsum_eq]
  rw [PoincareSeries.series,← tsum_mul_right]
  apply tsum_congr
  intro u
  induction u using Quotient.inductionOn with | _ g =>
    exact (term_pair_eq χ n φ F hF g z).trans (coset_representative_pair χ n φ F hF g z).symm

theorem poincare_unfold_cuspStrip {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (hint : IntegrableOn (seedPair n φ F) cuspStrip volume) :
    (∫ z in gamma0Domain q, PoincareSeries.series χ n φ z * starRingEnd ℂ (F z)) =
      ∫ z in cuspStrip, seedPair n φ F z := by
  simp_rw [series_pair_eq_tsum χ n φ F hF]
  exact integral_coset_unfold (cuspSubgroup q) (measurableSet_gamma0Domain q)
    (gamma0Domain_fundamental q) (fun g hg => gamma0Domain_disjoint g hg)
    (cuspStrip_fundamental q) (seedPair_cusp_invariant χ n φ F hF) hint

def compactStrip (a b : ℝ) : Set UpperHalfPlane :=
  {z | z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc a b}

theorem isCompact_compactStrip {a b : ℝ} (ha : 0 < a) : IsCompact (compactStrip a b) := by
  apply UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr
  have he : UpperHalfPlane.coe '' compactStrip a b =
      (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) '' (Set.Icc 0 1 ×ˢ Set.Icc a b) := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(w.re,w.im),hw,rfl⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      exact ⟨⟨⟨x,y⟩,lt_of_lt_of_le ha hxy.2.1⟩,hxy,rfl⟩
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

theorem continuous_seedPair (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hφ : Continuous φ) (hF : Continuous F) : Continuous (seedPair n φ F) :=
  (PoincareSeries.continuous_seed n φ hφ).mul hF.star

theorem seedPair_integrable_cuspStrip (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (hφ : Continuous φ) (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) : IntegrableOn (seedPair n φ F) cuspStrip := by
  have hi : IntegrableOn (seedPair n φ F) (compactStrip a b) :=
    ContinuousOn.integrableOn_compact (isCompact_compactStrip ha)
      (continuous_seedPair n φ F hφ hF).continuousOn
  apply hi.of_forall_sdiff_eq_zero measurableSet_cuspStrip
  intro z hz
  have hp : φ z.im = 0 := by
    by_contra hn
    exact hz.2 ⟨⟨hz.1.1,hz.1.2.le⟩,hs hn⟩
  simp [seedPair,PoincareSeries.seed,hp]

theorem compact_seed_unfold_cuspStrip {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (hφ : Continuous φ) (hFc : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    (∫ z in gamma0Domain q, PoincareSeries.series χ n φ z * starRingEnd ℂ (F z)) =
      ∫ z in cuspStrip, seedPair n φ F z :=
  poincare_unfold_cuspStrip χ n φ F hF (seedPair_integrable_cuspStrip n φ F hφ hFc ha hs)

/-- The existing hyperbolic density, used only to express its coordinate integral. -/
def density (z : UpperHalfPlane) : ℝ≥0 := (1 / NNReal.mk z.im z.im_pos.le)^2

theorem measurable_density : Measurable density := by unfold density; fun_prop

def complexLift (f : UpperHalfPlane → ℂ) (z : ℂ) : ℂ :=
  ((1/z.im)^2 : ℝ) • f (UpperHalfPlane.ofComplex z)

theorem complexLift_coe (f : UpperHalfPlane → ℂ) (z : UpperHalfPlane) :
    complexLift f z = density z • f z := by
  simp [complexLift,density,NNReal.smul_def]

theorem coe_measurePreserving : MeasurePreserving UpperHalfPlane.coe
    (volume.comap UpperHalfPlane.coe) (volume.restrict (Set.range UpperHalfPlane.coe)) :=
  ⟨UpperHalfPlane.measurable_coe,UpperHalfPlane.measurableEmbedding_coe.map_comap volume⟩

theorem hyperbolic_setIntegral (f : UpperHalfPlane → ℂ) (s : Set UpperHalfPlane)
    (hs : MeasurableSet s) :
    (∫ z in s, f z) = ∫ z in UpperHalfPlane.coe '' s, complexLift f z := by
  have h := coe_measurePreserving.setIntegral_image_emb UpperHalfPlane.measurableEmbedding_coe
    (complexLift f) s
  rw [Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
    Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)] at h
  simp only [complexLift_coe] at h
  rw [h]
  rw [UpperHalfPlane.volume_def]
  exact setIntegral_withDensity_eq_setIntegral_smul measurable_density f hs

theorem hyperbolic_integrableOn_iff (f : UpperHalfPlane → ℂ) (s : Set UpperHalfPlane)
    (hs : MeasurableSet s) :
    IntegrableOn f s ↔ IntegrableOn (complexLift f) (UpperHalfPlane.coe '' s) := by
  have h := coe_measurePreserving.integrableOn_image UpperHalfPlane.measurableEmbedding_coe
    (f := complexLift f) (s := s)
  unfold IntegrableOn at h ⊢
  rw [Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
    Set.inter_eq_self_of_subset_left (Set.image_subset_range _ _)] at h
  rw [h,UpperHalfPlane.volume_def,restrict_withDensity hs]
  change Integrable f (((volume.comap UpperHalfPlane.coe).restrict s).withDensity
    (fun z => (density z : ℝ≥0∞))) ↔ _
  rw [integrable_withDensity_iff_integrable_smul measurable_density]
  simp only [Function.comp_def,complexLift_coe]

theorem coe_cuspStrip : UpperHalfPlane.coe '' cuspStrip =
    Complex.measurableEquivRealProd ⁻¹' (Set.Ico 0 1 ×ˢ Set.Ioi 0) := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact ⟨hw,w.im_pos⟩
  · intro hz
    exact ⟨⟨z,hz.2⟩,hz.1,rfl⟩

/-- Exact dx dy / y^2 normalization, with outer positive height integral. -/
theorem cuspStrip_integral_coordinates (f : UpperHalfPlane → ℂ)
    (hf : IntegrableOn f cuspStrip) :
    (∫ z in cuspStrip, f z) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ico (0 : ℝ) 1,
        complexLift f (⟨x,y⟩ : ℂ) := by
  rw [hyperbolic_setIntegral f cuspStrip measurableSet_cuspStrip,coe_cuspStrip]
  have hi := (hyperbolic_integrableOn_iff f cuspStrip measurableSet_cuspStrip).mp hf
  rw [coe_cuspStrip] at hi
  have hp : IntegrableOn (fun p : ℝ × ℝ => complexLift f (⟨p.1,p.2⟩ : ℂ))
      (Set.Ico 0 1 ×ˢ Set.Ioi 0) := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
      Complex.measurableEquivRealProd.symm.measurableEmbedding
      (f := complexLift f) (s := Set.Ico 0 1 ×ˢ Set.Ioi 0)).mp
    apply h
    simpa only [MeasurableEquiv.image_symm] using hi
  have he := Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding (complexLift f)
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
  rw [MeasurableEquiv.image_symm] at he
  rw [he]
  change (∫ p : ℝ × ℝ in Set.Ico 0 1 ×ˢ Set.Ioi 0,
    complexLift f (⟨p.1,p.2⟩ : ℂ)) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact integral_prod_symm _ (by simpa only [IntegrableOn,Measure.volume_eq_prod,
    Measure.prod_restrict] using hp)

def coordinateSeedPair (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (x y : ℝ) : ℂ :=
  φ y * Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ)) *
    starRingEnd ℂ (F (UpperHalfPlane.ofComplex (⟨x,y⟩ : ℂ))) / (y : ℂ)^2

theorem complexLift_seedPair (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (x y : ℝ) (hy : 0 < y) :
    complexLift (seedPair n φ F) (⟨x,y⟩ : ℂ) = coordinateSeedPair n φ F x y := by
  simp only [complexLift,seedPair,PoincareSeries.seed,coordinateSeedPair,
    UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩ : ℂ)) hy,UpperHalfPlane.re,UpperHalfPlane.im,
    Complex.real_smul]
  push_cast
  rw [show (n : ℂ) * (2 * Real.pi * I) * (x : ℂ) =
    2 * Real.pi * I * (n : ℂ) * (x : ℂ) by ring]
  ring

theorem poincare_unfold_coordinates {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (hint : IntegrableOn (seedPair n φ F) cuspStrip volume) :
    (∫ z in gamma0Domain q, PoincareSeries.series χ n φ z * starRingEnd ℂ (F z)) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x : ℝ in 0..1, coordinateSeedPair n φ F x y := by
  rw [poincare_unfold_cuspStrip χ n φ F hF hint,cuspStrip_integral_coordinates _ hint]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  dsimp only
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),← integral_Ico_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Ico
  intro x _hx
  exact complexLift_seedPair n φ F x y hy

theorem compact_seed_poincare_unfolding {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℤ)
    (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ) (hF : IsAutomorphic χ F)
    (hφ : Continuous φ) (hFc : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hs : Function.support φ ⊆ Set.Icc a b) :
    IntegrableOn (fun z => PoincareSeries.series χ n φ z * starRingEnd ℂ (F z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, PoincareSeries.series χ n φ z * starRingEnd ℂ (F z)) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x : ℝ in 0..1, coordinateSeedPair n φ F x y := by
  have hi := seedPair_integrable_cuspStrip n φ F hφ hFc ha hs
  constructor
  · simp_rw [series_pair_eq_tsum χ n φ F hF]
    exact coset_periodization_integrable (cuspSubgroup q) (measurableSet_gamma0Domain q)
      (gamma0Domain_fundamental q) (fun g hg => gamma0Domain_disjoint g hg)
      (cuspStrip_fundamental q) (seedPair_cusp_invariant χ n φ F hF) hi
  · exact poincare_unfold_coordinates χ n φ F hF hi

/-- Actual inner-product unfolding of two frozen Poincare series. -/
theorem poincare_inner_product_unfolding {q : ℕ} (χ : DirichletCharacter ℂ q) (n m : ℤ)
    (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hφs : Function.support φ ⊆ Set.Icc a b) (hψs : Function.support ψ ⊆ Set.Icc c d) :
    IntegrableOn (fun z => PoincareSeries.series χ n φ z *
      starRingEnd ℂ (PoincareSeries.series χ m ψ z)) (gamma0Domain q) ∧
    (∫ z in gamma0Domain q, PoincareSeries.series χ n φ z *
      starRingEnd ℂ (PoincareSeries.series χ m ψ z)) =
      ∫ y in Set.Ioi (0 : ℝ), ∫ x : ℝ in 0..1,
        coordinateSeedPair n φ (PoincareSeries.series χ m ψ) x y := by
  have hψzero : ∀ y < c, ψ y = 0 := by
    intro y hy
    by_contra hn
    exact (not_le_of_gt hy) (hψs hn).1
  apply compact_seed_poincare_unfolding χ n φ (PoincareSeries.series χ m ψ)
    (fun g z => PoincareSeries.series_smul χ m ψ g z) hφ
    (PoincareSeries.continuous_series χ m ψ hc hψzero hψ) ha hφs

/-- On the positive height integration region, the chart point is exactly x+iy. -/
theorem coordinateSeedPair_at_point (n : ℤ) (φ : ℝ → ℂ) (F : UpperHalfPlane → ℂ)
    (x y : ℝ) (hy : 0 < y) :
    coordinateSeedPair n φ F x y =
      φ y * Complex.exp (2 * Real.pi * I * (n : ℂ) * (x : ℂ)) *
        starRingEnd ℂ (F (⟨⟨x,y⟩,hy⟩ : UpperHalfPlane)) / (y : ℂ)^2 := by
  rw [coordinateSeedPair,UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x,y⟩ : ℂ)) hy]

end DirichletWeylBound.PoincareUnfolding
