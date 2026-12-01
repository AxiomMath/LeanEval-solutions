module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic

set_option maxSynthPendingDepth 3

/-!
# Divergence theorem on the open standard fundamental domain

For `J = (Ju, Jv) : ℝ → ℝ → ℂ` with continuous partial derivatives on `v > 0`, `T`-invariant `Ju`,
compatible on the arc `u² + v² = 1` (outward normals `-(u,v)` at `τ`, `(u,-v)` at `-τ̄`), and with
`∫_{-1/2}^{1/2} Jv(u,T) du → 0`, the integrable divergence `∂uJu + ∂vJv` has integral `0` over
`fdo = {|u| < 1/2, u²+v² > 1, v > 0}`.
-/

@[expose] public section
namespace DirichletWeylBound.POS.FdoStokes
open MeasureTheory Set Filter Topology

/-- The lower boundary `u ↦ √(1-u²)` of the fundamental domain. -/
noncomputable def hArc (u : ℝ) : ℝ := Real.sqrt (1 - u ^ 2)

/-- The truncated fundamental domain `{|u|<1/2, √(1-u²) < v < T}`. -/
def trunc (T : ℝ) : Set (ℝ × ℝ) := {p | |p.1| < 1 / 2 ∧ hArc p.1 < p.2 ∧ p.2 < T}

/-- The open fundamental domain `{|u|<1/2, √(1-u²) < v}`. -/
def dom : Set (ℝ × ℝ) := {p | |p.1| < 1 / 2 ∧ hArc p.1 < p.2}

lemma continuous_hArc : Continuous hArc := by
  unfold hArc; fun_prop

lemma hArc_pos {u : ℝ} (hu : |u| < 1) : 0 < hArc u := by
  unfold hArc
  apply Real.sqrt_pos.2
  have := abs_lt.1 hu
  nlinarith

lemma hArc_le_one (u : ℝ) : hArc u ≤ 1 := by
  unfold hArc
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg u]

lemma hArc_ge {u : ℝ} (hu : |u| ≤ 1 / 2) : Real.sqrt 3 / 2 ≤ hArc u := by
  unfold hArc
  have h3 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
    rw [Real.sqrt_div (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h3]
  apply Real.sqrt_le_sqrt
  have := abs_le.1 hu
  nlinarith

lemma isOpen_trunc (T : ℝ) : IsOpen (trunc T) := by
  have h1 : IsOpen {p : ℝ × ℝ | |p.1| < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | hArc p.1 < p.2} :=
    isOpen_lt (continuous_hArc.comp continuous_fst) continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.2 < T} := isOpen_lt continuous_snd continuous_const
  exact (h1.inter (h2.inter h3) : _)

lemma isOpen_dom : IsOpen dom := by
  have h1 : IsOpen {p : ℝ × ℝ | |p.1| < 1 / 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | hArc p.1 < p.2} :=
    isOpen_lt (continuous_hArc.comp continuous_fst) continuous_snd
  exact h1.inter h2

lemma trunc_mono : Monotone trunc := by
  intro S T hST p hp
  exact ⟨hp.1, hp.2.1, hp.2.2.trans_le hST⟩

lemma iUnion_trunc : (⋃ n : ℕ, trunc n) = dom := by
  ext p
  simp only [mem_iUnion, trunc, dom, mem_setOf_eq]
  constructor
  · rintro ⟨n, h1, h2, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt p.2
    exact ⟨n, h1, h2, hn⟩

lemma trunc_subset_K (T : ℝ) :
    trunc T ⊆ Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (Real.sqrt 3 / 2) T := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨mem_Icc.2 (abs_le.1 h1.le), ?_⟩
  exact mem_Icc.2 ⟨(hArc_ge h1.le).trans h2.le, h3.le⟩

/-- Fubini on the truncated domain, `u` outside. -/
lemma setIntegral_trunc_v {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ × ℝ → E) (T : ℝ) (hF : IntegrableOn F (trunc T)) :
    ∫ p in trunc T, F p =
      ∫ u in Ioo (-(1 / 2) : ℝ) (1 / 2), ∫ v in Ioo (hArc u) T, F (u, v) := by
  have hm : MeasurableSet (trunc T) := (isOpen_trunc T).measurableSet
  rw [← integral_indicator hm, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff hm).2 hF)]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1; funext u
  by_cases hu : u ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)
  · rw [indicator_of_mem hu]
    have : (fun v => (trunc T).indicator F (u, v)) =
        (Ioo (hArc u) T).indicator (fun v => F (u, v)) := by
      funext v
      by_cases hv : v ∈ Ioo (hArc u) T
      · rw [indicator_of_mem hv, indicator_of_mem]
        exact ⟨abs_lt.2 ⟨hu.1, hu.2⟩, hv.1, hv.2⟩
      · rw [indicator_of_notMem hv, indicator_of_notMem]
        intro h; exact hv ⟨h.2.1, h.2.2⟩
    rw [this, integral_indicator measurableSet_Ioo]
  · rw [indicator_of_notMem hu]
    have : (fun v => (trunc T).indicator F (u, v)) = fun _ => 0 := by
      funext v
      rw [indicator_of_notMem]
      intro h; exact hu (abs_lt.1 h.1)
    rw [this]; simp

lemma integrableOn_trunc {F : ℝ × ℝ → ℂ} (hF : ContinuousOn F {p | 0 < p.2}) (T : ℝ) :
    IntegrableOn F (trunc T) := by
  have hK : IsCompact (Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (Real.sqrt 3 / 2) T) :=
    isCompact_Icc.prod isCompact_Icc
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ Icc (Real.sqrt 3 / 2) T ⊆ {p : ℝ × ℝ | 0 < p.2} := by
    rintro p ⟨-, h2⟩
    exact hpos.trans_le h2.1
  exact ((hF.mono hsub).integrableOn_compact hK).mono_set (trunc_subset_K T)

/-- Hypotheses on the flux `J = (Ju, Jv)` with divergence `dJu + dJv`. -/
structure Flux (Ju Jv dJu dJv : ℝ → ℝ → ℂ) : Prop where
  cJu : ContinuousOn (fun p : ℝ × ℝ => Ju p.1 p.2) {p | 0 < p.2}
  cJv : ContinuousOn (fun p : ℝ × ℝ => Jv p.1 p.2) {p | 0 < p.2}
  cdJu : ContinuousOn (fun p : ℝ × ℝ => dJu p.1 p.2) {p | 0 < p.2}
  cdJv : ContinuousOn (fun p : ℝ × ℝ => dJv p.1 p.2) {p | 0 < p.2}
  hasDerivU : ∀ u v, 0 < v → HasDerivAt (fun x => Ju x v) (dJu u v) u
  hasDerivV : ∀ u v, 0 < v → HasDerivAt (fun y => Jv u y) (dJv u v) v
  T_inv : ∀ u v, 0 < v → Ju (u + 1) v = Ju u v
  arc : ∀ u v : ℝ, |u| ≤ 1 / 2 → 0 < v → u ^ 2 + v ^ 2 = 1 →
    -(u * Ju u v + v * Jv u v) + (u * Ju (-u) v - v * Jv (-u) v) = 0

variable {Ju Jv dJu dJv : ℝ → ℝ → ℂ}

/-- The `∂v` part on the truncated domain. -/
lemma integral_trunc_dJv (h : Flux Ju Jv dJu dJv) {T : ℝ} (hT : 1 ≤ T) :
    ∫ p in trunc T, dJv p.1 p.2 =
      ∫ u in (-(1 / 2) : ℝ)..(1 / 2), (Jv u T - Jv u (hArc u)) := by
  rw [setIntegral_trunc_v _ T (integrableOn_trunc h.cdJv T)]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have hu' : |u| < 1 / 2 := abs_lt.2 hu
  have hpos : 0 < hArc u := hArc_pos (by linarith)
  have hle : hArc u ≤ T := (hArc_le_one u).trans hT
  simp only
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv => ?_) ?_
  · rw [uIcc_of_le hle] at hv
    exact h.hasDerivV u v (hpos.trans_le hv.1)
  · apply ContinuousOn.intervalIntegrable
    have hc : ContinuousOn (fun v : ℝ => dJv u v) (uIcc (hArc u) T) := by
      rw [uIcc_of_le hle]
      have := h.cdJv.comp (f := fun v : ℝ => (u, v)) (by fun_prop)
        (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (hArc u) T) fun v hv => hpos.trans_le hv.1
      exact this
    exact hc

/-- The `u`-section `{u | |u|<1/2, √(1-u²) < v}` of the domain at height `v`. -/
def sec (v : ℝ) : Set ℝ := {u | |u| < 1 / 2 ∧ hArc u < v}

/-- The half-width `√(1-v²)` of the gap of the section (zero for `v ≥ 1`). -/
noncomputable def aV (v : ℝ) : ℝ := Real.sqrt (1 - v ^ 2)

lemma isOpen_sec (v : ℝ) : IsOpen (sec v) := by
  have h1 : IsOpen {u : ℝ | |u| < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter (isOpen_lt continuous_hArc continuous_const)

/-- Fubini on the truncated domain, `v` outside. -/
lemma setIntegral_trunc_u {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ × ℝ → E) (T : ℝ) (hF : IntegrableOn F (trunc T)) :
    ∫ p in trunc T, F p =
      ∫ v in Ioo (Real.sqrt 3 / 2) T, ∫ u in sec v, F (u, v) := by
  have hm : MeasurableSet (trunc T) := (isOpen_trunc T).measurableSet
  rw [← integral_indicator hm, Measure.volume_eq_prod,
    integral_prod_symm _ ((integrable_indicator_iff hm).2 hF)]
  rw [← integral_indicator measurableSet_Ioo]
  congr 1; funext v
  by_cases hv : v ∈ Ioo (Real.sqrt 3 / 2) T
  · rw [indicator_of_mem hv]
    have : (fun u => (trunc T).indicator F (u, v)) =
        (sec v).indicator (fun u => F (u, v)) := by
      funext u
      by_cases hu : u ∈ sec v
      · rw [indicator_of_mem hu, indicator_of_mem]
        exact ⟨hu.1, hu.2, hv.2⟩
      · rw [indicator_of_notMem hu, indicator_of_notMem]
        intro h; exact hu ⟨h.1, h.2.1⟩
    rw [this, integral_indicator (isOpen_sec v).measurableSet]
  · rw [indicator_of_notMem hv]
    have : (fun u => (trunc T).indicator F (u, v)) = fun _ => 0 := by
      funext u
      rw [indicator_of_notMem]
      intro h
      exact hv ⟨(hArc_ge h.1.le).trans_lt h.2.1, h.2.2⟩
    rw [this]; simp

lemma aV_nonneg (v : ℝ) : 0 ≤ aV v := Real.sqrt_nonneg _

lemma aV_le {v : ℝ} (hv : Real.sqrt 3 / 2 ≤ v) : aV v ≤ 1 / 2 := by
  unfold aV
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith

lemma aV_of_one_le {v : ℝ} (hv : 1 ≤ v) : aV v = 0 := by
  unfold aV
  exact Real.sqrt_eq_zero_of_nonpos (by nlinarith)

lemma continuous_aV : Continuous aV := by unfold aV; fun_prop

lemma mem_sec_of_aV_lt {v u : ℝ} (hv : 0 < v) (hu : aV v < |u|) (hu2 : |u| < 1 / 2) :
    u ∈ sec v := by
  refine ⟨hu2, ?_⟩
  unfold hArc
  rw [Real.sqrt_lt' hv]
  have h0 : 0 ≤ aV v := aV_nonneg v
  by_cases h : 0 ≤ 1 - v ^ 2
  · have : aV v ^ 2 = 1 - v ^ 2 := Real.sq_sqrt h
    have : aV v ^ 2 < |u| ^ 2 := by gcongr
    rw [sq_abs] at this
    linarith
  · nlinarith [sq_nonneg u]

lemma aV_lt_of_mem_sec {v u : ℝ} (hv : 0 < v) (hu : u ∈ sec v) (hu0 : u ≠ 0) : aV v < |u| := by
  unfold aV
  have h1 := hu.2
  unfold hArc at h1
  rw [Real.sqrt_lt' hv] at h1
  rw [Real.sqrt_lt' (abs_pos.2 hu0), sq_abs]
  linarith

lemma sec_ae {v : ℝ} (hv : 0 < v) :
    sec v =ᵐ[volume] Ioo (-(1 / 2) : ℝ) (-aV v) ∪ Ioo (aV v) (1 / 2) := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simpa using (Set.countable_singleton (0 : ℝ)).ae_notMem volume
  filter_upwards [hne] with u hu0
  apply propext
  constructor
  · intro hu
    have h1 := aV_lt_of_mem_sec hv hu hu0
    have h2 := abs_lt.1 hu.1
    rcases le_or_gt 0 u with h | h
    · rw [abs_of_nonneg h] at h1
      exact Or.inr ⟨h1, h2.2⟩
    · rw [abs_of_neg h] at h1
      exact Or.inl ⟨h2.1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := aV_nonneg v
      refine mem_sec_of_aV_lt hv ?_ ?_
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_lt]; constructor <;> linarith
    · have := aV_nonneg v
      refine mem_sec_of_aV_lt hv ?_ ?_
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_lt]; constructor <;> linarith

variable {Ju Jv dJu dJv : ℝ → ℝ → ℂ}

lemma continuousOn_dJu_slice (h : Flux Ju Jv dJu dJv) {v : ℝ} (hv : 0 < v) :
    ContinuousOn (fun u => dJu u v) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  have := h.cdJu.comp (f := fun u : ℝ => (u, v)) (by fun_prop)
    (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (-(1 / 2) : ℝ) (1 / 2)) fun u _ => hv
  exact this

lemma integral_Ioo_dJu (h : Flux Ju Jv dJu dJv) {v : ℝ} (hv : 0 < v) {a b : ℝ}
    (ha : -(1 / 2) ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    ∫ u in Ioo a b, dJu u v = Ju b v - Ju a v := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h.hasDerivU u v hv) ?_
  apply ContinuousOn.intervalIntegrable
  refine (continuousOn_dJu_slice h hv).mono ?_
  rw [uIcc_of_le hab]
  exact Icc_subset_Icc ha hb

/-- The `u`-integral of `∂uJu` over the section at height `v`. -/
lemma integral_sec_dJu (h : Flux Ju Jv dJu dJv) {v : ℝ} (hv : Real.sqrt 3 / 2 ≤ v) :
    ∫ u in sec v, dJu u v = Ju (-aV v) v - Ju (aV v) v := by
  have hv0 : 0 < v := lt_of_lt_of_le (by positivity) hv
  have h0 := aV_nonneg v
  have h1 := aV_le hv
  rw [setIntegral_congr_set (sec_ae hv0)]
  have hint : ∀ {a b : ℝ}, -(1 / 2) ≤ a → b ≤ 1 / 2 →
      IntegrableOn (fun u => dJu u v) (Ioo a b) := fun ha hb =>
    ((continuousOn_dJu_slice h hv0).integrableOn_Icc).mono_set
      ((Ioo_subset_Icc_self).trans (Icc_subset_Icc ha hb))
  rw [setIntegral_union _ measurableSet_Ioo (hint le_rfl (by linarith)) (hint (by linarith) le_rfl)]
  · rw [integral_Ioo_dJu h hv0 le_rfl (by linarith) (by linarith),
      integral_Ioo_dJu h hv0 (by linarith) (by linarith) le_rfl]
    have := h.T_inv (-(1 / 2)) v hv0
    rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at this
    rw [this]; ring
  · rw [Set.disjoint_left]
    intro u hu1 hu2
    linarith [hu1.2, hu2.1]

lemma hasDerivAt_hArc {x : ℝ} (hx : |x| < 1) : HasDerivAt hArc (-x / hArc x) x := by
  have h1 : (0 : ℝ) < 1 - x ^ 2 := by
    have := abs_lt.1 hx; nlinarith
  have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_sub 1
  have := h2.sqrt h1.ne'
  have hp : 0 < hArc x := hArc_pos hx
  unfold hArc at hp ⊢
  convert this using 1
  field_simp

lemma continuousOn_Ju_aV (h : Flux Ju Jv dJu dJv) (σ : ℝ) :
    ContinuousOn (fun v => Ju (σ * aV v) v) (Ici (Real.sqrt 3 / 2)) := by
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have := h.cJu.comp (f := fun v : ℝ => (σ * aV v, v))
    (by have := continuous_aV; fun_prop)
    (t := {p : ℝ × ℝ | 0 < p.2}) (s := Ici (Real.sqrt 3 / 2)) fun v hv => hpos.trans_le hv
  exact this

/-- Change of variables `v = √(1-u²)` along the arc. -/
lemma integral_arc_subst (h : Flux Ju Jv dJu dJv) (σ : ℝ) :
    ∫ v in (Real.sqrt 3 / 2)..1, Ju (σ * aV v) v =
      ∫ u in (0 : ℝ)..(1 / 2), (u / hArc u) • Ju (σ * u) (hArc u) := by
  have hf : ∀ x ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt hArc (-x / hArc x) x := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    exact hasDerivAt_hArc (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hf' : ContinuousOn (fun x => -x / hArc x) (uIcc (0 : ℝ) (1 / 2)) := by
    intro x hx
    rw [uIcc_of_le (by norm_num)] at hx
    have hp : 0 < hArc x := hArc_pos (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact (continuous_neg.continuousAt.div (continuous_hArc.continuousAt) hp.ne').continuousWithinAt
  have himg : hArc '' uIcc (0 : ℝ) (1 / 2) ⊆ Ici (Real.sqrt 3 / 2) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [uIcc_of_le (by norm_num)] at hx
    exact hArc_ge (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  have key := intervalIntegral.integral_deriv_smul_comp' hf hf'
    ((continuousOn_Ju_aV h σ).mono himg)
  have h0 : hArc 0 = 1 := by simp [hArc]
  have h12 : hArc (1 / 2) = Real.sqrt 3 / 2 := by
    unfold hArc
    rw [show (1 : ℝ) - (1 / 2) ^ 2 = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h0, h12] at key
  have e : ∫ u in (0 : ℝ)..(1 / 2), (u / hArc u) • Ju (σ * u) (hArc u) =
      -∫ x in (0 : ℝ)..(1 / 2), (-x / hArc x) • ((fun v => Ju (σ * aV v) v) ∘ hArc) x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    have hx1 : |x| < 1 := by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]
    have : aV (hArc x) = x := by
      unfold aV hArc
      rw [Real.sq_sqrt (by have := abs_lt.1 hx1; nlinarith),
        show (1 : ℝ) - (1 - x ^ 2) = x ^ 2 by ring, Real.sqrt_sq hx.1]
    simp only [Function.comp, this, neg_div, neg_smul, neg_neg]
  rw [e, key, intervalIntegral.integral_symm]

lemma sqrt3_half_le_one : Real.sqrt 3 / 2 ≤ 1 := by
  have : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  linarith

lemma arc_intervalIntegrable (h : Flux Ju Jv dJu dJv) (σ : ℝ) :
    IntervalIntegrable (fun u => (u / hArc u) • Ju (σ * u) (hArc u)) volume 0 (1 / 2) := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le (by norm_num)]
  have hp : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 < hArc u := fun u hu =>
    hArc_pos (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
  refine ContinuousOn.smul (M := ℝ) (X := ℂ) ?_ ?_
  · exact continuousOn_id.div continuous_hArc.continuousOn fun u hu => (hp u hu).ne'
  · have := h.cJu.comp (f := fun u : ℝ => (σ * u, hArc u))
      (by have := continuous_hArc; fun_prop)
      (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (0 : ℝ) (1 / 2)) fun u hu => hp u hu
    exact this

/-- The `∂u` part on the truncated domain, as an arc integral. -/
lemma integral_trunc_dJu (h : Flux Ju Jv dJu dJv) {T : ℝ} (hT : 1 ≤ T) :
    ∫ p in trunc T, dJu p.1 p.2 =
      ∫ u in (0 : ℝ)..(1 / 2), (u / hArc u) • (Ju (-u) (hArc u) - Ju u (hArc u)) := by
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have h1 := sqrt3_half_le_one
  rw [setIntegral_trunc_u _ T (integrableOn_trunc h.cdJu T)]
  have e1 : ∫ v in Ioo (Real.sqrt 3 / 2) T, ∫ u in sec v, dJu u v =
      ∫ v in Ioo (Real.sqrt 3 / 2) T, (Ju (-1 * aV v) v - Ju (1 * aV v) v) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
    simp only [neg_mul, one_mul]
    exact integral_sec_dJu h hv.1.le
  rw [e1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (h1.trans hT)]
  set G : ℝ → ℂ := fun v => Ju (-1 * aV v) v - Ju (1 * aV v) v with hGdef
  have hG : ContinuousOn G (Ici (Real.sqrt 3 / 2)) :=
    (continuousOn_Ju_aV h (-1)).sub (continuousOn_Ju_aV h 1)
  have hGi : ∀ x y, x ∈ Icc (Real.sqrt 3 / 2) T → y ∈ Icc (Real.sqrt 3 / 2) T →
      IntervalIntegrable G volume x y := fun x y hx hy =>
    ContinuousOn.intervalIntegrable
      (hG.mono ((uIcc_subset_Icc hx hy).trans Icc_subset_Ici_self))
  have hmem1 : (1 : ℝ) ∈ Icc (Real.sqrt 3 / 2) T := ⟨h1, hT⟩
  have hmema : Real.sqrt 3 / 2 ∈ Icc (Real.sqrt 3 / 2) T := ⟨le_rfl, h1.trans hT⟩
  have hmemT : T ∈ Icc (Real.sqrt 3 / 2) T := ⟨h1.trans hT, le_rfl⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hGi _ _ hmema hmem1)
    (hGi _ _ hmem1 hmemT)]
  have hz : ∫ v in (1 : ℝ)..T, G v = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1 : ℝ)) (b := T) (μ := volume)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hT] at hv
    simp [hGdef, aV_of_one_le hv.1]
  rw [hz, add_zero]
  simp only [hGdef]
  rw [intervalIntegral.integral_sub (((continuousOn_Ju_aV h (-1)).mono (fun z hz => by
      rw [uIcc_of_le h1] at hz; exact hz.1)).intervalIntegrable)
    (((continuousOn_Ju_aV h 1).mono (fun z hz => by
      rw [uIcc_of_le h1] at hz; exact hz.1)).intervalIntegrable),
    integral_arc_subst h (-1), integral_arc_subst h 1, ← intervalIntegral.integral_sub]
  · refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [neg_mul, one_mul, smul_sub]
  · exact arc_intervalIntegrable h _
  · exact arc_intervalIntegrable h _

lemma continuousOn_Jv_arc (h : Flux Ju Jv dJu dJv) (σ : ℝ) :
    ContinuousOn (fun u => Jv (σ * u) (hArc u)) (Icc (0 : ℝ) (1 / 2)) := by
  have hp : ∀ u ∈ Icc (0 : ℝ) (1 / 2), 0 < hArc u := fun u hu =>
    hArc_pos (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have := h.cJv.comp (f := fun u : ℝ => (σ * u, hArc u))
    (by have := continuous_hArc; fun_prop)
    (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (0 : ℝ) (1 / 2)) fun u hu => hp u hu
  exact this

lemma continuousOn_Jv_arc' (h : Flux Ju Jv dJu dJv) :
    ContinuousOn (fun u => Jv u (hArc u)) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
  have hp : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), 0 < hArc u := fun u hu =>
    hArc_pos (by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2])
  have := h.cJv.comp (f := fun u : ℝ => (u, hArc u))
    (by have := continuous_hArc; fun_prop)
    (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (-(1 / 2) : ℝ) (1 / 2)) fun u hu => hp u hu
  exact this

/-- The arc term `∫_{-1/2}^{1/2} Jv(u, √(1-u²)) du` folded onto `[0,1/2]`. -/
lemma integral_Jv_arc (h : Flux Ju Jv dJu dJv) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv u (hArc u) =
      ∫ u in (0 : ℝ)..(1 / 2), (Jv u (hArc u) + Jv (-u) (hArc u)) := by
  have hc1 := continuousOn_Jv_arc h 1
  have hc2 := continuousOn_Jv_arc h (-1)
  have hc := continuousOn_Jv_arc' h
  have hint : IntervalIntegrable (fun u => Jv u (hArc u)) volume (0 : ℝ) (1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hc.mono (Icc_subset_Icc (by norm_num) le_rfl)
  have hint' : IntervalIntegrable (fun u => Jv u (hArc u)) volume (-(1 / 2) : ℝ) 0 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    exact hc.mono (Icc_subset_Icc le_rfl (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint' hint]
  rw [intervalIntegral.integral_add ?_ ?_, add_comm]
  · congr 1
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1 / 2)
      (fun u => Jv u (hArc (-u)))
    simp only [neg_neg, neg_zero] at this
    rw [this]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp [hArc]
  · exact hint
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num)]
    simpa using hc2

lemma arc_pointwise (h : Flux Ju Jv dJu dJv) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 2)) :
    (u / hArc u) • (Ju (-u) (hArc u) - Ju u (hArc u)) = Jv u (hArc u) + Jv (-u) (hArc u) := by
  have hab : |u| < 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hp := hArc_pos hab
  have hsq : u ^ 2 + hArc u ^ 2 = 1 := by
    unfold hArc
    rw [Real.sq_sqrt (by have := abs_lt.1 hab; nlinarith)]; ring
  have := h.arc u (hArc u) (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2]) hp hsq
  rw [Complex.real_smul]
  have hp' : (hArc u : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp
  linear_combination this

/-- On the truncated domain, the integral of the divergence is the top flux. -/
lemma integral_trunc_div (h : Flux Ju Jv dJu dJv) {T : ℝ} (hT : 1 ≤ T) :
    ∫ p in trunc T, (dJu p.1 p.2 + dJv p.1 p.2) = ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv u T := by
  rw [integral_add (integrableOn_trunc h.cdJu T) (integrableOn_trunc h.cdJv T),
    integral_trunc_dJu h hT, integral_trunc_dJv h hT]
  have hc := continuousOn_Jv_arc' h
  have hT0 : (0 : ℝ) < T := by linarith
  have hcT : ContinuousOn (fun u => Jv u T) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    have := h.cJv.comp (f := fun u : ℝ => (u, T)) (by fun_prop)
      (t := {p : ℝ × ℝ | 0 < p.2}) (s := Icc (-(1 / 2) : ℝ) (1 / 2)) fun u _ => hT0
    exact this
  rw [intervalIntegral.integral_sub
    (hcT.intervalIntegrable_of_Icc (by norm_num))
    (hc.intervalIntegrable_of_Icc (by norm_num)), integral_Jv_arc h]
  have hU : ∫ u in (0 : ℝ)..(1 / 2), (u / hArc u) • (Ju (-u) (hArc u) - Ju u (hArc u)) =
      ∫ u in (0 : ℝ)..(1 / 2), (Jv u (hArc u) + Jv (-u) (hArc u)) :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [uIcc_of_le (by norm_num)] at hu; exact arc_pointwise h hu)
  rw [hU]
  abel

/-- **Divergence theorem on the open fundamental domain.** -/
theorem integral_dom_div (h : Flux Ju Jv dJu dJv)
    (hint : IntegrableOn (fun p : ℝ × ℝ => dJu p.1 p.2 + dJv p.1 p.2) dom)
    (hdecay : Tendsto (fun T : ℝ => ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv u T) atTop (𝓝 0)) :
    ∫ p in dom, (dJu p.1 p.2 + dJv p.1 p.2) = 0 := by
  have hlim := tendsto_setIntegral_of_monotone (μ := volume)
    (s := fun n : ℕ => trunc n) (fun n => (isOpen_trunc n).measurableSet)
    (fun a b hab => trunc_mono (by exact_mod_cast hab))
    (f := fun p : ℝ × ℝ => dJu p.1 p.2 + dJv p.1 p.2) (by rwa [iUnion_trunc])
  rw [iUnion_trunc] at hlim
  have h2 : Tendsto (fun n : ℕ => ∫ p in trunc n, (dJu p.1 p.2 + dJv p.1 p.2)) atTop (𝓝 0) := by
    have := hdecay.comp tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp]
    rw [integral_trunc_div h (by exact_mod_cast hn)]
  exact tendsto_nhds_unique hlim h2

/-- The open fundamental domain as `{|u| < 1/2, u²+v² > 1, v > 0}`. -/
lemma dom_eq : dom = {p : ℝ × ℝ | |p.1| < 1 / 2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2} := by
  ext p
  simp only [dom, mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hp : 0 < p.2 := lt_of_le_of_lt (Real.sqrt_nonneg _) h2
    refine ⟨h1, ?_, hp⟩
    unfold hArc at h2
    rw [Real.sqrt_lt' hp] at h2
    linarith
  · rintro ⟨h1, h2, hp⟩
    refine ⟨h1, ?_⟩
    unfold hArc
    rw [Real.sqrt_lt' hp]
    linarith

/-- **Stokes / divergence theorem on `fdo`** (in `(u,v)` coordinates): for a flux `J = (Ju, Jv)` with
continuous partials on `v > 0`, `T`-periodic `Ju`, the arc compatibility condition and vanishing
top flux, an integrable divergence integrates to `0` over
`{|u| < 1/2, u²+v² > 1, v > 0}`. -/
theorem integral_fdo_div (h : Flux Ju Jv dJu dJv)
    (hint : IntegrableOn (fun p : ℝ × ℝ => dJu p.1 p.2 + dJv p.1 p.2)
      {p : ℝ × ℝ | |p.1| < 1 / 2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2})
    (hdecay : Tendsto (fun T : ℝ => ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Jv u T) atTop (𝓝 0)) :
    ∫ p in {p : ℝ × ℝ | |p.1| < 1 / 2 ∧ 1 < p.1 ^ 2 + p.2 ^ 2 ∧ 0 < p.2},
      (dJu p.1 p.2 + dJv p.1 p.2) = 0 := by
  rw [← dom_eq] at hint ⊢
  exact integral_dom_div h hint hdecay

end DirichletWeylBound.POS.FdoStokes
