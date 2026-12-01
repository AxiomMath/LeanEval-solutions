module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PoincareFourier
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.NonholomorphicEisenstein

open Complex MeasureTheory PoincareSeries PoincareFourier KloostermanCosets CongruenceSubgroup
open scoped Topology

/-- The actual Eisenstein seed on positive heights. -/
def heightPower (s : ℂ) (y : ℝ) : ℂ := (y : ℂ)^s

/-- Actual GammaInfinity-left-coset summand, including the frozen inverse nebentypus. -/
def summand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (z : UpperHalfPlane) : ℂ := term χ 0 (heightPower s) u z

/-- The genuine nonholomorphic Eisenstein function, initially on Re(s)>1. -/
def eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : UpperHalfPlane) : ℂ :=
  PoincareSeries.series χ 0 (heightPower s) z

theorem eisenstein_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : UpperHalfPlane) :
    eisenstein χ s z = ∑' u : LeftCoset q, summand χ s u z := rfl

/-- Canonical primitive bottom rows; the two central signs has already been quotiented out. -/
def row {q : ℕ} (u : LeftCoset q) : Fin 2 → ℤ := (canonicalRow u).val

theorem row_injective (q : ℕ) : Function.Injective (@row q) :=
  Subtype.val_injective.comp (canonicalRow_bijective q).injective

theorem summand_canonical {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (z : UpperHalfPlane) : summand χ s u z =
      (nebentypus χ (canonicalRepresentative u))⁻¹ *
        (((canonicalRepresentative u).val • z).im : ℂ)^s := by
  unfold summand
  conv_lhs => rw [← (canonicalRepresentative_spec u).1, term_coset]
  simp [PoincareSeries.matrixTerm,seed,heightPower]

theorem norm_summand {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (u : LeftCoset q) (z : UpperHalfPlane) : ‖summand χ s u z‖ =
      z.im^s.re * ‖(row u 0 : ℂ)*(z : ℂ)+(row u 1 : ℂ)‖^(-(2*s.re)) := by
  rw [summand_canonical,norm_mul,norm_inv,norm_nebentypus,inv_one,one_mul,
    norm_cpow_eq_rpow_re_of_pos ((canonicalRepresentative u).val • z).im_pos,
    im_smul_eq_div_norm_sq]
  rw [Real.div_rpow z.im_pos.le (sq_nonneg _),div_eq_mul_inv,
    ← Real.rpow_neg (sq_nonneg _),← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (norm_nonneg _)]
  dsimp [row,canonicalRow,denominator]
  congr 2
  ring

/-- Positive-definite denominator comparison with real exponent, valid down to Re(s)>1. -/
theorem norm_summand_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 ≤ s.re)
    (u : LeftCoset q) (z : UpperHalfPlane) :
    ‖summand χ s u z‖ ≤ z.im^s.re * EisensteinSeries.r z^(-(2*s.re)) * ‖row u‖^(-(2*s.re)) := by
  rw [norm_summand,mul_assoc]
  exact mul_le_mul_of_nonneg_left (EisensteinSeries.summand_bound z (by positivity) (row u))
    (Real.rpow_nonneg z.im_pos.le _)

/-- Absolute convergence of the actual coset series on the sharp convergent half-plane. -/
theorem summable_norm_summand {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) (z : UpperHalfPlane) : Summable (fun u : LeftCoset q => ‖summand χ s u z‖) := by
  have h := ((EisensteinSeries.summable_one_div_norm_rpow (by linarith : 2 < 2*s.re)).comp_injective
    (row_injective q)).mul_left (z.im^s.re * EisensteinSeries.r z^(-(2*s.re)))
  exact h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => norm_summand_le χ (by linarith) u z)

theorem summable_summand {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) (z : UpperHalfPlane) : Summable (fun u : LeftCoset q => summand χ s u z) :=
  (summable_norm_summand χ hs z).of_norm

/-- Genuine nebentypus automorphy of the actual function. -/
theorem eisenstein_smul {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ)
    (g : Gamma0 q) (z : UpperHalfPlane) :
    eisenstein χ s (g.val • z) = nebentypus χ g * eisenstein χ s z :=
  PoincareSeries.series_smul χ 0 (heightPower s) g z

/-- Every canonical primitive integer row has max-norm at least one. -/
theorem one_le_norm_row {q : ℕ} (u : LeftCoset q) : 1 ≤ ‖row u‖ := by
  have hc : Canonical (row u) := (canonicalRow u).property.2.2
  rw [EisensteinSeries.norm_eq_max_natAbs]
  push_cast
  rcases hc with hc | ⟨_,hd⟩
  · apply le_max_of_le_left
    exact_mod_cast (show 1 ≤ (row u 0).natAbs by omega)
  · apply le_max_of_le_right
    simp [hd]

/-- Continuous positive comparison constant for the primitive-row majorant. -/
def comparison (z : UpperHalfPlane) (s : ℂ) : ℝ :=
  z.im^s.re * EisensteinSeries.r z^(-(2*s.re))

theorem continuous_r : Continuous EisensteinSeries.r := by
  unfold EisensteinSeries.r EisensteinSeries.r1
  apply Continuous.min UpperHalfPlane.continuous_im
  apply Real.continuous_sqrt.comp
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro z
  have := z.im_pos
  nlinarith [sq_nonneg z.re]

theorem continuous_comparison : Continuous (fun p : UpperHalfPlane × ℂ => comparison p.1 p.2) := by
  unfold comparison
  apply Continuous.mul
  · exact (UpperHalfPlane.continuous_im.comp continuous_fst).rpow
      (Complex.continuous_re.comp continuous_snd) (fun p => Or.inl p.1.im_pos.ne')
  · exact (continuous_r.comp continuous_fst).rpow (by fun_prop)
      (fun p => Or.inl (EisensteinSeries.r_pos p.1).ne')

/-- One lower exponent controls every larger real part because primitive row norms exceed one. -/
theorem norm_summand_le_lower_exponent {q : ℕ} (χ : DirichletCharacter ℂ q)
    {σ : ℝ} (hσ : 0 ≤ σ) {s : ℂ} (hs : σ ≤ s.re) (u : LeftCoset q) (z : UpperHalfPlane) :
    ‖summand χ s u z‖ ≤ comparison z s * ‖row u‖^(-(2*σ)) := by
  apply (norm_summand_le χ (hσ.trans hs) u z).trans
  apply mul_le_mul_of_nonneg_left
  · exact Real.rpow_le_rpow_of_exponent_le (one_le_norm_row u) (by linarith)
  · exact mul_nonneg (Real.rpow_nonneg z.im_pos.le _)
      (Real.rpow_nonneg (EisensteinSeries.r_pos z).le _)

/-- Uniform absolute majorant on any compact subset of the joint convergent half-plane. -/
theorem compact_majorant {q : ℕ} (χ : DirichletCharacter ℂ q)
    {K : Set (UpperHalfPlane × ℂ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, 1 < p.2.re) :
    ∃ M : LeftCoset q → ℝ, Summable M ∧ ∀ u p, p ∈ K → ‖summand χ p.2 u p.1‖ ≤ M u := by
  by_cases hne : K.Nonempty
  · obtain ⟨p,hp,hmin⟩ := hK.exists_isMinOn hne
      (Complex.continuous_re.comp continuous_snd).continuousOn
    change ∀ v ∈ K, p.2.re ≤ v.2.re at hmin
    obtain ⟨B,hB⟩ := hK.bddAbove_image continuous_comparison.continuousOn
    refine ⟨fun u => B * ‖row u‖^(-(2*p.2.re)), ?_, ?_⟩
    · exact ((EisensteinSeries.summable_one_div_norm_rpow (by linarith [hKs p hp])).comp_injective
        (row_injective q)).mul_left B
    · intro u v hv
      apply (norm_summand_le_lower_exponent χ (by linarith [hKs p hp]) (hmin v hv) u v.1).trans
      exact mul_le_mul_of_nonneg_right (hB ⟨v,hv,rfl⟩) (Real.rpow_nonneg (norm_nonneg _) _)
  · refine ⟨fun _ => 0, summable_zero, ?_⟩
    intro u p hp
    exact (hne ⟨p,hp⟩).elim

/-- Joint continuity of each actual summand for positive height. -/
theorem continuous_summand {q : ℕ} (χ : DirichletCharacter ℂ q) (u : LeftCoset q) :
    Continuous (fun p : UpperHalfPlane × ℂ => summand χ p.2 u p.1) := by
  simp_rw [summand_canonical]
  have hh : Continuous (fun p : UpperHalfPlane × ℂ =>
      (((canonicalRepresentative u).val • p.1).im : ℂ)) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.comp
      ((continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ (canonicalRepresentative u).val)).comp continuous_fst))
  exact continuous_const.mul (hh.cpow continuous_snd (fun p =>
    Complex.ofReal_mem_slitPlane.mpr ((canonicalRepresentative u).val • p.1).im_pos))

/-- Uniform convergence on every joint compact set inside the convergent half-plane. -/
theorem uniform_on_compact {q : ℕ} (χ : DirichletCharacter ℂ q)
    {K : Set (UpperHalfPlane × ℂ)} (hK : IsCompact K) (hKs : ∀ p ∈ K, 1 < p.2.re) :
    TendstoUniformlyOn (fun t : Finset (LeftCoset q) => fun p : UpperHalfPlane × ℂ =>
      ∑ u ∈ t, summand χ p.2 u p.1) (fun p => eisenstein χ p.2 p.1) Filter.atTop K := by
  obtain ⟨M,hM,hb⟩ := compact_majorant χ hK hKs
  exact tendstoUniformlyOn_tsum hM hb

theorem locally_uniform_summable {q : ℕ} (χ : DirichletCharacter ℂ q) :
    SummableLocallyUniformlyOn (fun u : LeftCoset q => fun p : UpperHalfPlane × ℂ =>
      summand χ p.2 u p.1) {p | 1 < p.2.re} := by
  apply SummableLocallyUniformlyOn_of_locally_bounded
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
  intro K hKs hK
  exact compact_majorant χ hK (fun p hp => hKs hp)

/-- Joint continuity of the actual Eisenstein function on Re(s)>1. -/
theorem continuousOn_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ContinuousOn (fun p : UpperHalfPlane × ℂ => eisenstein χ p.2 p.1) {p | 1 < p.2.re} := by
  apply ((hasSumLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp
    (locally_uniform_summable χ).hasSumLocallyUniformlyOn)).continuousOn
  exact Filter.Frequently.of_forall (fun t =>
    (continuous_finsetSum t (fun u _ => continuous_summand χ u)).continuousOn)

/-- Each summand is entire in the spectral parameter at a fixed point. -/
theorem differentiable_summand {q : ℕ} (χ : DirichletCharacter ℂ q)
    (u : LeftCoset q) (z : UpperHalfPlane) : Differentiable ℂ (fun s => summand χ s u z) := by
  simp_rw [summand_canonical]
  apply Differentiable.const_mul
  apply differentiable_id.const_cpow
  left
  exact_mod_cast ((canonicalRepresentative u).val • z).im_pos.ne'

/-- Holomorphy of the genuine function follows from the proved local uniform convergence. -/
theorem differentiableOn_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) (z : UpperHalfPlane) :
    DifferentiableOn ℂ (fun s => eisenstein χ s z) {s | 1 < s.re} := by
  have h := (locally_uniform_summable χ).comp (fun s : ℂ => (z,s))
    (show Set.MapsTo (fun s : ℂ => (z,s)) {s | 1 < s.re} {p | 1 < p.2.re} from fun _ h => h)
    (continuous_const.prodMk continuous_id).continuousOn
  exact h.differentiableOn (isOpen_lt continuous_const Complex.continuous_re)
    (fun u _ _ => (differentiable_summand χ u z).differentiableAt)

/-- Fixed-parameter continuity in the upper-half-plane variable. -/
theorem continuous_eisenstein {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Continuous (eisenstein χ s) := by
  exact (continuousOn_eisenstein χ).comp_continuous (f := fun z : UpperHalfPlane => (z,s))
    (continuous_id.prodMk continuous_const) (fun _ => hs)

theorem summand_identity {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (z : UpperHalfPlane) :
    summand χ s (PoincareSeries.coset 1) z = (z.im : ℂ)^s := by
  simp [summand,term_coset,PoincareSeries.matrixTerm,seed,heightPower]

/-- Exact identity-plus-positive-bottom-row expansion of the actual function. -/
theorem eisenstein_eq_positive_rows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    eisenstein χ s z = (z.im : ℂ)^s +
      ∑' r : ℕ+, ∑ d : (ZMod (q*(r : ℕ)))ˣ, ∑' k : ℤ,
        PoincareSeries.matrixTerm χ 0 (heightPower s)
          (rowRepresentative (dvd_mul_right q (r : ℕ)) d k) z := by
  let F := fun u : LeftCoset q => summand χ s u z
  have hF : Summable F := summable_summand χ hs z
  have hG : Summable (fun u : GeometricIndex q => F (indexCoset u)) :=
    hF.comp_injective (indexCoset_bijective q).injective
  have hP : Summable (fun u : PositiveIndex q => F (positiveCoset u)) :=
    hF.comp_injective positiveCoset_injective
  rw [eisenstein_eq_tsum, ← (geometricEquiv q).tsum_eq F]
  change (∑' u : GeometricIndex q, F (indexCoset u)) = _
  rw [(hG.comp_injective Sum.inl_injective).tsum_sum (hG.comp_injective Sum.inr_injective)]
  change (∑' _ : Unit, F (PoincareSeries.coset 1)) +
    (∑' u : PositiveIndex q, F (positiveCoset u)) = _
  rw [tsum_fintype,Fintype.sum_unique]
  have hid : F (PoincareSeries.coset 1) = (z.im : ℂ)^s := summand_identity χ s z
  rw [hid]
  congr 1
  change (∑' u : (Σ r : ℕ+, (ZMod (q*(r : ℕ)))ˣ × ℤ), F (positiveCoset u)) = _
  rw [hP.tsum_sigma]
  apply tsum_congr
  intro r
  have hr := hP.sigma_factor r
  rw [hr.tsum_prod,tsum_fintype]
  rfl

/-- Absolute convergence is retained under the full positive-row reindexing. -/
theorem summable_norm_positive_rows {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) (z : UpperHalfPlane) :
    Summable (fun u : PositiveIndex q => ‖PoincareSeries.matrixTerm χ 0 (heightPower s)
      (positiveRepresentative u) z‖) := by
  have h := (summable_norm_summand χ hs z).comp_injective positiveCoset_injective
  simpa only [Function.comp_def,summand,positiveCoset,term_coset] using h

end DirichletWeylBound.NonholomorphicEisenstein
