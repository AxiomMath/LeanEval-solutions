module

public import Mathlib

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ S4: the Whittaker function `Wh` (BLUEPRINT-POS-R7.md §1; notes/POS-SHIM1.md §3)

Concrete definition of the decaying solution of the weight-`1/2` Whittaker ODE
`-v² a'' + (4π²v² − πv) a − (v/2) a' = (λ/4) a`
(`= v^{-1/4} W_{1/4, μ}(4πv)` with `μ = √(1/4 − λ)/2`; the Shimura correspondence halves the spectral parameter, so the
index is `ν/2`, `ν = √(1/4 − λ)`; numerically checked: the ODE holds and `2y∫₀^∞ shimWeight(y,v) Wh(v) dv =
15.0623… · √y K_ν(2πy)` for all `y, λ`).

* `whittakerW κ μ t`: `W_{κ,μ}(t) = t^{μ+1/2} e^{−t/2}/Γ(μ−κ+1/2) ∫₀^∞ e^{−ts} s^{μ−κ−1/2} (1+s)^{μ+κ−1/2} ds`;
* `Wh lam v = Re (v^{−1/4} W_{1/4, μ}(4πv))` (the function is real);
* `whOp c a v`: the ODE operator; `ode_unique`: a polynomially bounded solution is a multiple of a decaying one.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology

/-- The Whittaker function `W_{κ,μ}(t)` for `t > 0`, `Re(μ − κ) > −1/2`, by its Laplace-type integral representation. -/
def whittakerW (κ μ : ℂ) (t : ℝ) : ℂ :=
  ((t : ℂ) ^ (μ + 1 / 2) * Complex.exp (-(t : ℂ) / 2) / Complex.Gamma (μ - κ + 1 / 2)) *
    ∫ s in Ioi (0 : ℝ), Complex.exp (-(t : ℂ) * s) * (s : ℂ) ^ (μ - κ - 1 / 2) * (1 + (s : ℂ)) ^ (μ + κ - 1 / 2)

/-- The Whittaker index `μ = √(1/4 − λ)/2` of the weight-`1/2` eigenfunction with `Δ`-eigenvalue `λ`. -/
def whitIndex (lam : ℝ) : ℂ := Complex.sqrt (1 / 4 - (lam : ℂ)) / 2

/-- **The Whittaker function** `Wh_λ(v) = Re (v^{−1/4} W_{1/4, μ}(4πv))`, the decaying solution of
`whOp (λ/4) a = 0`. -/
def Wh (lam : ℝ) (v : ℝ) : ℝ :=
  (((v : ℂ) ^ (-(1 / 4 : ℂ))) * whittakerW (1 / 4) (whitIndex lam) (4 * Real.pi * v)).re

/-- The Whittaker ODE operator `a ↦ −v² a'' + (4π²v² − πv) a − (v/2) a' − c a`. -/
def whOp (c : ℂ) (a : ℝ → ℂ) (v : ℝ) : ℂ :=
  -(v : ℂ) ^ 2 * deriv (deriv a) v + (4 * Real.pi ^ 2 * (v : ℂ) ^ 2 - Real.pi * v) * a v -
    (v : ℂ) / 2 * deriv a v - c * a v

/-! ### Uniqueness of the decaying solution -/

section Uniqueness

/-- Regularity facts from `C²` on `(0,∞)`. -/
theorem contDiffOn_two_aux {a : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0)) {v : ℝ} (hv : 0 < v) :
    HasDerivAt a (deriv a v) v ∧ HasDerivAt (deriv a) (deriv (deriv a) v) v := by
  have h2 : ContDiffOn ℝ (1 + 1) a (Ioi 0) := by
    rw [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num]; exact ha
  obtain ⟨hd, -, hd'⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioi).1 h2
  have hmem : Ioi (0 : ℝ) ∈ 𝓝 v := isOpen_Ioi.mem_nhds hv
  have h1 : DifferentiableAt ℝ a v := (hd v hv).differentiableAt hmem
  have h1' : DifferentiableAt ℝ (deriv a) v :=
    ((hd'.differentiableOn (by norm_num)) v hv).differentiableAt hmem
  exact ⟨h1.hasDerivAt, h1'.hasDerivAt⟩

/-- The ODE in solved form: `a'' = A a + B a'`. -/
theorem whOp_solved {c : ℂ} {a : ℝ → ℂ} {v : ℝ} (hv : 0 < v) (h : whOp c a v = 0) :
    deriv (deriv a) v = ((4 * Real.pi ^ 2 * (v : ℂ) ^ 2 - Real.pi * v - c) / (v : ℂ) ^ 2) * a v +
      (-1 / (2 * (v : ℂ))) * deriv a v := by
  have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  unfold whOp at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hv0)
  field_simp
  linear_combination (-2) * h

/-- The Wronskian `√v (a W' − a' W)` of two solutions is constant. -/
theorem wronskian_const {c : ℂ} {a W : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hao : ∀ v, 0 < v → whOp c a v = 0)
    (hWo : ∀ v, 0 < v → whOp c W v = 0) :
    ∀ v, 0 < v → ((Real.sqrt v : ℝ) : ℂ) * (a v * deriv W v - deriv a v * W v) =
      ((Real.sqrt 1 : ℝ) : ℂ) * (a 1 * deriv W 1 - deriv a 1 * W 1) := by
  set f : ℝ → ℂ := fun v => ((Real.sqrt v : ℝ) : ℂ) * (a v * deriv W v - deriv a v * W v) with hf
  have hder : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt f 0 v := by
    intro v hv
    have hv : 0 < v := hv
    obtain ⟨ha1, ha2⟩ := contDiffOn_two_aux ha hv
    obtain ⟨hW1, hW2⟩ := contDiffOn_two_aux hW hv
    have hs : HasDerivAt (fun v : ℝ => ((Real.sqrt v : ℝ) : ℂ)) (((1 / (2 * Real.sqrt v) : ℝ)) : ℂ) v :=
      (Real.hasDerivAt_sqrt hv.ne').ofReal_comp
    have hw : HasDerivAt (fun v => a v * deriv W v - deriv a v * W v)
        (deriv a v * deriv W v + a v * deriv (deriv W) v -
          (deriv (deriv a) v * W v + deriv a v * deriv W v)) v :=
      (ha1.mul hW2).sub (ha2.mul hW1)
    refine HasDerivAt.congr_deriv (hs.mul hw) ?_
    have sa := whOp_solved hv (hao v hv)
    have sW := whOp_solved hv (hWo v hv)
    have hv0 : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
    have hsq : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    have hsq2 : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by
      exact_mod_cast Real.sq_sqrt hv.le
    rw [sa, sW]
    push_cast
    rw [← hsq2] at hv0 ⊢
    field_simp
    ring
  intro v hv
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (f := f) (𝕜 := ℝ) isPreconnected_Ioi
    (fun v hv => (hder v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (hder v hv).deriv) hv (show (1 : ℝ) ∈ Ioi 0 by norm_num)

/-- The coefficient `A(t) = (4π²t² − πt − c)/t²` of the solved ODE. -/
def odeA (c : ℂ) (t : ℝ) : ℂ := (4 * Real.pi ^ 2 * (t : ℂ) ^ 2 - Real.pi * t - c) / (t : ℂ) ^ 2

/-- The coefficient `B(t) = −1/(2t)` of the solved ODE. -/
def odeB (t : ℝ) : ℂ := -1 / (2 * (t : ℂ))

/-- The vector field `(y₁, y₂) ↦ (y₂, A y₁ + B y₂)` of the first-order system. -/
def odeField (c : ℂ) (t : ℝ) (y : ℂ × ℂ) : ℂ × ℂ := (y.2, odeA c t * y.1 + odeB t * y.2)

theorem odeField_lipschitz (c : ℂ) {t : ℝ} {M : ℝ} (hA : ‖odeA c t‖ ≤ M) (hB : ‖odeB t‖ ≤ M) :
    LipschitzWith (1 + 2 * M).toNNReal (odeField c t) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have hK : ((1 + 2 * M).toNNReal : ℝ) = 1 + 2 * M := Real.coe_toNNReal _ (by linarith)
  rw [hK, Prod.dist_eq (x := odeField c t x), Prod.dist_eq (x := x)]
  simp only [odeField]
  set D := max (dist x.1 y.1) (dist x.2 y.2) with hD
  have h1 : ‖x.1 - y.1‖ ≤ D := by rw [← dist_eq_norm]; exact le_max_left _ _
  have h2 : ‖x.2 - y.2‖ ≤ D := by rw [← dist_eq_norm]; exact le_max_right _ _
  have hD0 : 0 ≤ D := (norm_nonneg _).trans h1
  refine max_le (by rw [dist_eq_norm]; nlinarith) ?_
  rw [dist_eq_norm]
  calc ‖odeA c t * x.1 + odeB t * x.2 - (odeA c t * y.1 + odeB t * y.2)‖
      = ‖odeA c t * (x.1 - y.1) + odeB t * (x.2 - y.2)‖ := by congr 1; ring
    _ ≤ ‖odeA c t‖ * ‖x.1 - y.1‖ + ‖odeB t‖ * ‖x.2 - y.2‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ M * D + M * D := by
        gcongr
    _ ≤ _ := by nlinarith

/-- A solution of the Whittaker ODE (scaled by `k`) gives a solution of the first-order system. -/
theorem hasDerivAt_system {c : ℂ} {a : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hao : ∀ v, 0 < v → whOp c a v = 0) (k : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => (k * a t, k * deriv a t)) (odeField c t (k * a t, k * deriv a t)) t := by
  obtain ⟨h1, h2⟩ := contDiffOn_two_aux ha ht
  refine HasDerivAt.congr_deriv ((h1.const_mul k).prodMk (h2.const_mul k)) ?_
  have := whOp_solved ht (hao t ht)
  simp only [odeField, odeA, odeB, Prod.mk.injEq, true_and]
  rw [this]
  ring

/-- **Uniqueness of the decaying solution.**  If `a` and `W` solve the Whittaker ODE `whOp c · = 0` on `(0,∞)`, `W`
does not vanish for large `v`, and the Wronskian `√v (a W' − a' W)` tends to `0` at `∞`, then `a = k W`. -/
theorem ode_unique {c : ℂ} {a W : ℝ → ℂ} (ha : ContDiffOn ℝ 2 a (Ioi 0))
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hao : ∀ v, 0 < v → whOp c a v = 0)
    (hWo : ∀ v, 0 < v → whOp c W v = 0) (hWne : ∃ V, ∀ v, V < v → W v ≠ 0)
    (hlim : Tendsto (fun v => ((Real.sqrt v : ℝ) : ℂ) * (a v * deriv W v - deriv a v * W v)
      ) atTop (𝓝 0)) : ∃ k : ℂ, ∀ v, 0 < v → a v = k * W v := by
  have hc := wronskian_const ha hW hao hWo
  set C := ((Real.sqrt 1 : ℝ) : ℂ) * (a 1 * deriv W 1 - deriv a 1 * W 1)
  have hC : C = 0 := by
    refine tendsto_nhds_unique (f := fun v => ((Real.sqrt v : ℝ) : ℂ) * (a v * deriv W v - deriv a v * W v))
      (l := atTop) ?_ hlim
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with v hv using (hc v hv).symm
  have hw : ∀ v, 0 < v → a v * deriv W v - deriv a v * W v = 0 := by
    intro v hv
    have := hc v hv
    rw [hC] at this
    have hsq : ((Real.sqrt v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv).ne'
    exact (mul_eq_zero.1 this).resolve_left hsq
  obtain ⟨V, hV⟩ := hWne
  set v1 : ℝ := max V 0 + 1 with hv1
  have hv1pos : 0 < v1 := by have := le_max_right V 0; linarith
  have hv1V : V < v1 := by have := le_max_left V 0; linarith
  refine ⟨a v1 / W v1, fun v0 hv0 => ?_⟩
  have hW1 : W v1 ≠ 0 := hV v1 hv1V
  set k := a v1 / W v1 with hk
  set δ : ℝ := min v0 v1 / 2 with hδ
  set b : ℝ := max v0 v1 + 1 with hb
  have hδpos : 0 < δ := by have := lt_min hv0 hv1pos; linarith
  have hδ1 : δ < v1 := by have := min_le_right v0 v1; linarith
  have hδ0 : δ < v0 := by have := min_le_left v0 v1; linarith
  have h1b : v1 < b := by have := le_max_right v0 v1; linarith
  have h0b : v0 < b := by have := le_max_left v0 v1; linarith
  have hsub : Icc δ b ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le hδpos ht.1
  -- bounds
  have hAc : ContinuousOn (odeA c) (Icc δ b) := by
    unfold odeA
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (hsub ht).ne'
    exact pow_ne_zero 2 this
  have hBc : ContinuousOn odeB (Icc δ b) := by
    unfold odeB
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (hsub ht).ne'
    simpa using this
  obtain ⟨MA, hMA⟩ := isCompact_Icc.exists_bound_of_continuousOn hAc
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBc
  have hlip : ∀ t ∈ Ioo δ b, LipschitzOnWith (1 + 2 * max MA MB).toNNReal (odeField c t) Set.univ :=
    fun t ht => (odeField_lipschitz c ((hMA t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
      ((hMB t (Ioo_subset_Icc_self ht)).trans (le_max_right _ _))).lipschitzOnWith
  have hfd : ∀ t ∈ Ioo δ b, HasDerivAt (fun t => (1 * a t, 1 * deriv a t))
      (odeField c t (1 * a t, 1 * deriv a t)) t :=
    fun t ht => hasDerivAt_system ha hao 1 (hδpos.trans ht.1)
  have hgd : ∀ t ∈ Ioo δ b, HasDerivAt (fun t => (k * W t, k * deriv W t))
      (odeField c t (k * W t, k * deriv W t)) t :=
    fun t ht => hasDerivAt_system hW hWo k (hδpos.trans ht.1)
  have hfc : ContinuousOn (fun t => (1 * a t, 1 * deriv a t)) (Icc δ b) := fun t ht =>
    (hasDerivAt_system ha hao 1 (hsub ht)).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (fun t => (k * W t, k * deriv W t)) (Icc δ b) := fun t ht =>
    (hasDerivAt_system hW hWo k (hsub ht)).continuousAt.continuousWithinAt
  have hinit : (1 * a v1, 1 * deriv a v1) = (k * W v1, k * deriv W v1) := by
    have h0 := hw v1 hv1pos
    ext
    · simp only [hk]; field_simp
    · simp only [hk]; field_simp; linear_combination (-1) * h0
  have := ODE_solution_unique_of_mem_Icc (s := fun _ => Set.univ) hlip ⟨hδ1, h1b⟩ hfc hfd
    (fun _ _ => Set.mem_univ _) hgc hgd (fun _ _ => Set.mem_univ _) hinit
  have h := congrArg Prod.fst (this ⟨hδ0.le, h0b.le⟩)
  simpa using h

/-- The Wronskian of a polynomially bounded and an exponentially decaying function tends to `0`. -/
theorem tendsto_wronskian_zero {a W : ℝ → ℂ} {C₁ C₂ : ℝ} {M : ℕ}
    (ha : ∀ v : ℝ, 1 ≤ v → ‖a v‖ ≤ C₁ * v ^ M ∧ ‖deriv a v‖ ≤ C₁ * v ^ M)
    (hW : ∀ v : ℝ, 1 ≤ v → ‖W v‖ ≤ C₂ * Real.exp (-Real.pi * v) ∧
      ‖deriv W v‖ ≤ C₂ * Real.exp (-Real.pi * v)) :
    Tendsto (fun v => ((Real.sqrt v : ℝ) : ℂ) * (a v * deriv W v - deriv a v * W v)) atTop (𝓝 0) := by
  have hC₁ : 0 ≤ C₁ := by simpa using (norm_nonneg _).trans (ha 1 le_rfl).1
  have hC₂ : 0 ≤ C₂ := by
    have := (norm_nonneg _).trans (hW 1 le_rfl).1
    have h2 : 0 < Real.exp (-Real.pi * 1) := Real.exp_pos _
    by_contra h
    push_neg at h
    nlinarith
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((M : ℝ) + 1 / 2) Real.pi Real.pi_pos
  have hlim' := hlim.const_mul (2 * C₁ * C₂)
  rw [mul_zero] at hlim'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim'
  filter_upwards [eventually_ge_atTop 1] with v hv
  have hv0 : 0 ≤ v := by linarith
  obtain ⟨ha1, ha2⟩ := ha v hv
  obtain ⟨hW1, hW2⟩ := hW v hv
  have hsq : ‖((Real.sqrt v : ℝ) : ℂ)‖ = Real.sqrt v := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg v)]
  have hpow : Real.sqrt v * v ^ M = v ^ ((M : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_add' hv0 (by positivity), Real.rpow_natCast, mul_comm]
  rw [norm_mul, hsq]
  have hin : ‖a v * deriv W v - deriv a v * W v‖ ≤
      2 * (C₁ * v ^ M) * (C₂ * Real.exp (-Real.pi * v)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul ha1 hW2 (norm_nonneg _) (by positivity)
    have := mul_le_mul ha2 hW1 (norm_nonneg _) (by positivity)
    linarith
  calc Real.sqrt v * ‖a v * deriv W v - deriv a v * W v‖
      ≤ Real.sqrt v * (2 * (C₁ * v ^ M) * (C₂ * Real.exp (-Real.pi * v))) :=
        mul_le_mul_of_nonneg_left hin (Real.sqrt_nonneg v)
    _ = 2 * C₁ * C₂ * (v ^ ((M : ℝ) + 1 / 2) * Real.exp (-Real.pi * v)) := by
        rw [← hpow]; ring

end Uniqueness

end DirichletWeylBound.POS.Unit.Xi
