module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.XiOdeSpec
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.WhittakerOdd
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.PolyBound
public import Mathlib.Analysis.Calculus.Deriv.Prod

set_option maxSynthPendingDepth 3

/-!
# `xi_ode_odd` and `xi_polyBound_odd`

The weight `-1/2` analogue of `XiOde`/`XiOdeSpec`/`PolyBound`: the `μ`-th `u`-Fourier coefficient of a weight `-1/2`
Laplacian eigenfunction solves `−v²a'' + (4π²μ²v² + πμ v) a + (v/2) a' = c a`, and the odd lift components
have planar jets.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open MeasureTheory Set Filter Topology UpperHalfPlane
open TernaryThetaCosetTranslation (e)

lemma weightLap_eq_odd {Ψ : ℝ × ℝ → ℂ} (h : ContDiffOn ℝ 2 Ψ Sup) {u v : ℝ} (hv : 0 < v) :
    TernaryThetaSummandDifferential.weightLap (-1 / 2) (fun u v => Ψ (u, v)) u v =
      -(v : ℂ) ^ 2 * (Dd (1, 0) (Dd (1, 0) Ψ) (u, v) + Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
        Complex.I * (-1 / 2 : ℂ) * v * Dd (1, 0) Ψ (u, v) - (-1 / 2 : ℂ) * v * Dd (0, 1) Ψ (u, v) := by
  have h1 : ContDiffOn ℝ 1 Ψ Sup := h.of_le (by norm_num)
  have hΨ1 : ∀ d, ContDiffOn ℝ 1 (Dd d Ψ) Sup := fun d => contDiffOn_Dd h (m := 1) (by norm_num) d
  have d1 : ∀ t, deriv (fun s => Ψ (s, v)) t = Dd (1, 0) Ψ (t, v) := fun t => (hasDerivAt_fst h1 hv).deriv
  have e1 : deriv (fun s => Ψ (s, v)) = fun t => Dd (1, 0) Ψ (t, v) := funext d1
  have e2 : deriv (fun t => Ψ (u, t)) =ᶠ[𝓝 v] fun t => Dd (0, 1) Ψ (u, t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with t ht using (hasDerivAt_snd h1 ht).deriv
  unfold TernaryThetaSummandDifferential.weightLap
  rw [e1, e2.deriv_eq, (hasDerivAt_fst (hΨ1 _) hv).deriv, (hasDerivAt_snd (hΨ1 _) hv).deriv,
    (hasDerivAt_snd h1 hv).deriv]
  push_cast
  ring

/-- **The `μ`-th `u`-Fourier coefficient of a weight-`1/2` Laplacian eigenfunction solves the Whittaker ODE.** -/
theorem fourier_coeff_ode_odd {Ψ : ℝ × ℝ → ℂ} {μ : ℝ} {c : ℂ} (h : ContDiffOn ℝ 2 Ψ Sup)
    (hper : ∀ u v : ℝ, 0 < v → Ψ (u + 1, v) = e μ * Ψ (u, v))
    (heig : ∀ u v : ℝ, 0 < v →
      TernaryThetaSummandDifferential.weightLap (-1 / 2) (fun u v => Ψ (u, v)) u v = c * Ψ (u, v)) :
    ContDiffOn ℝ 2 (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        -(v : ℂ) ^ 2 * deriv (deriv (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v))) v +
          (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 + Real.pi * μ * v) *
            (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) +
          (v : ℂ) / 2 * deriv (fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) v -
          c * (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v)) = 0 := by
  have h1 : ContDiffOn ℝ 1 Ψ Sup := h.of_le (by norm_num)
  have hΨ1 : ∀ d, ContDiffOn ℝ 1 (Dd d Ψ) Sup := fun d => contDiffOn_Dd h (m := 1) (by norm_num) d
  have hΨ0 : ∀ d, ContinuousOn (Dd d (Dd (0, 1) Ψ)) Sup := fun d =>
    (contDiffOn_Dd (hΨ1 (0, 1)) (m := 0) (by norm_num) d).continuousOn
  set A : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v) with hA
  set A1 : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) Ψ (u, v) with hA1
  set A2 : ℝ → ℂ := fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v) with hA2
  have hd1 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A (A1 v) v := fun v hv => hasDerivAt_param h1 μ hv
  have hd2 : ∀ v ∈ Ioi (0 : ℝ), HasDerivAt A1 (A2 v) v := fun v hv => hasDerivAt_param (hΨ1 (0, 1)) μ hv
  have hc2 : ContinuousOn A2 (Ioi 0) := fun v hv =>
    (continuousAt_param (hΨ0 (0, 1)) μ hv).continuousWithinAt
  obtain ⟨hC2, hdA, hdA1⟩ := contDiffOn_two_of hd1 hd2 hc2
  refine ⟨hC2, fun v hv => ?_⟩
  have hv' : (v : ℝ) ∈ Ioi (0 : ℝ) := hv
  rw [hdA1 v hv', hdA v hv']
  -- the `u`-derivatives
  have hper' : ∀ u, Dd (1, 0) Ψ (u + 1, v) = e μ * Dd (1, 0) Ψ (u, v) := by
    intro u
    have h3 : HasDerivAt (fun x => Ψ (x + 1, v)) (Dd (1, 0) Ψ (u + 1, v)) u :=
      (hasDerivAt_fst h1 hv).comp_add_const u 1
    have h4 : HasDerivAt (fun x => Ψ (x + 1, v)) (e μ * Dd (1, 0) Ψ (u, v)) u := by
      have : (fun x => Ψ (x + 1, v)) = fun x => e μ * Ψ (x, v) := funext fun x => hper x v hv
      rw [this]
      exact (hasDerivAt_fst h1 hv).const_mul _
    exact h3.unique h4
  have hcu : Continuous fun u : ℝ => Dd (1, 0) Ψ (u, v) :=
    (hΨ1 (1, 0)).continuousOn.comp_continuous (by fun_prop) (fun u => mem_Sup.2 hv)
  have hcuu : Continuous fun u : ℝ => Dd (1, 0) (Dd (1, 0) Ψ) (u, v) :=
    (contDiffOn_Dd (hΨ1 (1, 0)) (m := 0) (by norm_num) (1, 0)).continuousOn.comp_continuous
      (by fun_prop) (fun u => mem_Sup.2 hv)
  have hB1 : ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) Ψ (u, v) =
      (2 * Real.pi * Complex.I * μ) * A v :=
    integral_by_parts_per μ (fun u => hasDerivAt_fst h1 hv) hcu (by simpa using hper 0 v hv)
  have hB2 : ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v) =
      (2 * Real.pi * Complex.I * μ) * ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (1, 0) Ψ (u, v) :=
    integral_by_parts_per μ (fun u => hasDerivAt_fst (hΨ1 (1, 0)) hv) hcuu (by simpa using hper' 0)
  -- integrate the eigenvalue equation
  have hcont : ∀ d, ContinuousOn (Dd d Ψ) Sup := fun d => (hΨ1 d).continuousOn
  have hi0 := integrable_param (f := Ψ) h1.continuousOn (μ := μ) hv
  have hi1 := integrable_param (f := Dd (1, 0) Ψ) (hcont _) (μ := μ) hv
  have hi2 := integrable_param (f := Dd (0, 1) Ψ) (hcont _) (μ := μ) hv
  have hi3 := integrable_param (f := Dd (1, 0) (Dd (1, 0) Ψ)) (contDiffOn_Dd (hΨ1 (1, 0)) (m := 0) (by norm_num) _).continuousOn (μ := μ) hv
  have hi4 := integrable_param (f := Dd (0, 1) (Dd (0, 1) Ψ)) (hΨ0 _) (μ := μ) hv
  have key : (fun u => e (-μ * u) * (c * Ψ (u, v))) = fun u =>
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
        (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
        (Complex.I * (-1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)) -
        ((-1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (0, 1) Ψ (u, v)) := by
    funext u
    rw [← heig u v hv, weightLap_eq_odd h hv]
    ring
  have hint := congrArg (fun f => ∫ u in Ioc (0 : ℝ) 1, f u) key
  simp only at hint
  have j1 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi3.const_mul _
  have j2 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi4.const_mul _
  have j3 : Integrable (fun u => (Complex.I * (-1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi1.const_mul _
  have j4 : Integrable (fun u => ((-1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (0, 1) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := hi2.const_mul _
  have j12 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := j1.add j2
  have j123 : Integrable (fun u => (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (1, 0) (Dd (1, 0) Ψ) (u, v)) +
      (-(v : ℂ) ^ 2) * (e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v)) +
      (Complex.I * (-1 / 2 : ℂ) * v) * (e (-μ * u) * Dd (1, 0) Ψ (u, v)))
      (volume.restrict (Ioc (0 : ℝ) 1)) := j12.add j3
  rw [integral_sub j123 j4, integral_add j12 j3, integral_add j1 j2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hB2, hB1] at hint
  have hL : (∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * (c * Ψ (u, v))) = c * A v := by
    rw [← integral_const_mul]; congr 1; funext u; ring
  rw [hL] at hint
  have hA' : A v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Ψ (u, v) := rfl
  have hA1' : A1 v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) Ψ (u, v) := rfl
  have hA2' : A2 v = ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * Dd (0, 1) (Dd (0, 1) Ψ) (u, v) := rfl
  have hI := Complex.I_sq
  linear_combination (-1 : ℂ) * hint + (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 + Real.pi * μ * v) * A v * hI

/-- The components of the odd projected lift are weight-`-1/2` Laplacian eigenfunctions, eigenvalue `λ/4 + 1/2`. -/
theorem shintaniVecU_eigen_odd {q : ℕ} [NeZero q] (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) (r : VecIndex q) (τ : ℍ) :
    TernaryThetaKernelDifferential.weightedDelta (-1 / 2) (shintaniVecU (q := q) true F r) τ =
      ((lam : ℂ) / 4 + 1 / 2) * shintaniVecU (q := q) true F r τ := by
  have h := shintaniVecU_Delta (q := q) true hF r τ
  have hs : (CompactQuotientGreen.Delta F) = (lam : ℂ) • F := by rw [hΔ]; rfl
  rw [hs, shintaniVecU_smul] at h
  have hw : TernaryThetaHalfSummandDifferential.weight true = -1 / 2 := by
    simp [TernaryThetaHalfSummandDifferential.weight]
  rw [hw] at h
  simp only [TernaryThetaHalfSummandDifferential.shift, if_true, Complex.conj_ofReal] at h
  linear_combination (-1 / 4 : ℂ) * h

/-- Step 1 of `xi_ode_odd`: odd analogue of `uCoeff_ode`. -/
theorem uCoeff_ode_odd {q : ℕ} [NeZero q] (lam : ℝ) {F : ℍ → ℂ} (hF : POS.IsRegTest q F)
    (hΔ : CompactQuotientGreen.Delta F = (fun z => (lam : ℂ) * F z)) (r : VecIndex q) (μ : ℝ)
    (hμ : ∀ U : VecIndex q → ℂ, TernaryThetaAffineSourceSpace.T (q * q) U r = e μ * U r) :
    ContDiffOn ℝ 2 (uCoeff μ (shintaniVecU (q := q) true F r)) (Ioi 0) ∧
      ∀ v : ℝ, 0 < v →
        -(v : ℂ) ^ 2 * deriv (deriv (uCoeff μ (shintaniVecU (q := q) true F r))) v +
          (4 * Real.pi ^ 2 * μ ^ 2 * (v : ℂ) ^ 2 + Real.pi * μ * v) *
            uCoeff μ (shintaniVecU (q := q) true F r) v +
          (v : ℂ) / 2 * deriv (uCoeff μ (shintaniVecU (q := q) true F r)) v -
          ((lam : ℂ) / 4 + 1 / 2) * uCoeff μ (shintaniVecU (q := q) true F r) v = 0 := by
  set G := shintaniVecU (q := q) true F r with hG
  have hmain := fourier_coeff_ode_odd (Ψ := coord G) (μ := μ) (c := (lam : ℂ) / 4 + 1 / 2)
    (contDiffOn_coord true hF r) ?_ ?_
  · have hu : uCoeff μ G = fun v => ∫ u in Ioc (0 : ℝ) 1, e (-μ * u) * coord G (u, v) := by
      funext v
      unfold uCoeff coord
      rfl
    rw [hu]
    exact hmain
  · intro u v hv
    rw [coord_mk G (u := u + 1) hv, coord_mk G (u := u) hv]
    have h1 := shintaniVecU_T (q := q) true F r ⟨⟨u, v⟩, hv⟩
    have e1 : (⟨⟨u + 1, v⟩, hv⟩ : ℍ) = TernaryThetaCosetTranslation.translate ⟨⟨u, v⟩, hv⟩ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [TernaryThetaCosetTranslation.translate]
    rw [e1, hG, h1, hμ]
  · intro u v hv
    rw [coord_mk G hv]
    have := shintaniVecU_eigen_odd lam hF hΔ r ⟨⟨u, v⟩, hv⟩
    exact this

/-- `f` is a `C²` solution on `(0,∞)` of `whOpO c f = 0`. -/
def WhSolO (c : ℂ) (f : ℝ → ℂ) : Prop :=
  ContDiffOn ℝ 2 f (Ioi 0) ∧ ∀ v : ℝ, 0 < v → whOpO c f v = 0

lemma WhSolO.add {c : ℂ} {f g : ℝ → ℂ} (hf : WhSolO c f) (hg : WhSolO c g) :
    WhSolO c (fun v => f v + g v) := by
  refine ⟨hf.1.add hg.1, fun v hv => ?_⟩
  obtain ⟨f1, f2⟩ := diffAt_deriv_Ioi hf.1 hv
  obtain ⟨g1, g2⟩ := diffAt_deriv_Ioi hg.1 hv
  have hev : deriv (fun v => f v + g v) =ᶠ[𝓝 v] fun x => deriv f x + deriv g x := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    obtain ⟨f1, -⟩ := diffAt_deriv_Ioi hf.1 hx
    obtain ⟨g1, -⟩ := diffAt_deriv_Ioi hg.1 hx
    exact deriv_add f1 g1
  have h1 := hf.2 v hv
  have h2 := hg.2 v hv
  unfold whOpO at h1 h2 ⊢
  have d1 : deriv (fun x => deriv f x + deriv g x) v = deriv (deriv f) v + deriv (deriv g) v :=
    (f2.hasDerivAt.add g2.hasDerivAt).deriv
  have d2 : deriv (fun v => f v + g v) v = deriv f v + deriv g v := (f1.hasDerivAt.add g1.hasDerivAt).deriv
  rw [hev.deriv_eq, d1, d2]
  linear_combination h1 + h2

lemma WhSolO.const_mul {c : ℂ} {f : ℝ → ℂ} (a : ℂ) (hf : WhSolO c f) : WhSolO c (fun v => a * f v) := by
  refine ⟨contDiffOn_const.mul hf.1, fun v hv => ?_⟩
  obtain ⟨f1, f2⟩ := diffAt_deriv_Ioi hf.1 hv
  have hev : deriv (fun v => a * f v) =ᶠ[𝓝 v] fun x => a * deriv f x := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx
    obtain ⟨f1, -⟩ := diffAt_deriv_Ioi hf.1 hx
    exact deriv_const_mul a f1
  have h1 := hf.2 v hv
  unfold whOpO at h1 ⊢
  rw [hev.deriv_eq, deriv_const_mul a f2, deriv_const_mul a f1]
  linear_combination a * h1

lemma WhSolO.zero (c : ℂ) : WhSolO c (fun _ => 0) := by
  refine ⟨contDiffOn_const, fun v hv => ?_⟩
  simp [whOpO]

lemma WhSolO.sum {ι : Type*} (s : Finset ι) {c : ℂ} {f : ι → ℝ → ℂ} (h : ∀ i ∈ s, WhSolO c (f i)) :
    WhSolO c (fun v => ∑ i ∈ s, f i v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WhSolO.zero c
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Rescaling `v ↦ k v` turns the frequency-`1/k` equation into the frequency-`1` equation. -/
lemma WhSolO.scale {c : ℂ} {A : ℝ → ℂ} {k μ : ℝ} (hk : 0 < k) (hμ : μ = 1 / k)
    (hA : ContDiffOn ℝ 2 A (Ioi 0))
    (hode : ∀ w : ℝ, 0 < w →
      -(w : ℂ) ^ 2 * deriv (deriv A) w +
        (4 * Real.pi ^ 2 * (μ : ℂ) ^ 2 * (w : ℂ) ^ 2 + Real.pi * μ * w) * A w +
        (w : ℂ) / 2 * deriv A w - c * A w = 0) :
    WhSolO c (fun v => A (k * v)) := by
  have hmaps : ∀ v : ℝ, 0 < v → 0 < k * v := fun v hv => mul_pos hk hv
  have hlin : ContDiff ℝ 2 (fun v : ℝ => k * v) := contDiff_const.mul contDiff_id
  refine ⟨hA.comp hlin.contDiffOn (fun v hv => hmaps v hv), fun v hv => ?_⟩
  have hd : ∀ x : ℝ, 0 < x → deriv (fun v => A (k * v)) x = k * deriv A (k * x) := by
    intro x hx
    obtain ⟨a1, -⟩ := diffAt_deriv_Ioi hA (hmaps x hx)
    have hl : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
    have h0 := HasDerivAt.scomp (h := fun x : ℝ => k * x) x a1.hasDerivAt hl
    have h' : HasDerivAt (fun v => A (k * v)) ((k : ℂ) * deriv A (k * x)) x := by
      simpa [Function.comp_def, Complex.real_smul] using h0
    exact h'.deriv
  have hev : deriv (fun v => A (k * v)) =ᶠ[𝓝 v] fun x => k * deriv A (k * x) := by
    filter_upwards [isOpen_Ioi.mem_nhds hv] with x hx using hd x hx
  obtain ⟨-, a2⟩ := diffAt_deriv_Ioi hA (hmaps v hv)
  have hdd : deriv (fun x => k * deriv A (k * x)) v = k * (k * deriv (deriv A) (k * v)) := by
    have hl : HasDerivAt (fun x : ℝ => k * x) k v := by simpa using (hasDerivAt_id v).const_mul k
    have h0 := HasDerivAt.scomp (h := fun x : ℝ => k * x) v a2.hasDerivAt hl
    have h2 : HasDerivAt (fun x => deriv A (k * x)) ((k : ℂ) * deriv (deriv A) (k * v)) v := by
      simpa [Function.comp_def, Complex.real_smul] using h0
    exact (h2.const_mul (k : ℂ)).deriv
  have h := hode (k * v) (hmaps v hv)
  unfold whOpO
  rw [hev.deriv_eq, hdd, hd v hv]
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  subst hμ
  push_cast at h ⊢
  have e1 : (1 / (k : ℂ)) ^ 2 * ((k : ℂ) * v) ^ 2 = (v : ℂ) ^ 2 := by field_simp
  have e2 : (1 / (k : ℂ)) * ((k : ℂ) * v) = (v : ℂ) := by field_simp
  linear_combination h - 4 * (Real.pi : ℂ) ^ 2 * A (k * v) * e1 - (Real.pi : ℂ) * A (k * v) * e2

section OddJet

open TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates TernaryThetaAffineProjectedRegularity
  TernaryThetaDomainPairing

variable {q : ℕ} [NeZero q]

/-- The odd Shintani lift components have a planar jet. -/
theorem planarJet_shintaniVec_odd {F : ℍ → ℂ} (hF : POS.RegularRep q F) (s : VecIndex q) :
    PlanarJet (shintaniVec (q := q) true F s) := by
  have hJ := liftJet_derivatives true (q * q) F hF.continuous hF.decay s
  have hB := fun j k n => TernaryThetaAffineProjectedJetDecay.bound true (q * q) F hF.continuous hF.decay
    hF.integrable hF.mean s (δ := 1 / 2) (by norm_num) j k n
  obtain ⟨C0, hC0, b00⟩ := hB 0 0 2
  obtain ⟨C1, hC1, b01⟩ := hB 0 1 2
  obtain ⟨C2, hC2, b00'⟩ := hB 0 0 1
  have hcont : ∀ j k y, 0 < y → Continuous fun x : ℝ => liftJet true (q * q) F s j k (x, y) :=
    fun j k y hy => continuous_iff_continuousAt.2 fun x =>
      ((hJ j k (x, y) hy).continuousAt).comp (f := fun x : ℝ => (x, y))
        (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨fun x y => OddSqrtProductDifferential.value y * liftJet true (q * q) F s 0 0 (x, y),
    fun x y => OddSqrtProductDifferential.first y * liftJet true (q * q) F s 0 0 (x, y) +
      OddSqrtProductDifferential.value y * liftJet true (q * q) F s 0 1 (x, y),
    2 * C0 + 3 * C2 + 2 * C1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos h]
    exact odd_lift_eq (q * q) F hF.continuous hF.decay s ⟨(⟨x, y⟩ : ℂ), h⟩
  · intro x y hy
    exact OddSqrtProductDifferential.derivative_product hy
      (TernaryThetaCosetTauDifferential.has_y (liftJet true (q * q) F s) hJ 0 0 x y hy)
  · intro y hy
    exact continuous_const.mul (hcont 0 0 y hy)
  · intro y hy
    exact (continuous_const.mul (hcont 0 0 y hy)).add (continuous_const.mul (hcont 0 1 y hy))
  · intro x y hy
    have hy0 : 0 < y := by linarith
    have h00 := b00 (x, y) hy
    have h01 := b01 (x, y) hy
    have h00' := b00' (x, y) hy
    simp only [pow_one] at h00 h01 h00'
    have hs := sqrt_le_two_mul hy
    have hsn : ‖(Real.sqrt y : ℂ)‖ = Real.sqrt y := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hvn : ‖OddSqrtProductDifferential.value y‖ ≤ 2 * y ^ 2 := by
      unfold OddSqrtProductDifferential.value
      rw [norm_mul, hsn, Complex.norm_real, Real.norm_of_nonneg hy0.le]
      nlinarith
    have hfn : ‖OddSqrtProductDifferential.first y‖ ≤ 3 * y := by
      unfold OddSqrtProductDifferential.first
      rw [norm_div, norm_mul, hsn, Complex.norm_ofNat, Complex.norm_ofNat]
      linarith
    have e1 : ‖OddSqrtProductDifferential.value y‖ * ‖liftJet true (q * q) F s 0 0 (x, y)‖ ≤ 2 * C0 := by
      calc _ ≤ (2 * y ^ 2) * ‖liftJet true (q * q) F s 0 0 (x, y)‖ := by gcongr
        _ ≤ 2 * C0 := by nlinarith
    have e2 : ‖OddSqrtProductDifferential.value y‖ * ‖liftJet true (q * q) F s 0 1 (x, y)‖ ≤ 2 * C1 := by
      calc _ ≤ (2 * y ^ 2) * ‖liftJet true (q * q) F s 0 1 (x, y)‖ := by gcongr
        _ ≤ 2 * C1 := by nlinarith
    have e3 : ‖OddSqrtProductDifferential.first y‖ * ‖liftJet true (q * q) F s 0 0 (x, y)‖ ≤ 3 * C2 := by
      calc _ ≤ (3 * y) * ‖liftJet true (q * q) F s 0 0 (x, y)‖ := by gcongr
        _ ≤ 3 * C2 := by nlinarith
    constructor
    · rw [norm_mul]; linarith
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      linarith

/-- The odd projected lift components have planar jets. -/
theorem planarJet_shintaniVecU_odd {F : ℍ → ℂ} (hF : POS.RegularRep q F) (r : VecIndex q) :
    PlanarJet (shintaniVecU (q := q) true F r) := by
  have : shintaniVecU (q := q) true F r = fun τ =>
      ∑ s, projectU (q * q) (Pi.single s 1) r * shintaniVec (q := q) true F s τ :=
    funext (shintaniVecU_eq_sum true F r)
  rw [this]
  exact PlanarJet.sum _ _ fun s _ => (planarJet_shintaniVec_odd hF s).const_mul _

/-- **`Ξ_odd` and its `v`-derivative are bounded on `[1, ∞)`** (for the even parity). -/
theorem xi_bounded_odd {F : ℍ → ℂ} (hF : POS.IsRegTest q F) :
    ∃ C : ℝ, ∀ v : ℝ, 1 ≤ v →
      ‖Xi (q * q) true (shintaniVecU true F) v‖ ≤ C ∧
      ‖deriv (fun v => Xi (q * q) true (shintaniVecU true F) v) v‖ ≤ C := by
  classical
  have key : ∀ n ∈ (4 * (q * q)).divisors, ∀ j : ZMod (period (q * q)), ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ, 1 ≤ v →
      DifferentiableAt ℝ (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j))
        ((n : ℝ) ^ 2 * v)) v ∧
      ‖uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j)) ((n : ℝ) ^ 2 * v)‖ ≤ B ∧
      ‖deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j))
        ((n : ℝ) ^ 2 * v)) v‖ ≤ (n : ℝ) ^ 2 * B := by
    intro n hn j
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_mem_divisors hn
    exact planarJet_uCoeff (planarJet_shintaniVecU_odd hF.2 _) _ _ (by nlinarith)
  choose! B hB0 hB using key
  refine ⟨∑ n ∈ (4 * (q * q)).divisors, ∑ j : ZMod (period (q * q)),
    |(n : ℝ) ^ (xiExp true)| * (1 + (n : ℝ) ^ 2) * B n j, fun v hv => ?_⟩
  have hn1 : ∀ n ∈ (4 * (q * q)).divisors, (1 : ℝ) ≤ n := fun n hn => by
    exact_mod_cast Nat.pos_of_mem_divisors hn
  constructor
  · unfold Xi
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hin : ‖∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j)) ((n : ℝ) ^ 2 * v)‖ ≤
        ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_e, one_mul]
        have := (hB n hn j v hv).2.1
        nlinarith [hB0 n hn j, sq_nonneg (n : ℝ)])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |(n : ℝ) ^ (xiExp true)| * ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg _)
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  · have hd : HasDerivAt (fun v => Xi (q * q) true (shintaniVecU true F) v)
        (∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp true) : ℝ) : ℂ) *
          ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
            deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j))
              ((n : ℝ) ^ 2 * v)) v) v := by
      unfold Xi
      refine HasDerivAt.fun_sum fun n hn => (HasDerivAt.fun_sum fun j _ => ?_).const_mul _
      exact ((hB n hn j v hv).1.hasDerivAt).const_mul _
    rw [hd.deriv]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hin : ‖∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        deriv (fun v => uCoeff (1 / (n : ℝ) ^ 2) (shintaniVecU true F (firstFamily (q * q) n j))
          ((n : ℝ) ^ 2 * v)) v‖ ≤
        ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul, norm_e, one_mul]
        have := (hB n hn j v hv).2.2
        nlinarith [hB0 n hn j, sq_nonneg (n : ℝ)])
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |(n : ℝ) ^ (xiExp true)| * ∑ j : ZMod (period (q * q)), (1 + (n : ℝ) ^ 2) * B n j :=
          mul_le_mul_of_nonneg_left hin (abs_nonneg _)
      _ = _ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

end OddJet

end DirichletWeylBound.POS.Unit.Xi
