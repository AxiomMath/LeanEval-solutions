module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Period.RayODE
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompactQuotientGreen
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaRamifiedSplitPeriod
public import LeanEval.DirichletWeyl.WeylBoundDraft.AngularGaussianWeights
public import LeanEval.DirichletWeyl.WeylBoundDraft.MobiusLaplacian
public import LeanEval.DirichletWeyl.WeylBoundDraft.LegendreODEProfileSymmetry
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# POS shim period, R3: from a Laplace eigenfunction on `ℍ` to the angular PDE

Chain-rule bookkeeping for `Φ(s,t) = Ψ(e^t s, e^t)` where `Ψ(x,y) = G(x+iy)`.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Period

open MeasureTheory Filter Set Function CompactPoincareSeries CompactEuclideanGreen
open scoped ContDiff Topology

/-- The open set `{y > 0}` of `ℝ²`. -/
def UU : Set (ℝ × ℝ) := {p | 0 < p.2}

lemma isOpen_UU : IsOpen UU := isOpen_lt continuous_const continuous_snd

/-- Smoothness on the open set `y > 0`. -/
def SmoothU (K : ℝ → ℝ → ℂ) : Prop := ContDiffOn ℝ ∞ (uncurry K) UU

lemma SmoothU.contDiffAt {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    ContDiffAt ℝ ∞ (uncurry K) (x, y) := ContDiffOn.contDiffAt hK (isOpen_UU.mem_nhds hy)

lemma SmoothU.differentiableAt {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (uncurry K) (x, y) := (hK.contDiffAt hy).differentiableAt (by simp)

lemma SmoothU.pS_eq {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    pS K x y = fderiv ℝ (uncurry K) (x, y) ((1 : ℝ), (0 : ℝ)) := by
  have h1 : HasDerivAt (fun s' : ℝ => (s', y)) ((1 : ℝ), (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact (((hK.differentiableAt hy).hasFDerivAt).comp_hasDerivAt x h1).deriv

lemma SmoothU.pT_eq {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    pT K x y = fderiv ℝ (uncurry K) (x, y) ((0 : ℝ), (1 : ℝ)) := by
  have h1 : HasDerivAt (fun t' : ℝ => (x, t')) ((0 : ℝ), (1 : ℝ)) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact (((hK.differentiableAt hy).hasFDerivAt).comp_hasDerivAt y h1).deriv

lemma SmoothU.partS {K : ℝ → ℝ → ℂ} (hK : SmoothU K) : SmoothU (pS K) := by
  have h : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (uncurry K) p ((1 : ℝ), (0 : ℝ))) UU :=
    (ContDiffOn.fderiv_of_isOpen hK isOpen_UU (by simp)).clm_apply contDiffOn_const
  refine h.congr fun p hp => ?_
  exact hK.pS_eq hp

lemma SmoothU.partT {K : ℝ → ℝ → ℂ} (hK : SmoothU K) : SmoothU (pT K) := by
  have h : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (uncurry K) p ((0 : ℝ), (1 : ℝ))) UU :=
    (ContDiffOn.fderiv_of_isOpen hK isOpen_UU (by simp)).clm_apply contDiffOn_const
  refine h.congr fun p hp => ?_
  exact hK.pT_eq hp

/-- Chain rule for `r ↦ K (a r) (b r)`. -/
lemma SmoothU.hasDerivAt_comp {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {a b : ℝ → ℝ} {a' b' r : ℝ}
    (hb : 0 < b r) (ha : HasDerivAt a a' r) (hb' : HasDerivAt b b' r) :
    HasDerivAt (fun r => K (a r) (b r)) ((a' : ℂ) * pS K (a r) (b r) + (b' : ℂ) * pT K (a r) (b r)) r := by
  have hd := ((hK.differentiableAt hb).hasFDerivAt).comp_hasDerivAt r (ha.prodMk hb')
  have e : (a', b') = a' • ((1 : ℝ), (0 : ℝ)) + b' • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [e, map_add, map_smul, map_smul, ← hK.pS_eq hb, ← hK.pT_eq hb] at hd
  simpa [Complex.real_smul, Function.comp_def] using hd

/-- Pull-back to slope/arclength coordinates. -/
def PP (K : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ := fun s t => K (Real.exp t * s) (Real.exp t)

lemma contDiff_PP {K : ℝ → ℝ → ℂ} (hK : SmoothU K) : ContDiff ℝ ∞ (uncurry (PP K)) := by
  have hf : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (Real.exp p.2 * p.1, Real.exp p.2)) := by fun_prop
  exact ContDiffOn.comp_contDiff hK hf (fun p => Real.exp_pos p.2)

lemma pS_PP {K : ℝ → ℝ → ℂ} (hK : SmoothU K) (s t : ℝ) :
    pS (PP K) s t = Real.exp t * pS K (Real.exp t * s) (Real.exp t) := by
  have h := hK.hasDerivAt_comp (a := fun s => Real.exp t * s) (b := fun _ => Real.exp t)
    (a' := Real.exp t) (b' := 0) (r := s) (Real.exp_pos t) ((hasDerivAt_id s).const_mul _ |>.congr_deriv (by simp))
    (hasDerivAt_const s _)
  simpa [pS, PP] using h.deriv

lemma pT_PP {K : ℝ → ℝ → ℂ} (hK : SmoothU K) (s t : ℝ) :
    pT (PP K) s t = (Real.exp t * s) * pS K (Real.exp t * s) (Real.exp t) +
      Real.exp t * pT K (Real.exp t * s) (Real.exp t) := by
  have h := hK.hasDerivAt_comp (a := fun t => Real.exp t * s) (b := Real.exp)
    (a' := Real.exp t * s) (b' := Real.exp t) (r := t) (Real.exp_pos t)
    ((Real.hasDerivAt_exp t).mul_const s) (Real.hasDerivAt_exp t)
  simpa [pT, PP] using h.deriv

lemma SmoothU.dl {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (fun x' => K x' y) x :=
  by
  have h := DifferentiableAt.comp (g := uncurry K) (f := fun x' : ℝ => (x', y)) x
    (hK.differentiableAt hy) (differentiableAt_id.prodMk (differentiableAt_const y))
  exact h

lemma SmoothU.dr {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    DifferentiableAt ℝ (fun y' => K x y') y :=
  by
  have h := DifferentiableAt.comp (g := uncurry K) (f := fun y' : ℝ => (x, y')) y
    (hK.differentiableAt hy) ((differentiableAt_const x).prodMk differentiableAt_id)
  exact h

/-- Symmetry of mixed partial derivatives. -/
lemma SmoothU.mixed {K : ℝ → ℝ → ℂ} (hK : SmoothU K) {x y : ℝ} (hy : 0 < y) :
    pS (pT K) x y = pT (pS K) x y := by
  have hc := hK.contDiffAt (x := x) hy
  have hsym := ContDiffAt.isSymmSndFDerivAt (n := ∞) hc (by simp [minSmoothness_of_isRCLikeNormedField])
  have h1 : pS (pT K) x y = fderiv ℝ (uncurry (pT K)) (x, y) ((1 : ℝ), (0 : ℝ)) := hK.partT.pS_eq hy
  have h2 : pT (pS K) x y = fderiv ℝ (uncurry (pS K)) (x, y) ((0 : ℝ), (1 : ℝ)) := hK.partS.pT_eq hy
  have e1 : uncurry (pT K) =ᶠ[𝓝 (x, y)] fun p => fderiv ℝ (uncurry K) p ((0 : ℝ), (1 : ℝ)) := by
    filter_upwards [isOpen_UU.mem_nhds hy] with p hp using hK.pT_eq hp
  have e2 : uncurry (pS K) =ᶠ[𝓝 (x, y)] fun p => fderiv ℝ (uncurry K) p ((1 : ℝ), (0 : ℝ)) := by
    filter_upwards [isOpen_UU.mem_nhds hy] with p hp using hK.pS_eq hp
  have hdf : DifferentiableAt ℝ (fderiv ℝ (uncurry K)) (x, y) :=
    (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [h1, h2, e1.fderiv_eq, e2.fderiv_eq, fderiv_clm_apply hdf (differentiableAt_const _),
    fderiv_clm_apply hdf (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply]
  exact hsym ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))

/-- The `t`-total-derivative part of the angular operator, as a function of `(x,y)`. -/
def KH (Ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => -((x : ℂ) * pS Ψ x y) + (y : ℂ) * pT Ψ x y - Ψ x y

lemma SmoothU.KH {Ψ : ℝ → ℝ → ℂ} (hΨ : SmoothU Ψ) : SmoothU (KH Ψ) := by
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.1 : ℂ)) UU :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) UU :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).contDiffOn
  exact ((hx.mul hΨ.partS).neg.add (hy.mul hΨ.partT)).sub hΨ

lemma pS_KH {Ψ : ℝ → ℝ → ℂ} (hΨ : SmoothU Ψ) {x y : ℝ} (hy : 0 < y) :
    pS (KH Ψ) x y = -(pS Ψ x y + x * pS (pS Ψ) x y) + y * pS (pT Ψ) x y - pS Ψ x y := by
  have a1 : HasDerivAt (fun x' : ℝ => (x' : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  have a2 : HasDerivAt (fun x' => pS Ψ x' y) (pS (pS Ψ) x y) x := (hΨ.partS.dl hy).hasDerivAt
  have a3 : HasDerivAt (fun x' => pT Ψ x' y) (pS (pT Ψ) x y) x := (hΨ.partT.dl hy).hasDerivAt
  have a4 : HasDerivAt (fun x' => Ψ x' y) (pS Ψ x y) x := (hΨ.dl hy).hasDerivAt
  have h := ((a1.mul a2).neg.add ((hasDerivAt_const x (y : ℂ)).mul a3)).sub a4
  have h' : HasDerivAt (fun x' => KH Ψ x' y)
      (-(pS Ψ x y + x * pS (pS Ψ) x y) + y * pS (pT Ψ) x y - pS Ψ x y) x :=
    HasDerivAt.congr_deriv h (by ring)
  exact h'.deriv

lemma pT_KH {Ψ : ℝ → ℝ → ℂ} (hΨ : SmoothU Ψ) {x y : ℝ} (hy : 0 < y) :
    pT (KH Ψ) x y = -(x * pT (pS Ψ) x y) + (pT Ψ x y + y * pT (pT Ψ) x y) - pT Ψ x y := by
  have a1 : HasDerivAt (fun y' : ℝ => (y' : ℂ)) 1 y := (hasDerivAt_id y).ofReal_comp
  have a2 : HasDerivAt (fun y' => pS Ψ x y') (pT (pS Ψ) x y) y := (hΨ.partS.dr hy).hasDerivAt
  have a3 : HasDerivAt (fun y' => pT Ψ x y') (pT (pT Ψ) x y) y := (hΨ.partT.dr hy).hasDerivAt
  have a4 : HasDerivAt (fun y' => Ψ x y') (pT Ψ x y) y := (hΨ.dr hy).hasDerivAt
  have h := (((hasDerivAt_const y (x : ℂ)).mul a2).neg.add (a1.mul a3)).sub a4
  have h' : HasDerivAt (fun y' => KH Ψ x y')
      (-(x * pT (pS Ψ) x y) + (pT Ψ x y + y * pT (pT Ψ) x y) - pT Ψ x y) y :=
    HasDerivAt.congr_deriv h (by ring)
  exact h'.deriv

/-- The angular PDE for the pull-back `Φ = PP Ψ` of an eigenfunction. -/
theorem pde_PP {Ψ : ℝ → ℝ → ℂ} (hΨ : SmoothU Ψ) (lam : ℝ)
    (hpde : ∀ x y : ℝ, 0 < y → (y : ℂ) ^ 2 * (pS (pS Ψ) x y + pT (pT Ψ) x y) = -(lam : ℂ) * Ψ x y)
    (s t : ℝ) :
    ((1 + s ^ 2 : ℝ) : ℂ) * pS (pS (PP Ψ)) s t + (2 * s : ℂ) * pS (PP Ψ) s t +
      pT (fun s t => pT (PP Ψ) s t - PP Ψ s t - 2 * s * pS (PP Ψ) s t) s t = -(lam : ℂ) * PP Ψ s t := by
  have hH : (fun s t => pT (PP Ψ) s t - PP Ψ s t - 2 * s * pS (PP Ψ) s t) = PP (KH Ψ) := by
    funext s t
    rw [pT_PP hΨ, pS_PP hΨ]
    simp only [PP, KH]
    push_cast
    ring
  have hS : pS (PP Ψ) = fun s t => (Real.exp t : ℂ) * PP (pS Ψ) s t := by
    funext s t; rw [pS_PP hΨ]; rfl
  have hSS : pS (pS (PP Ψ)) s t = Real.exp t * (Real.exp t * pS (pS Ψ) (Real.exp t * s) (Real.exp t)) := by
    rw [hS]
    change deriv (fun s' => (Real.exp t : ℂ) * PP (pS Ψ) s' t) s = _
    rw [deriv_const_mul_field]
    exact congrArg _ (pS_PP hΨ.partS s t)
  rw [hH, pT_PP hΨ.KH, hSS, hS, pS_KH hΨ (Real.exp_pos t), pT_KH hΨ (Real.exp_pos t),
    hΨ.mixed (Real.exp_pos t)]
  have hp := hpde (Real.exp t * s) (Real.exp t) (Real.exp_pos t)
  simp only [PP]
  push_cast at hp ⊢
  linear_combination hp

/-! ### The bridge from `Delta` -/

/-- Coordinates `(x,y) ↦ F (x + i y)` of a function on `ℂ`. -/
def PsiOf (f : ℂ → ℂ) : ℝ → ℝ → ℂ := fun x y => f ⟨x, y⟩

lemma hasDerivAt_dirx {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g upper) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun x' : ℝ => g ⟨x', y⟩) (D g 1 ⟨x, y⟩) x := by
  have hz : (⟨x, y⟩ : ℂ) ∈ upper := hy
  have hd : DifferentiableAt ℝ g ⟨x, y⟩ :=
    (ContDiffOn.contDiffAt hg (upper_open.mem_nhds hz)).differentiableAt (by simp)
  have hp : HasDerivAt (fun x' : ℝ => (⟨x', y⟩ : ℂ)) 1 x := by
    have := ((hasDerivAt_id x).ofReal_comp).add_const ((y : ℂ) * Complex.I)
    have e : (fun x' : ℝ => (⟨x', y⟩ : ℂ)) = fun x' : ℝ => ((id x' : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      funext x'; apply Complex.ext <;> simp
    rw [e]; exact this
  exact hd.hasFDerivAt.comp_hasDerivAt x hp

lemma hasDerivAt_diry {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g upper) {x y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y' : ℝ => g ⟨x, y'⟩) (D g Complex.I ⟨x, y⟩) y := by
  have hz : (⟨x, y⟩ : ℂ) ∈ upper := hy
  have hd : DifferentiableAt ℝ g ⟨x, y⟩ :=
    (ContDiffOn.contDiffAt hg (upper_open.mem_nhds hz)).differentiableAt (by simp)
  have hp : HasDerivAt (fun y' : ℝ => (⟨x, y'⟩ : ℂ)) Complex.I y := by
    have := (((hasDerivAt_id y).ofReal_comp).mul_const Complex.I).const_add (x : ℂ)
    have e : (fun y' : ℝ => (⟨x, y'⟩ : ℂ)) = fun y' : ℝ => (x : ℂ) + ((id y' : ℝ) : ℂ) * Complex.I := by
      funext y'; apply Complex.ext <;> simp
    rw [e]; exact this.congr_deriv (by simp)
  exact hd.hasFDerivAt.comp_hasDerivAt y hp

lemma SmoothU.psiOf {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f upper) : SmoothU (PsiOf f) := by
  have hι : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff
  exact ContDiffOn.comp hf hι.contDiffOn (fun p hp => hp)

/-- **Bridge.** An eigenfunction `Delta G = lam G` gives the planar PDE for `Ψ(x,y) = G(x+iy)`. -/
theorem pde_PsiOf {G : UpperHalfPlane → ℂ} (hG : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord G) upper) (lam : ℝ)
    (hΔ : ∀ z, CompactQuotientGreen.Delta G z = (lam : ℂ) * G z) (x y : ℝ) (hy : 0 < y) :
    (y : ℂ) ^ 2 * (pS (pS (PsiOf (CompactQuotientGreen.coord G))) x y +
      pT (pT (PsiOf (CompactQuotientGreen.coord G))) x y) =
      -(lam : ℂ) * PsiOf (CompactQuotientGreen.coord G) x y := by
  set f := CompactQuotientGreen.coord G with hf
  have h1 : ∀ x' y', 0 < y' → pS (PsiOf f) x' y' = D f 1 ⟨x', y'⟩ := fun x' y' hy' =>
    (hasDerivAt_dirx hG hy').deriv
  have h2 : ∀ x' y', 0 < y' → pT (PsiOf f) x' y' = D f Complex.I ⟨x', y'⟩ := fun x' y' hy' =>
    (hasDerivAt_diry hG hy').deriv
  have hSS : pS (pS (PsiOf f)) x y = D (D f 1) 1 ⟨x, y⟩ := by
    have : (fun x' => pS (PsiOf f) x' y) = fun x' => D f 1 ⟨x', y⟩ := funext fun x' => h1 x' y hy
    change deriv (fun x' => pS (PsiOf f) x' y) x = _
    rw [this]
    exact (hasDerivAt_dirx (smoothOn_D hG 1) hy).deriv
  have hTT : pT (pT (PsiOf f)) x y = D (D f Complex.I) Complex.I ⟨x, y⟩ := by
    have : (fun y' => pT (PsiOf f) x y') =ᶠ[𝓝 y] fun y' => D f Complex.I ⟨x, y'⟩ := by
      filter_upwards [Ioi_mem_nhds hy] with y' hy' using h2 x y' hy'
    change deriv (fun y' => pT (PsiOf f) x y') y = _
    rw [this.deriv_eq]
    exact (hasDerivAt_diry (smoothOn_D hG Complex.I) hy).deriv
  have hz : (⟨x, y⟩ : ℂ) ∈ upper := hy
  have hD := hΔ ⟨⟨x, y⟩, hy⟩
  simp only [CompactQuotientGreen.Delta, hypLap, lap, CompactQuotientGreen.coord_coe] at hD
  rw [hSS, hTT]
  simp only [PsiOf]
  have : f ⟨x, y⟩ = G ⟨⟨x, y⟩, hy⟩ := by
    simpa using CompactQuotientGreen.coord_coe G ⟨⟨x, y⟩, hy⟩
  rw [this]
  linear_combination -hD

/-! ### Ray periods -/

/-- The pull-back `Φ(s,t) = G (e^t (s + i))` to slope / hyperbolic-arclength coordinates. -/
def rayFn (G : UpperHalfPlane → ℂ) : ℝ → ℝ → ℂ := PP (PsiOf (CompactQuotientGreen.coord G))

lemma rayFn_eq (G : UpperHalfPlane → ℂ) (s t : ℝ) :
    rayFn G s t = G (OriginalSplitCoordinates.ray s (Real.exp t)) := by
  simp only [rayFn, PP, PsiOf, CompactQuotientGreen.coord, OriginalSplitCoordinates.ray]
  rw [mul_comm]

/-- The ray period is the integral over hyperbolic arclength `t` of the pull-back. -/
lemma rayPeriod_eq_integral (G : UpperHalfPlane → ℂ) (s : ℝ) :
    TernaryThetaRamifiedSplitPeriod.rayPeriod G s = ∫ t : ℝ, rayFn G s t := by
  unfold TernaryThetaRamifiedSplitPeriod.rayPeriod
  have := integral_comp_exp (E := ℂ) (fun y : ℝ => (y : ℂ)⁻¹ * G (OriginalSplitCoordinates.ray s y))
  rw [← this]
  congr 1
  funext t
  rw [rayFn_eq, Complex.real_smul]
  have : (Real.exp t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  field_simp

/-- **Angular ODE for the ray period of a Laplace eigenfunction** (`Delta G = lam G`), given locally
uniform integrable domination of the `s`-derivatives of the pull-back and decay of
`Φ_t - Φ - 2 s Φ_s` at both ends of every ray. -/
theorem rayPeriod_ode_of_eigen {G : UpperHalfPlane → ℂ}
    (hG : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord G) upper) (lam : ℝ)
    (hΔ : ∀ z, CompactQuotientGreen.Delta G z = (lam : ℂ) * G z)
    (hdom : ∀ k : ℕ, Dominated (fun s t => iteratedDeriv k (fun s' => rayFn G s' t) s))
    (hlim : ∀ s, Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atTop (𝓝 0) ∧
      Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atBot (𝓝 0)) :
    ContDiff ℝ ∞ (TernaryThetaRamifiedSplitPeriod.rayPeriod G) ∧
      LegendreODEInitialUniqueness.Equation lam (TernaryThetaRamifiedSplitPeriod.rayPeriod G) := by
  have hΨ : SmoothU (PsiOf (CompactQuotientGreen.coord G)) := SmoothU.psiOf hG
  have e : TernaryThetaRamifiedSplitPeriod.rayPeriod G = fun s => ∫ t : ℝ, rayFn G s t :=
    funext (rayPeriod_eq_integral G)
  rw [e]
  exact rayPeriod_ode_abstract (rayFn G) lam (contDiff_PP hΨ) hdom
    (pde_PP hΨ lam (pde_PsiOf hG lam hΔ)) hlim

/-! ### Even and odd profiles; geodesic period -/

/-- **Geodesic period** of `F` along the geodesic `g • (0,∞)`: the hyperbolic-arclength integral
`∫ F (g • (i e^t)) dt = ∫₀^∞ F (g • (i y)) dy / y`. -/
def geodesicPeriod (F : UpperHalfPlane → ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  TernaryThetaRamifiedSplitPeriod.rayPeriod (fun z => F (g • z)) 0

/-- **Geodesic slope** (odd case): the transversal derivative at `s = 0` of the ray period of `F ∘ g`. -/
def geodesicSlope (F : UpperHalfPlane → ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : ℂ :=
  deriv (TernaryThetaRamifiedSplitPeriod.rayPeriod (fun z => F (g • z))) 0

lemma deriv_zero_of_even' (f : ℝ → ℂ) (he : ∀ s, f (-s) = f s) : deriv f 0 = 0 := by
  have H := congrArg (fun f : ℝ → ℂ => deriv f 0) (funext he)
  rw [deriv_comp_neg, neg_zero] at H
  linear_combination -H / 2

lemma eq_U_of_even {A : ℝ → ℂ} {lam : ℝ} (hA : ContDiff ℝ ∞ A)
    (hode : LegendreODEInitialUniqueness.Equation lam A) (hev : ∀ s, A (-s) = A s) (s : ℝ) :
    A s = A 0 * LegendreODEProfiles.U lam s := by
  open LegendreODEProfiles LegendreODEInitialUniqueness in
  have H := eq_of_initial hA (contDiff_const.mul (U_smooth lam)) hode
    (scale (U_smooth lam) (U_ode lam) (A 0))
    (by simpa only [(U_initial lam).1, mul_one] using rfl)
    (by simpa only [deriv_scale (U_smooth lam), (U_initial lam).2, mul_zero] using
      deriv_zero_of_even' A hev)
  exact congrFun H s

lemma eq_V_of_odd {A : ℝ → ℂ} {lam : ℝ} (hA : ContDiff ℝ ∞ A)
    (hode : LegendreODEInitialUniqueness.Equation lam A) (hod : ∀ s, A (-s) = -A s) (s : ℝ) :
    A s = deriv A 0 * LegendreODEProfiles.V lam s := by
  open LegendreODEProfiles LegendreODEInitialUniqueness in
  have h0 : A 0 = 0 := by have := hod 0; simp at this; linear_combination this / 2
  have H := eq_of_initial hA (contDiff_const.mul (V_smooth lam)) hode
    (scale (V_smooth lam) (V_ode lam) (deriv A 0))
    (by simpa only [(V_initial lam).1, mul_zero] using h0)
    (by simpa only [deriv_scale (V_smooth lam), (V_initial lam).2, mul_one] using rfl)
  exact congrFun H s

lemma rayPeriod_neg_of_reflect (G : UpperHalfPlane → ℂ) (ε : ℂ)
    (hR : ∀ s y : ℝ, 0 < y → G (OriginalSplitCoordinates.ray (-s) y) = ε * G (OriginalSplitCoordinates.ray s y))
    (s : ℝ) :
    TernaryThetaRamifiedSplitPeriod.rayPeriod G (-s) = ε * TernaryThetaRamifiedSplitPeriod.rayPeriod G s := by
  unfold TernaryThetaRamifiedSplitPeriod.rayPeriod
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  have := hR s y hy
  simp only
  rw [this]; ring

open AngularGaussianWeights LegendreODEProfileSymmetry in
lemma integral_weight_star_even {A : ℝ → ℂ} {lam : ℝ} (h : ∀ s, A s = A 0 * LegendreODEProfiles.U lam s)
    (v : ℝ) :
    ∫ s : ℝ, (gaussian v s : ℂ) * star (A s) = star (A 0) * (evenWeight lam v : ℂ) := by
  rw [evenWeight_coe, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [h s, star_mul, U_star]
  ring

open AngularGaussianWeights LegendreODEProfileSymmetry in
lemma integral_weight_star_odd {A : ℝ → ℂ} {lam : ℝ} (c : ℂ) (h : ∀ s, A s = c * LegendreODEProfiles.V lam s)
    (v : ℝ) :
    ∫ s : ℝ, ((2 * s * gaussian v s : ℝ) : ℂ) * star (A s) = star c * (oddWeight lam v : ℂ) := by
  rw [oddWeight_coe, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [h s, star_mul, V_star]
  ring

/-- **R3-U2 (even).**  Let `G` be a Laplace eigenfunction (`Delta G = lam G`) on `ℍ` with the
domination/decay hypotheses of `rayPeriod_ode_of_eigen`, invariant under the reflection through the
imaginary axis.  Then the Gaussian-weighted orbit integral of its ray periods is the conjugate of the
geodesic period times the universal even angular factor `evenWeight lam v`.  (Apply to `G = F ∘ (g • ·)`
to get `h(lam, v) * conj (geodesicPeriod F g)`.) -/
theorem integral_gaussian_rayPeriod_even {G : UpperHalfPlane → ℂ}
    (hG : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord G) upper) (lam : ℝ)
    (hΔ : ∀ z, CompactQuotientGreen.Delta G z = (lam : ℂ) * G z)
    (hdom : ∀ k : ℕ, Dominated (fun s t => iteratedDeriv k (fun s' => rayFn G s' t) s))
    (hlim : ∀ s, Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atTop (𝓝 0) ∧
      Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atBot (𝓝 0))
    (hR : ∀ s y : ℝ, 0 < y →
      G (OriginalSplitCoordinates.ray (-s) y) = G (OriginalSplitCoordinates.ray s y)) (v : ℝ) :
    ∫ s : ℝ, (AngularGaussianWeights.gaussian v s : ℂ) * star (TernaryThetaRamifiedSplitPeriod.rayPeriod G s) =
      star (TernaryThetaRamifiedSplitPeriod.rayPeriod G 0) * (AngularGaussianWeights.evenWeight lam v : ℂ) := by
  obtain ⟨hs, ho⟩ := rayPeriod_ode_of_eigen hG lam hΔ hdom hlim
  refine integral_weight_star_even (fun s => eq_U_of_even hs ho ?_ s) v
  intro s
  simpa using rayPeriod_neg_of_reflect G 1 (by simpa using hR) s

/-- **R3-U2 (odd).**  Odd analogue: `G` anti-invariant under the reflection. -/
theorem integral_gaussian_rayPeriod_odd {G : UpperHalfPlane → ℂ}
    (hG : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord G) upper) (lam : ℝ)
    (hΔ : ∀ z, CompactQuotientGreen.Delta G z = (lam : ℂ) * G z)
    (hdom : ∀ k : ℕ, Dominated (fun s t => iteratedDeriv k (fun s' => rayFn G s' t) s))
    (hlim : ∀ s, Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atTop (𝓝 0) ∧
      Tendsto (fun t => pT (rayFn G) s t - rayFn G s t - 2 * s * pS (rayFn G) s t) atBot (𝓝 0))
    (hR : ∀ s y : ℝ, 0 < y →
      G (OriginalSplitCoordinates.ray (-s) y) = -G (OriginalSplitCoordinates.ray s y)) (v : ℝ) :
    ∫ s : ℝ, ((2 * s * AngularGaussianWeights.gaussian v s : ℝ) : ℂ) *
        star (TernaryThetaRamifiedSplitPeriod.rayPeriod G s) =
      star (deriv (TernaryThetaRamifiedSplitPeriod.rayPeriod G) 0) *
        (AngularGaussianWeights.oddWeight lam v : ℂ) := by
  obtain ⟨hs, ho⟩ := rayPeriod_ode_of_eigen hG lam hΔ hdom hlim
  refine integral_weight_star_odd _ (fun s => eq_V_of_odd hs ho ?_ s) v
  intro s
  simpa using rayPeriod_neg_of_reflect G (-1) (by simpa using hR) s

/-! ### Translation by `SL(2,ℤ)` -/

open HyperbolicQuotient in
lemma coord_comp_smul_eventuallyEq (g : SL2) (F : UpperHalfPlane → ℂ) {z : ℂ} (hz : z ∈ upper) :
    CompactQuotientGreen.coord (fun w => F (g • w)) =ᶠ[𝓝 z]
      CompactQuotientGreen.coord F ∘ PoincareSeries.mobius g := by
  filter_upwards [upper_open.mem_nhds hz] with w hw
  change F (g • UpperHalfPlane.ofComplex w) = F (UpperHalfPlane.ofComplex (PoincareSeries.mobius g w))
  congr 1
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hw]
  exact PoincareSeries.coe_smul_eq_mobius g ⟨w, hw⟩

open HyperbolicQuotient in
/-- `Delta` commutes with `SL(2,ℤ)`-translation. -/
theorem Delta_comp_smul (g : SL2) {F : UpperHalfPlane → ℂ}
    (hF : ContDiffOn ℝ 2 (CompactQuotientGreen.coord F) upper) (z : UpperHalfPlane) :
    CompactQuotientGreen.Delta (fun w => F (g • w)) z = CompactQuotientGreen.Delta F (g • z) := by
  have hp : PoincareSeries.mobius g z ∈ upper := by
    rw [MobiusLaplacian.coe_mobius]; exact (g • z).im_pos
  have hl := MobiusLaplacian.hypLap_mobius g z.im_pos
    (hF.contDiffAt (upper_open.mem_nhds hp))
  rw [MobiusLaplacian.coe_mobius] at hl
  exact (MobiusLaplacian.hypLap_congr (coord_comp_smul_eventuallyEq g F z.im_pos)).trans hl

open HyperbolicQuotient in
lemma contDiffOn_coord_comp_smul (g : SL2) {F : UpperHalfPlane → ℂ}
    (hF : ContDiffOn ℝ ∞ (CompactQuotientGreen.coord F) upper) :
    ContDiffOn ℝ ∞ (CompactQuotientGreen.coord (fun w => F (g • w))) upper := by
  intro z hz
  have hp : PoincareSeries.mobius g z ∈ upper := by
    have : (z : ℂ) = ((⟨z, hz⟩ : UpperHalfPlane) : ℂ) := rfl
    rw [this, MobiusLaplacian.coe_mobius]; exact (g • (⟨z, hz⟩ : UpperHalfPlane)).im_pos
  have h1 : ContDiffAt ℝ ∞ (CompactQuotientGreen.coord F ∘ PoincareSeries.mobius g) z :=
    ContDiffAt.comp z (hF.contDiffAt (upper_open.mem_nhds hp))
      (ContDiffWithinAt.restrict_scalars ℝ (MobiusLaplacian.smooth_mobius g hz (k := ∞)))
  exact ((h1.congr_of_eventuallyEq (coord_comp_smul_eventuallyEq g F hz))).contDiffWithinAt

open HyperbolicQuotient in
lemma map_smul_eq (g : SL2) (z : UpperHalfPlane) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

end DirichletWeylBound.POS.Period
