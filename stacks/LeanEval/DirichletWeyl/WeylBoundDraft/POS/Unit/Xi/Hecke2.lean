module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.JInt
public import LeanEval.DirichletWeyl.WeylBoundDraft.OriginalClassicalGaussTwist
public import LeanEval.DirichletWeyl.WeylBoundDraft.ActualClassicalThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.BesselKLargeAsymptoticBounds
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckePointwise

set_option maxSynthPendingDepth 3


/-!
# POS-Ξ X8–X10: the 2-adic Hecke trick, the trivial Hecke bound, `A_o > A_e` (BLUEPRINT-POS-R7.md §3.5–§3.7, §3.4)
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

open DirichletWeylBound.PrimeHeckeAction PrimeHeckeRepresentatives OnePoint

theorem zmod2_sum {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) : ∑ b, f b = f 0 + f 1 := by
  have hU : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [hU, Finset.sum_pair (by decide)]

/-- Pointwise `T₂`-eigen-equation of the Gauss twist (`POS.twistL2_hecke` at `p = 2`, upgraded from a.e. to everywhere
by continuity): `F(z/2) + F((z+1)/2) + F(2z) = √2 λ₂ F(z)`, written with the Hecke matrices `real 2 i`. -/
theorem twistFun_hecke_two (hχ : χ.IsPrimitive) (hq : Odd q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (z : ℍ) :
    twistFun B k (real 2 ((0 : ZMod 2) : Index 2) • z) + twistFun B k (real 2 ((1 : ZMod 2) : Index 2) • z) +
      twistFun B k (real 2 ∞ • z) = ((Real.sqrt 2 * B.μ 2 k : ℝ) : ℂ) * twistFun B k z := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpq : (2 : ℕ).Coprime q := (Nat.coprime_two_left).mpr hq
  have hpq2 : (2 : ℕ).Coprime (q * q) := (Nat.coprime_two_left).mpr (hq.mul hq)
  have hc : (B.vector k).val ∈ CuspidalZeroModeClosed.closedSubmodule χ := (B.e k).property
  have hT := POS.twistL2_hecke χ hχ (B.vector k) (B.lam k) (B.he k) hc 2 Nat.prime_two hpq hpq2 (B.μ 2 k)
    (B.prime 2 Nat.prime_two hpq k)
  have hrep := POS.twistL2_represents_volume χ (B.vector k) (B.lam k) (B.he k) hc
  have hL := OriginalPrimeHecke.representative_operator 2 hpq2 (1 : DirichletCharacter ℂ (q*q))
    (POS.twistL2 χ (B.vector k) (B.lam k) (B.he k))
  rw [hT] at hL
  have hA := (PrimeHeckeSection.apply_ae_congr 2 (1 : DirichletCharacter ℂ (q*q)) hrep)
  have hS := CuspidalZeroMode.representative_smul (1 : DirichletCharacter ℂ (q*q)) (B.μ 2 k : ℂ)
    (POS.twistL2 χ (B.vector k) (B.lam k) (B.he k))
  have hae : PrimeHeckeAction.apply 2 (1 : DirichletCharacter ℂ (q*q)) (twistFun B k) =ᵐ[volume]
      fun z => (B.μ 2 k : ℂ) * twistFun B k z := by
    filter_upwards [hL, hS, hA, hrep] with z h1 h2 h3 h4
    have e1 : PrimeHeckeAction.apply 2 (1 : DirichletCharacter ℂ (q*q))
        (CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
          (POS.twistL2 χ (B.vector k) (B.lam k) (B.he k))) z =
        ((B.μ 2 k : ℂ) • CuspidalZeroMode.representative (1 : DirichletCharacter ℂ (q*q))
          (POS.twistL2 χ (B.vector k) (B.lam k) (B.he k))) z := h1.symm.trans h2
    show PrimeHeckeAction.apply 2 (1 : DirichletCharacter ℂ (q*q))
      (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k)) z = _
    rw [← h3, e1]
    simp only [Pi.smul_apply, smul_eq_mul, h4]
    rfl
  have hcont : Continuous (twistFun B k) := OriginalGaussTwist.continuous χ (B.vector k) (B.lam k) (B.he k)
  have hcA : Continuous (PrimeHeckeAction.apply 2 (1 : DirichletCharacter ℂ (q*q)) (twistFun B k)) := by
    unfold PrimeHeckeAction.apply PrimeHeckeAction.sum
    exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
      continuous_const.mul (hcont.comp (continuous_const_smul _)))
  have hpt : PrimeHeckeAction.apply 2 (1 : DirichletCharacter ℂ (q*q)) (twistFun B k) z =
      (B.μ 2 k : ℂ) * twistFun B k z :=
    congrFun (PlaneHyperbolicAE.eq_of_ae hae hcA (continuous_const.mul hcont)) z
  rw [PrimeHeckeAction.apply, PrimeHeckeAction.sum_formula] at hpt
  have hone : ((1 : DirichletCharacter ℂ (q*q))⁻¹ ((2 : ℕ) : ZMod (q*q))) ^ 2 = 1 := by
    rw [inv_one, MulChar.one_apply ((ZMod.isUnit_iff_coprime 2 (q*q)).mpr hpq2), one_pow]
  rw [hone, one_mul, zmod2_sum] at hpt
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
  push_cast at hpt ⊢
  have h3 := congrArg (fun w => ((Real.sqrt 2 : ℝ) : ℂ) * w) hpt
  simp only [mul_inv_cancel_left₀ hs2] at h3
  rw [h3]; ring

theorem J_eq_integral_Wt (b : Bool) (v : ℝ) (H : ℍ → ℂ) :
    J b v H = ∫ z : ℍ, star (H z) * Wt b v z := by
  simp only [J, Wt, mul_assoc]

/-- **Integrability of the geodesic integrand** (cusp decay at `0` and `∞`; the Gaussian `e^{−4πvx²/y²}` confines
to a cone around the imaginary axis). -/
theorem J_integrable {F : ℍ → ℂ} (hreg : POS.IsRegTest q F) (b : Bool) (v : ℝ) (hv : 0 < v) :
    Integrable (fun z : ℍ => star (F z) * Wt b v z) :=
  J_integrable_of_regTest hreg b v hv

/-- `Wt` is invariant under scaling `z ↦ c z`, `c > 0`. -/
theorem Wt_scale (b : Bool) (v : ℝ) {c : ℝ} (hc : 0 < c) (z w : ℍ) (h : (w : ℂ) = (c : ℂ) * z) :
    Wt b v w = Wt b v z := by
  have hre : w.re = c * z.re := by
    have := congrArg Complex.re h; simpa using this
  have him : w.im = c * z.im := by
    have := congrArg Complex.im h; simpa using this
  have hq : w.re / w.im = z.re / z.im := by
    rw [hre, him]; field_simp [hc.ne', z.im_pos.ne']
  unfold Wt jWeight
  rw [hq]
  cases b
  · rfl
  · simp only [hre, him]
    congr 2
    push_cast
    field_simp [hc.ne', z.im_pos.ne']

/-- Invariance of `J` under `H ↦ H ∘ (g •)` for `g ∈ GL₂(ℝ)` preserving the weight. -/
theorem J_comp_smul (b : Bool) (v : ℝ) (g : GL (Fin 2) ℝ) (hg : ∀ z, Wt b v (g • z) = Wt b v z) (H : ℍ → ℂ) :
    J b v (fun z => H (g • z)) = J b v H := by
  rw [J_eq_integral_Wt, J_eq_integral_Wt]
  have := (measurePreserving_smul g (volume : Measure ℍ)).integral_comp
    (measurableEmbedding_const_smul g) (fun w : ℍ => star (H w) * Wt b v w)
  simp only [hg] at this
  exact this

theorem integrable_comp_smul (b : Bool) (v : ℝ) (g : GL (Fin 2) ℝ) (hg : ∀ z, Wt b v (g • z) = Wt b v z) {H : ℍ → ℂ}
    (hH : Integrable (fun z : ℍ => star (H z) * Wt b v z)) :
    Integrable (fun z : ℍ => star (H (g • z)) * Wt b v z) := by
  have := (measurePreserving_smul g (volume : Measure ℍ)).integrable_comp_of_integrable hH
  have e : (fun z : ℍ => star (H z) * Wt b v z) ∘ (fun x : ℍ => g • x) =
      fun z : ℍ => star (H (g • z)) * Wt b v z := by
    funext z; simp [hg]
  rwa [e] at this

/-- **X8 (J_translate_half).**  `q` odd, `T₂ F = λ₂ F` with `λ₂ = B.μ 2 k` (`POS.twistL2_hecke` at `p = 2`, i.e.
`F((z+1)/2) + F(2z) + F(z/2) = √2 λ₂ F(z)`, as functions).  The weight `e^{−4πvx²/y²}`, `jWeight` and `dμ` are invariant under
`z ↦ cz` (`c > 0`), so `J(F(2·)) = J(F(·/2)) = J(F)`, and with `z = w/2`: `J(F(· + ½)) = J(F((·+1)/2)) = (√2 λ₂ − 2) J(F)`.
Each integral converges separately (cusps `0, ½, ∞`; `IsTestFun`).  R7 §3.6. -/
theorem J_translate_half (hχ : χ.IsPrimitive) (hq : Odd q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hreg : POS.IsRegTest q (twistFun B k)) (b : Bool) (v : ℝ) (hv : 0 < v) :
    J b v (transl (1 / 2) (twistFun B k)) = ((Real.sqrt 2 * B.μ 2 k - 2 : ℝ) : ℂ) * J b v (twistFun B k) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set F := twistFun B k with hF
  set g0 : GL (Fin 2) ℝ := real 2 ((0 : ZMod 2) : Index 2)
  set g1 : GL (Fin 2) ℝ := real 2 ((1 : ZMod 2) : Index 2)
  set gi : GL (Fin 2) ℝ := real 2 ∞
  set c : ℝ := Real.sqrt 2 * B.μ 2 k
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hWi : ∀ z, Wt b v (gi • z) = Wt b v z := fun z =>
    Wt_scale b v h2 z _ (by rw [infinite_point]; norm_num)
  have hW0 : ∀ z, Wt b v (g0 • z) = Wt b v z := fun z =>
    Wt_scale b v (c := 1 / 2) (by norm_num) z _ (by
      rw [finite_point]; simp; ring)
  have hI := J_integrable hreg b v hv
  have hIi := integrable_comp_smul b v gi hWi hI
  have hI0 := integrable_comp_smul b v g0 hW0 hI
  -- pointwise decomposition of the integrand of `F ∘ g1`
  have hpt : ∀ z : ℍ, star (F (g1 • z)) * Wt b v z =
      (c : ℂ) * (star (F z) * Wt b v z) - star (F (gi • z)) * Wt b v z - star (F (g0 • z)) * Wt b v z := by
    intro z
    have h := twistFun_hecke_two hχ hq B k z
    have e : F (g1 • z) = (c : ℂ) * F z - F (gi • z) - F (g0 • z) := by
      rw [← h]; ring
    rw [e]
    simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  have hJ1 : J b v (fun z => F (g1 • z)) = (c : ℂ) * J b v F - J b v F - J b v F := by
    rw [J_eq_integral_Wt, J_eq_integral_Wt]
    simp_rw [hpt]
    have h1 : Integrable (fun z : ℍ => (c : ℂ) * (star (F z) * Wt b v z) - star (F (gi • z)) * Wt b v z) :=
      (hI.const_mul _).sub hIi
    rw [integral_sub h1 hI0, integral_sub (hI.const_mul _) hIi, integral_const_mul]
    have a1 := J_comp_smul b v gi hWi F
    have a0 := J_comp_smul b v g0 hW0 F
    rw [J_eq_integral_Wt, J_eq_integral_Wt] at a1 a0
    rw [a1, a0]
  have hshift : J b v (transl (1 / 2) F) = J b v (fun z => F (g1 • z)) := by
    rw [← J_comp_smul b v gi hWi (fun z => F (g1 • z))]
    congr 1
    funext z
    simp only [transl]
    congr 1
    apply UpperHalfPlane.ext
    have hv1 : (((1 : ZMod 2).val : ℕ) : ℂ) = 1 := by
      have : (1 : ZMod 2).val = 1 := rfl
      rw [this]; simp
    rw [finite_point, infinite_point, UpperHalfPlane.ofComplex_apply_of_im_pos]
    · rw [hv1]; simp; ring
    · simpa using z.im_pos
  rw [hshift, hJ1]
  push_cast
  ring

/-- The Gauss twist of a basis vector is bounded on `ℍ` (continuity, `Γ₀(q²)`-invariance, cusp decay). -/
theorem twistFun_bounded (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖twistFun B k z‖ ≤ M :=
  POS.Equiv.HeckePointwise.bounded_of_decay (q * q) (OriginalGaussTwist.continuous χ _ _ _)
    (fun g hg z => ClassicalTwistCuspidal.level χ (B.vector k) (B.lam k) (B.he k) (B.e k).property ⟨g, hg⟩ z)
    (ActualClassicalThetaLift.all_cusp_decay χ (B.vector k) (B.lam k) (B.he k) (B.e k).property)

/-- **X9a (hecke_bound).**  Trivial Hecke bound `|ρ_u(n)| ≤ C √n` for the Fourier coefficients of a Maass cusp form,
for `n` prime to `q` (the only case used: `n = 2^j`, `q` odd).  The Gauss twist `F = u ⊗ χ` is bounded, its `n`-th
Fourier coefficient at height `y` is `χ(n) ρ(n) √y K_{ir}(2π n y)` (`OriginalClassicalGaussTwist.fourier`, `χ` primitive), and
`y = x₀/(2π n)` with `K_{ir}(x₀) ≠ 0` (`BesselKLargeAsymptotic.eventually_ne_zero`).  R7 §3.7.

NOTE: compared with the skeleton, the hypotheses `χ.IsPrimitive` and `n.Coprime q` were added: for `gcd(n,q) > 1`
the twist kills the coefficient, and the bound for those `n` would need boundedness of `u` at the non-singular cusps. -/
theorem hecke_bound (hχ : χ.IsPrimitive) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n → n.Coprime q →
      ‖OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) (n : ℤ)‖ ≤ C * Real.sqrt n := by
  obtain ⟨M, hM0, hM⟩ := twistFun_bounded B k
  set ν : ℂ := Complex.sqrt (1 / 4 - (B.lam k : ℂ)) with hν
  obtain ⟨x₀, hx₀, hx₀pos⟩ := ((BesselKLargeAsymptotic.eventually_ne_zero ν).and
    (Filter.eventually_gt_atTop (0 : ℝ))).exists
  have hKpos : 0 < ‖BesselK.K ν x₀‖ := norm_pos_iff.mpr hx₀
  refine ⟨M * Real.sqrt (2 * Real.pi) / (Real.sqrt x₀ * ‖BesselK.K ν x₀‖), fun n hn hnq => ?_⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := x₀ / (2 * Real.pi * n) with hy
  have hypos : 0 < y := by positivity
  have hfour := OriginalClassicalGaussTwist.fourier χ (B.vector k) (B.lam k) (B.he k) (B.e k).property hχ
    (n : ℤ) hypos
  -- coefficient bound
  have hcoef : ‖SmoothInfinityCoefficient.coefficient (OriginalGaussTwist.function χ (B.vector k) (B.lam k) (B.he k))
      (n : ℤ) y‖ ≤ M := by
    unfold SmoothInfinityCoefficient.coefficient UnitIntervalFourier.coeff
    have := MeasureTheory.norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume)
      (s := Set.Ico (0 : ℝ) 1) (C := M)
      (f := fun x => CuspFourierPhase.phase (-(n : ℤ)) x * OriginalGaussTwist.function χ (B.vector k) (B.lam k)
        (B.he k) (UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ)))
      (by simp) (fun x _ => by rw [norm_mul, CuspFourierPhase.norm_phase, one_mul]; exact hM _)
    simpa using this
  rw [hfour, norm_mul, norm_mul] at hcoef
  have hχn : ‖χ ((n : ℤ) : ZMod q)‖ = 1 := by
    have := χ.unit_norm_eq_one (ZMod.unitOfCoprime n hnq)
    simpa using this
  rw [hχn, one_mul] at hcoef
  have hprof : ‖OriginalPoincareBessel.profile ν (n : ℤ) y‖ = Real.sqrt y * ‖BesselK.K ν x₀‖ := by
    unfold OriginalPoincareBessel.profile
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    congr 3
    simp only [Int.cast_natCast, abs_of_pos hnR, hy]
    field_simp
  rw [hprof] at hcoef
  have hsy : Real.sqrt y = Real.sqrt x₀ / (Real.sqrt (2 * Real.pi) * Real.sqrt n) := by
    rw [hy, Real.sqrt_div hx₀pos.le, Real.sqrt_mul (by positivity)]
  rw [hsy] at hcoef
  have hs1 : 0 < Real.sqrt x₀ := Real.sqrt_pos.mpr hx₀pos
  have hs2 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs3 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  rw [div_mul_eq_mul_div, mul_div_assoc', div_le_iff₀ (by positivity)] at hcoef
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [hcoef]

/-- Growth of the Chebyshev-type recursion `e_{j+2} = μ e_{j+1} − e_j`, `e_1 = μ e_0`, `μ = α + α⁻¹`, `α > 0`:
`e_{j+1} = α e_j + α^{-(j+1)} e_0`. -/
lemma seq_step {α : ℝ} (hα : 0 < α) (e : ℕ → ℂ) (h1 : e 1 = ((α + α⁻¹ : ℝ) : ℂ) * e 0)
    (hrec : ∀ j, e (j + 2) = ((α + α⁻¹ : ℝ) : ℂ) * e (j + 1) - e j) :
    ∀ j, e (j + 1) = (α : ℂ) * e j + (((α ^ (j + 1))⁻¹ : ℝ) : ℂ) * e 0 := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  intro j
  induction j with
  | zero => rw [h1]; push_cast; ring
  | succ j ih =>
    rw [hrec j]
    push_cast at ih ⊢
    rw [ih]
    field_simp
    ring

/-- Consequence: `e_j = t_j e_0` with `t_j ≥ α^j`. -/
lemma seq_growth {α : ℝ} (hα : 0 < α) (e : ℕ → ℂ) (h1 : e 1 = ((α + α⁻¹ : ℝ) : ℂ) * e 0)
    (hrec : ∀ j, e (j + 2) = ((α + α⁻¹ : ℝ) : ℂ) * e (j + 1) - e j) :
    ∀ j, ∃ t : ℝ, α ^ j ≤ t ∧ e j = (t : ℂ) * e 0 := by
  intro j
  induction j with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht, hte⟩ := ih
    refine ⟨α * t + (α ^ (j + 1))⁻¹, ?_, ?_⟩
    · have h0 : 0 < (α ^ (j + 1))⁻¹ := by positivity
      have h3 : α ^ (j + 1) = α * α ^ j := pow_succ' α j
      have := mul_le_mul_of_nonneg_left ht hα.le
      linarith
    · rw [seq_step hα e h1 hrec j, hte]; push_cast; ring

/-- **X9b (lam2_le).**  For `q` odd and `ρ_u(1) ≠ 0`: `λ₂ = B.μ 2 k ≤ 3/√2`.  If not, let `α > √2` be the root of
`x² − λ₂x + 1`; the recursion `λ_{2^{j+1}} = λ₂ λ_{2^j} − λ_{2^{j−1}}` (`twist_recurrence`, `OriginalHeckeCoefficients.recurrence`)
gives `λ_{2^{j+1}} − αλ_{2^j} = α⁻¹(λ_{2^j} − αλ_{2^{j−1}}) > 0`, so `|ρ(2^j)| ≥ α^j |ρ(1)|`, contradicting X9a.  R7 §3.7. -/
theorem lam2_le (hχ : χ.IsPrimitive) (hq : Odd q) (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι)
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    B.μ 2 k ≤ 3 / Real.sqrt 2 := by
  by_contra hcon
  push Not at hcon
  set μ := B.μ 2 k with hμ
  have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hμ2 : μ * Real.sqrt 2 > 3 := by
    rw [gt_iff_lt, ← div_lt_iff₀ hs2]; exact hcon
  have hμ4 : 4 ≤ μ ^ 2 := by nlinarith
  set α : ℝ := (μ + Real.sqrt (μ ^ 2 - 4)) / 2 with hαdef
  have hsq : Real.sqrt (μ ^ 2 - 4) * Real.sqrt (μ ^ 2 - 4) = μ ^ 2 - 4 :=
    Real.mul_self_sqrt (by linarith)
  have hsq0 := Real.sqrt_nonneg (μ ^ 2 - 4)
  have hμpos : 0 < μ := by nlinarith
  have hαpos : 0 < α := by rw [hαdef]; positivity
  have hαeq : α ^ 2 - μ * α + 1 = 0 := by rw [hαdef]; nlinarith
  have hμα : μ = α + α⁻¹ := by
    field_simp; nlinarith
  have hαge : μ / 2 ≤ α := by rw [hαdef]; linarith
  have hαgt : Real.sqrt 2 < α := by
    by_contra hle
    push Not at hle
    nlinarith
  -- the sequence
  have hpq : (2 : ℕ).Coprime q := Nat.coprime_two_left.mpr hq
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set u := B.vector k
  set ω : ℂ := χ ((2 : ℕ) : ZMod q) with hω
  have hωunit : ‖ω‖ = 1 := by
    have := χ.unit_norm_eq_one (ZMod.unitOfCoprime 2 hpq)
    simpa [hω] using this
  have hω0 : ω ≠ 0 := by intro h; rw [h] at hωunit; simp at hωunit
  have hT : PrimeHeckeL2.operator 2 hpq χ u.val = ((μ : ℂ) * ω⁻¹) • u.val := by
    have h := B.prime 2 Nat.prime_two hpq k
    have h2 : ω • PrimeHeckeL2.operator 2 hpq χ u.val = (μ : ℂ) • u.val := h
    have h' : PrimeHeckeL2.operator 2 hpq χ u.val = ω⁻¹ • ((μ : ℂ) • u.val) := by
      rw [← h2, smul_smul, inv_mul_cancel₀ hω0, one_smul]
    rw [h', smul_smul, mul_comm]
  set c : ℕ → ℂ := fun j => OriginalHeckeCoefficients.coefficient χ u (B.lam k) (B.he k) ((2 ^ j : ℕ) : ℤ)
    with hc
  have hrecJ : ∀ j : ℕ, ((μ : ℂ) * ω⁻¹) * c j = c (j + 1) + (ω⁻¹) ^ 2 * (if j = 0 then 0 else c (j - 1)) := by
    intro j
    have hn : ((2 ^ j : ℕ) : ℤ) ≠ 0 := by positivity
    have h := OriginalHeckeCoefficients.recurrence χ u (B.lam k) (B.he k) 2 hpq _ hT _ hn
    have hinv : (χ⁻¹ ((2 : ℕ) : ZMod q)) = ω⁻¹ := by
      rw [MulChar.inv_apply_eq_inv']
    rw [hinv] at h
    rcases j with _ | j
    · have hnd : ¬ ((2 : ℕ) : ℤ) ∣ ((2 ^ 0 : ℕ) : ℤ) := by norm_num
      rw [if_neg hnd] at h
      simpa [hc] using h
    · have hd : ((2 : ℕ) : ℤ) ∣ ((2 ^ (j + 1) : ℕ) : ℤ) := ⟨((2 ^ j : ℕ) : ℤ), by push_cast; ring⟩
      rw [if_pos hd] at h
      have e1 : ((2 : ℕ) : ℤ) * ((2 ^ (j + 1) : ℕ) : ℤ) = ((2 ^ (j + 1 + 1) : ℕ) : ℤ) := by push_cast; ring
      have e2 : ((2 ^ (j + 1) : ℕ) : ℤ) / ((2 : ℕ) : ℤ) = ((2 ^ j : ℕ) : ℤ) := by
        push_cast; rw [pow_succ]; exact Int.mul_ediv_cancel _ (by norm_num)
      rw [e1, e2] at h
      simpa [hc] using h
  set e : ℕ → ℂ := fun j => ω ^ j * c j with he_def
  have he0 : e 0 = c 0 := by simp [he_def]
  have he1 : e 1 = ((α + α⁻¹ : ℝ) : ℂ) * e 0 := by
    have h := hrecJ 0
    simp only [if_true, mul_zero, add_zero] at h
    rw [← hμα, he0]; simp only [he_def, pow_one, pow_zero, one_mul]
    rw [show c 1 = (μ : ℂ) * ω⁻¹ * c 0 from h.symm ▸ rfl]
    field_simp
  have herec : ∀ j, e (j + 2) = ((α + α⁻¹ : ℝ) : ℂ) * e (j + 1) - e j := by
    intro j
    have h := hrecJ (j + 1)
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h
    rw [← hμα]
    simp only [he_def]
    have : c (j + 1 + 1) = (μ : ℂ) * ω⁻¹ * c (j + 1) - ω⁻¹ ^ 2 * c j := by rw [h]; ring
    rw [this]
    field_simp
    ring
  obtain ⟨C, hC⟩ := hecke_bound hχ B k
  have hcoprime : ∀ j : ℕ, (2 ^ j : ℕ).Coprime q := fun j => Nat.Coprime.pow_left j hpq
  have hsqrt : ∀ j : ℕ, Real.sqrt ((2 ^ j : ℕ) : ℝ) = Real.sqrt 2 ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => push_cast at *; rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hbound : ∀ j : ℕ, ‖c j‖ ≤ C * Real.sqrt 2 ^ j := by
    intro j
    have := hC (2 ^ j) (by positivity) (hcoprime j)
    rw [hsqrt j] at this
    exact this
  have hc0 : ‖c 0‖ ≠ 0 := by
    have : c 0 = OriginalHeckeCoefficients.coefficient χ u (B.lam k) (B.he k) 1 := by simp [hc]
    rw [this]; exact norm_ne_zero_iff.mpr hρ
  have hc0pos : 0 < ‖c 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
  obtain ⟨j, hj⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < α / Real.sqrt 2 by rw [lt_div_iff₀ hs2]; linarith)).eventually_gt_atTop (C / ‖c 0‖)).exists
  obtain ⟨t, ht, hte⟩ := seq_growth hαpos e he1 herec j
  have h1 : α ^ j * ‖c 0‖ ≤ ‖c j‖ := by
    have : ‖e j‖ = ‖c j‖ := by simp [he_def, norm_mul, norm_pow, hωunit]
    rw [← this, hte, norm_mul, Complex.norm_real, he0, Real.norm_eq_abs, abs_of_nonneg ((by positivity : 0 ≤ α ^ j).trans ht)]
    exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)
  have h2 := h1.trans (hbound j)
  rw [div_pow, div_lt_div_iff₀ hc0pos (by positivity)] at hj
  linarith

theorem levelIndex_nonneg (N m : ℕ) : 0 ≤ levelIndex N m := by
  unfold levelIndex
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun ℓ _ => by positivity)

theorem innerSum_nonneg (N d : ℕ) : 0 ≤ innerSum N d :=
  Finset.sum_nonneg fun n _ => inv_nonneg.2 (levelIndex_nonneg N _)

/-- For odd `d ∣ 4N`: `S_{2d} + ι(d)⁻¹ ≤ S_d`. -/
theorem innerSum_two_mul_add_le (N : ℕ) [NeZero N] (d : ℕ) (hd : Odd d) (hdN : d ∣ 4 * N) :
    innerSum N (2 * d) + (levelIndex N d)⁻¹ ≤ innerSum N d := by
  have hN : 4 * N ≠ 0 := by have := NeZero.ne N; omega
  have hd0 : d ≠ 0 := hd.pos.ne'
  obtain ⟨c, hc⟩ := hdN
  have h1 : 4 * N / d = c := by rw [hc]; exact Nat.mul_div_cancel_left _ hd.pos
  have h2 : 4 * N / (2 * d) = c / 2 := by
    rw [hc, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ hd.pos]
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have hc2 : 2 ∣ c := by
    have : 2 ∣ d * c := by rw [← hc]; exact ⟨2 * N, by ring⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
    · exact absurd (even_iff_two_dvd.2 h) (Nat.not_even_iff_odd.2 hd)
    · exact h
  have himg : innerSum N (2 * d) = ∑ m ∈ (c / 2).divisors.image (2 * ·), (levelIndex N (m * d))⁻¹ := by
    unfold innerSum
    rw [h2, Finset.sum_image (fun a _ b _ h => by simpa using h)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show 2 * n * d = n * (2 * d) by ring]
  rw [himg]
  have hnot : 1 ∉ (c / 2).divisors.image (2 * ·) := by
    simp only [Finset.mem_image, not_exists, not_and]; intro x _ h; omega
  have hins := Finset.sum_insert (f := fun m => (levelIndex N (m * d))⁻¹) hnot
  rw [one_mul] at hins
  rw [add_comm, ← hins]
  unfold innerSum
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => inv_nonneg.2 (levelIndex_nonneg N _)
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_image, Nat.mem_divisors] at hm ⊢
  rcases hm with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
  · exact ⟨one_dvd _, hc0⟩
  · refine ⟨?_, hc0⟩
    simpa [Nat.mul_div_cancel' hc2] using Nat.mul_dvd_mul_left 2 hx

/-- **X10 (Ao_gt_Ae).**  `0 ≤ A_e < A_o` for `N = q²`, `q` odd or `4 ∣ q` (indeed for every `N ≥ 1`).  The injection `n ↦ 2n` maps the
inner sum `S_{2d}` of `A_e` into the inner sum `S_d` of `A_o` (`ι(2n·d) ` terms agree), `φ(2d) = φ(d)`, `μ(2d)² = μ(d)²` for odd `d`,
and the extra term `n = 1` of `S_d` is positive.  R7 §3.4. -/
theorem Ao_gt_Ae (N : ℕ) [NeZero N] : 0 ≤ Ae N ∧ Ae N < Ao N := by
  have hN : 4 * N ≠ 0 := by have := NeZero.ne N; omega
  constructor
  · refine Finset.sum_nonneg fun d _ => ?_
    exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (innerSum_nonneg N d)
  · set f : ℕ → ℚ := fun d => (((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2) / (Nat.totient d : ℚ) * innerSum N d
      with hf
    have hsub : ((4 * N).divisors.filter Odd).image (2 * ·) ⊆ (4 * N).divisors.filter Even := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors] at hx ⊢
      obtain ⟨d, ⟨⟨hd, _⟩, hodd⟩, rfl⟩ := hx
      refine ⟨⟨?_, hN⟩, even_two_mul d⟩
      have : d ∣ N := Nat.Coprime.dvd_of_dvd_mul_left (hodd.coprime_two_right.pow_right 2) hd
      obtain ⟨e, he⟩ := this
      exact ⟨2 * e, by rw [he]; ring⟩
    have hAe : Ae N = ∑ d ∈ (4 * N).divisors.filter Odd,
        (((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2) / (Nat.totient d : ℚ) * innerSum N (2 * d) := by
      unfold Ae
      rw [← Finset.sum_subset hsub, Finset.sum_image (fun a _ b _ h => by simpa using h)]
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hodd : Odd d := (Finset.mem_filter.1 hd).2
        have hcop : Nat.Coprime 2 d := hodd.coprime_two_right.symm
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.totient_mul hcop,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        simp
      · intro d hd hnot
        simp only [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdN, _⟩, e, he⟩ := hd
        obtain rfl : d = 2 * e := by omega
        have heven : Even e := by
          by_contra h
          rw [Nat.not_even_iff_odd] at h
          apply hnot
          simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨e, ⟨⟨(Dvd.intro_left 2 rfl).trans hdN, hN⟩, h⟩, by ring⟩
        have : ¬ Squarefree (2 * e) := by
          intro hsq
          obtain ⟨g, hg⟩ := heven
          have := hsq 2 ⟨g, by rw [hg]; ring⟩
          simp at this
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree this]
    set g : ℕ → ℚ := fun d => (((ArithmeticFunction.moebius d : ℤ) : ℚ) ^ 2) / (Nat.totient d : ℚ) * (levelIndex N d)⁻¹
      with hg
    have hg0 : ∀ d, 0 ≤ g d := fun d =>
      mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (inv_nonneg.2 (levelIndex_nonneg N d))
    have h1mem : 1 ∈ (4 * N).divisors.filter Odd := by simp [hN]
    have hg1 : 0 < g 1 := by simp [hg, levelIndex]
    have hgpos : 0 < ∑ d ∈ (4 * N).divisors.filter Odd, g d :=
      lt_of_lt_of_le hg1 (Finset.single_le_sum (fun d _ => hg0 d) h1mem)
    have : Ae N + ∑ d ∈ (4 * N).divisors.filter Odd, g d ≤ Ao N := by
      rw [hAe, ← Finset.sum_add_distrib]
      unfold Ao
      refine Finset.sum_le_sum fun d hd => ?_
      simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [hg, ← mul_add]
      refine mul_le_mul_of_nonneg_left (innerSum_two_mul_add_le N d hd.2 hd.1.1) ?_
      exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    linarith

end DirichletWeylBound.POS.Unit.Xi
