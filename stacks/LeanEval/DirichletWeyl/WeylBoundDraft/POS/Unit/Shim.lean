module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Operator
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Shim
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Skeleton

set_option maxSynthPendingDepth 3

/-!
# POS-U first coefficient (interface): `shim1U_pos`, `sign_constantU` (BLUEPRINT-POS-R7 §1, §3, §5)

* `shim1U_pos` (**sorried**, statement only; proved in the Ξ/xi_eval skeleton task): the first z-coefficient of
  `MopU b (twistVec B k)` is a positive real `κ` times the conjugate of the affine split coefficient.
  With `projectU` one has `Ξ(projectU θ*F, v) = Λ_q(F) · coef(θ*F_{residueIndex}, 1, v)` (R7 §3), `κ` absorbs `Λ_q(F) > 0`.
* `sign_constantU` (proved from `shim1U_pos`, copy of `sign_constant`).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Unit
open UpperHalfPlane Complex CongruenceSubgroup TernaryThetaPrincipalDomain
open DirichletWeylBound.POS

variable {q : ℕ} [NeZero q]

/-- **SHIM1 with sign (new content, replaces the existential `shim1` for the purposes of `sign_constantU`).**
For `v` above some height `V` there is a *positive real* `κ` (the explicit Bessel/Whittaker integral
`4π^{1/4} / W_{κ,ir/2}(4π|μ|v)-type`, positive at large `v`) such that for every `y > 0`
`ell y (MopU b F) = unit_b · κ · (√y K_ν(2π y)) · conj(first orbit coefficient of the affine lift at height v)`.
See `notes/POS-SHIM1.md` (recheck section) and tasks. -/
theorem shim1U_pos {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k = 1) (b : Bool)
    (hb : χ (-1) = (sgn b : ℂ))
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    ∃ V : ℝ, ∀ (v : ℝ) (hv : 0 < v), V < v → ∃ κ : ℝ, 0 < κ ∧ ∀ y : ℝ, 0 < y →
      ell y (MopU b (twistVec B k)) = parityUnit b * (κ : ℂ) *
        OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y *
        star (TernaryThetaKernelCoefficient.coefficient (q*q) 0 1 (affineLift B k b) v hv) :=
  Xi.shim1U_pos_of_leaves hχ B k hk b hb hρ

/-- **SIGN.**  Combining `shim1U_pos`, `split_dep`, `split_even/odd`, `ell_twist`: the constant
`κ · cov⁻¹ · √v · count · weight(λ,v) · (…)  / profile ν 1 y` is a positive real.  Needs the weight positivity at
the chosen `v` (`AngularGaussianPositiveHeight.exists_above`), Γ-factor positivity
(`SelectedGammaUncompletion.gammaPair`), the sign of `κ` from the explicit Bessel integral
.  Note that `Mop` is *linear* in `F` and the lift
antilinear, so the result is proportional to `ρ_u(1) · central`, NOT its conjugate (two conjugations cancel). -/
theorem sign_constantU {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (B : OriginalCubicSpectralBasis.Basis χ) (k : B.ι) (hk : B.parity k = 1) (b : Bool)
    (hb : χ (-1) = (sgn b : ℂ))
    (hρ : OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 ≠ 0) :
    ∃ y : ℝ, ∃ hy : 0 < y, OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧
        ell y (MopU b (twistVec B k)) = (c : ℂ) * ell y (twistVec B k) * (B.central k) := by
  obtain ⟨V, hV⟩ := shim1U_pos hχ B k hk b hb hρ
  obtain ⟨v, hVv, hv0, hwe, hwo⟩ := AngularGaussianPositiveHeight.exists_above (B.lam k) V
  obtain ⟨κ, hκ, hE⟩ := hV v hv0 hVv
  obtain ⟨g, hg, hgE⟩ := gammaPair_pos false (B.positive k)
  obtain ⟨g', hg', hgO⟩ := gammaPair_pos true (B.positive k)
  obtain ⟨y, hy, hyne⟩ : ∃ y : ℝ, 0 < y ∧
      OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y ≠ 0 := by
    have h1 := BesselKLargeAsymptotic.eventually_ne_zero (Complex.sqrt (1/4 - (B.lam k : ℂ)))
    obtain ⟨x, hx, hx0⟩ := (h1.and (Filter.eventually_gt_atTop (0 : ℝ))).exists
    refine ⟨x / (2 * Real.pi), by positivity, ?_⟩
    unfold OriginalPoincareBessel.profile
    have hx' : (2 * Real.pi * |((1:ℤ):ℝ)| * (x / (2 * Real.pi))) = x := by
      simp; field_simp
    rw [hx']
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne') hx
  have hcov : (0 : ℝ) < (TernaryThetaPrincipalDomain.coveringDegree (q*q) : ℝ) :=
    Nat.cast_pos.mpr (TernaryThetaPrincipalDomain.coveringDegree_pos _)
  have hcnt : (0 : ℝ) < (AffineFiniteRationalTransfer.count q : ℝ) :=
    Nat.cast_pos.mpr (AffineFiniteRationalTransfer.count_pos q)
  refine ⟨y, hy, hyne, ?_⟩
  rw [hE y hy, ell_twist hχ B k hy]
  cases b
  · have hχ1 : χ (-1) = 1 := by simpa [sgn] using hb
    rw [split_even B k hk hχ1 hρ v hv0]
    refine ⟨κ * ((TernaryThetaPrincipalDomain.coveringDegree (q*q) : ℝ))⁻¹ * Real.sqrt v *
      (AffineFiniteRationalTransfer.count q : ℝ) * AngularGaussianWeights.evenWeight (B.lam k) v * g / 2,
      by positivity, ?_⟩
    have e1 : OriginalAngularProfiles.evenCoefficient B k =
        OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 / 2 * (g : ℂ) * B.central k := by
      rw [OriginalAngularProfiles.evenCoefficient, hgE]
    rw [e1]
    simp only [parityUnit]
    generalize OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 = ρ
    generalize B.central k = ce
    generalize OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y = P
    simp only [map_mul, map_div₀, map_inv₀, Complex.star_def, Complex.conj_ofReal, map_natCast,
      Complex.conj_conj, map_ofNat]
    push_cast
    ring
  · have hχ1 : χ (-1) = -1 := by simpa [sgn] using hb
    rw [split_odd B k hk hχ1 hρ v hv0]
    refine ⟨κ * ((TernaryThetaPrincipalDomain.coveringDegree (q*q) : ℝ))⁻¹ * (v ^ (3/2 : ℝ)) *
      (AffineFiniteRationalTransfer.count q : ℝ) * AngularGaussianWeights.oddWeight (B.lam k) v * g' *
      Real.pi, by positivity, ?_⟩
    have e1 : OriginalAngularProfiles.oddCoefficient B k = Complex.I * (Real.pi : ℂ) *
        OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 * (g' : ℂ) * B.central k := by
      rw [OriginalAngularProfiles.oddCoefficient, hgO]
    rw [e1]
    simp only [parityUnit]
    generalize OriginalHeckeCoefficients.coefficient χ (B.vector k) (B.lam k) (B.he k) 1 = ρ
    generalize B.central k = ce
    generalize OriginalPoincareBessel.profile (Complex.sqrt (1/4 - (B.lam k : ℂ))) 1 y = P
    simp only [map_mul, map_div₀, map_inv₀, Complex.star_def, Complex.conj_ofReal, map_natCast,
      Complex.conj_conj, map_ofNat, Complex.conj_I]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    simp only [map_neg, Complex.conj_I]
    linear_combination (-1 : ℂ) * (↑κ * P * (↑(coveringDegree (q * q)))⁻¹ * ((v ^ (3/2 : ℝ) : ℝ) : ℂ) * ↑(AffineFiniteRationalTransfer.count q) * ↑(AngularGaussianWeights.oddWeight (B.lam k) v) * ↑Real.pi * ρ * ↑g' * ce) * Complex.I_sq

end DirichletWeylBound.POS.Unit
