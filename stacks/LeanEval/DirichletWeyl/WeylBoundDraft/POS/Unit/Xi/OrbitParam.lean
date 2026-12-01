module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Conj
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.K0Orbit

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X5 (S3b): algebra for the orbit parametrisation `W = γ Y_{u/d} γ⁻¹`

Helper lemmas for `lattice_orbit_param` (BLUEPRINT-POS-R7.md §3.2–3.3): composition of `conjVec`,
the stabiliser computation `conjVec g Y_t = conjVec g' Y_{t'} → t' - t ∈ ℤ`, the `T^k`-shift, and the formula for
`δ_z` at `γ Y_t γ⁻¹`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open scoped Classical MatrixGroups

theorem det_cast_q (γ : SL(2, ℤ)) : (γ 0 0 : ℚ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
  have := Matrix.SpecialLinearGroup.det_coe γ
  rw [Matrix.det_fin_two] at this
  exact_mod_cast this

theorem vecMat_conjVec_orb (g : SL(2, ℤ)) (W : Fin 3 → ℚ) :
    vecMat (conjVec g W) = ((g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) * vecMat W *
      (((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)) := by
  have hdet := det_cast_q g
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecMat, conjVec, Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
  all_goals first | ring | linear_combination (-(W 0)) * hdet

theorem conjVec_mul (g h : SL(2, ℤ)) (W : Fin 3 → ℚ) : conjVec (g * h) W = conjVec g (conjVec h W) := by
  have e := vecMat_conjVec_orb (g * h) W
  have e1 := vecMat_conjVec_orb h W
  have e2 := vecMat_conjVec_orb g (conjVec h W)
  rw [e1] at e2
  have : vecMat (conjVec (g * h) W) = vecMat (conjVec g (conjVec h W)) := by
    rw [e, e2]
    have hm : ∀ A B : Matrix (Fin 2) (Fin 2) ℤ, (A * B).map (Int.cast : ℤ → ℚ) =
        A.map Int.cast * B.map Int.cast := fun A B => Matrix.map_mul (f := Int.castRingHom ℚ)
    simp only [Matrix.SpecialLinearGroup.coe_mul, mul_inv_rev, hm, Matrix.mul_assoc]
  funext i
  fin_cases i
  · exact congrFun (congrFun this 0) 0
  · exact congrFun (congrFun this 0) 1
  · exact congrFun (congrFun this 1) 0

theorem conjVec_one (W : Fin 3 → ℚ) : conjVec 1 W = W := by
  funext i
  fin_cases i <;> simp [conjVec, vecMat]

theorem conjVec_neg_one (W : Fin 3 → ℚ) : conjVec (-1) W = W := by
  funext i
  fin_cases i <;>
    simp [conjVec, vecMat, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]

theorem conjVec_inv_conjVec (g : SL(2, ℤ)) (W : Fin 3 → ℚ) : conjVec g⁻¹ (conjVec g W) = W := by
  rw [← conjVec_mul, inv_mul_cancel, conjVec_one]

/-- **Stabiliser computation.**  If `γ Y_t γ⁻¹ = γ' Y_{t'} γ'⁻¹` then `t' - t ∈ ℤ`, and `t = t'` forces `γ = ±γ'`. -/
theorem conj_Yvec_inj (g g' : SL(2, ℤ)) (t t' : ℚ) (h : conjVec g (Yvec t) = conjVec g' (Yvec t')) :
    ∃ k : ℤ, t' = t + k ∧ (k = 0 → g = g' ∨ g = -g') := by
  set H : SL(2, ℤ) := g'⁻¹ * g with hH
  have h1 : conjVec H (Yvec t) = Yvec t' := by
    rw [hH, conjVec_mul, h, conjVec_inv_conjVec]
  obtain ⟨e0, e1, e2⟩ := conjVec_Yvec H t
  rw [h1] at e0 e1 e2
  simp only [Yvec] at e0 e1 e2
  simp at e0 e1 e2
  have hdet := det_cast_q H
  have hcZ : H 1 0 = 0 := by
    by_contra hc
    have hcq : (H 1 0 : ℚ) ≠ 0 := by exact_mod_cast hc
    have a1 := e0.resolve_left hc
    have a2 := e2.resolve_left hc
    have : (H 0 0 : ℚ) * H 1 1 - H 0 1 * H 1 0 = 0 := by
      have b1 : (H 0 1 : ℚ) = H 0 0 * t := by linarith
      have b2 : (H 1 1 : ℚ) = H 1 0 * t := by linarith
      rw [b1, b2]; ring
    linarith
  have hdZ : H 0 0 * H 1 1 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe H
    rw [Matrix.det_fin_two, hcZ] at this
    linarith
  have hdQ : (H 0 0 : ℚ) * H 1 1 = 1 := by exact_mod_cast hdZ
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hdZ with ha | ha
  · have he : H 1 1 = 1 := by rw [ha] at hdZ; simpa using hdZ
    refine ⟨-(H 0 1), ?_, ?_⟩
    · have : (H 0 0 : ℚ) = 1 := by exact_mod_cast ha
      push_cast
      rw [this] at e1
      linarith
    · intro hk
      have hb : H 0 1 = 0 := by omega
      left
      have : H = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, he, hb, hcZ]
      rw [hH] at this
      exact (inv_mul_eq_one.1 this).symm
  · have he : H 1 1 = -1 := by rw [ha] at hdZ; linarith
    refine ⟨H 0 1, ?_, ?_⟩
    · have : (H 0 0 : ℚ) = -1 := by exact_mod_cast ha
      push_cast
      rw [this] at e1
      linarith
    · intro hk
      have : H = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, he, hk, hcZ]
      right
      rw [hH] at this
      have := inv_mul_eq_iff_eq_mul.1 this
      simpa using this

/-- `T^k` shift: `γ T^k Y_{b+k} (γ T^k)⁻¹ = γ Y_b γ⁻¹`. -/
theorem conj_exists_shift (γ : SL(2, ℤ)) (b : ℚ) (k : ℤ) :
    ∃ γ' : SL(2, ℤ), γ' 1 0 = γ 1 0 ∧ conjVec γ' (Yvec (b + k)) = conjVec γ (Yvec b) := by
  have hdet : γ 0 0 * (γ 1 1 + k * γ 1 0) - (γ 0 1 + k * γ 0 0) * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at this
    linear_combination this
  obtain ⟨γ', h00, h01, h10, h11⟩ : ∃ γ' : SL(2, ℤ), γ' 0 0 = γ 0 0 ∧ γ' 0 1 = γ 0 1 + k * γ 0 0 ∧
      γ' 1 0 = γ 1 0 ∧ γ' 1 1 = γ 1 1 + k * γ 1 0 :=
    ⟨⟨!![γ 0 0, γ 0 1 + k * γ 0 0; γ 1 0, γ 1 1 + k * γ 1 0], by
      rw [Matrix.det_fin_two_of]; linear_combination hdet⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨γ', h10, ?_⟩
  obtain ⟨a0, a1, a2⟩ := conjVec_Yvec γ b
  obtain ⟨b0, b1, b2⟩ := conjVec_Yvec γ' (b + k)
  simp only [h00, h01, h10, h11] at b0 b1 b2
  push_cast at b0 b1 b2
  funext i
  fin_cases i
  · simp only [Fin.zero_eta]; rw [b0, a0]; ring
  · simp only [Fin.mk_one]; rw [b1, a1]; ring
  · simp only [Fin.reduceFinMk]; rw [b2, a2]; ring

theorem gamma0_mono {N M : ℕ} (h : N ∣ M) {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) :
    γ ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
  exact (Int.natCast_dvd_natCast.2 h).trans hγ

/-- Every `W ∈ 𝒮_n` is `γ Y_{u/d} γ⁻¹` with `0 ≤ u < d`, `(u,d) = 1`, `d ∣ 4N/n`, `γ ∈ Γ₀(N n d)`. -/
theorem exists_orbit_param (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∣ 4 * N) (W : Fin 3 → ℚ) (hW : InS N n W) :
    ∃ d : ℕ, 0 < d ∧ d ∣ 4 * N / n ∧ ∃ u : ℕ, u < d ∧ Nat.Coprime u d ∧
      ∃ g ∈ CongruenceSubgroup.Gamma0 (N * n * d), conjVec g (Yvec ((u : ℚ) / d)) = W := by
  obtain ⟨γ, hγ, b₀, hb₀⟩ := plusEnd_conj N n hn W hW
  set b' : ℚ := Int.fract b₀ with hb'
  obtain ⟨γ', h10, hγ'⟩ := conj_exists_shift γ b₀ (-⌊b₀⌋)
  have hbk : b₀ + ((-⌊b₀⌋ : ℤ) : ℚ) = b' := by rw [hb', Int.fract]; push_cast; ring
  rw [hbk, hb₀] at hγ'
  have hγ'N : γ' ∈ CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
    simpa [h10] using hγ
  have hnn : 0 ≤ b'.num := Rat.num_nonneg.2 (Int.fract_nonneg b₀)
  have hd : 0 < b'.den := b'.den_pos
  have hlt : b'.num < b'.den := by
    have h1 : (b'.num : ℚ) = b' * b'.den := by
      have := Rat.mul_den_eq_num b'
      linarith
    have h2 : b' < 1 := Int.fract_lt_one b₀
    have : (b'.num : ℚ) < b'.den := by
      rw [h1]; nlinarith [(by exact_mod_cast hd : (0 : ℚ) < b'.den)]
    exact_mod_cast this
  have hu : ((b'.num.toNat : ℕ) : ℚ) / b'.den = b' := by
    have : ((b'.num.toNat : ℕ) : ℤ) = b'.num := Int.toNat_of_nonneg hnn
    have h2 : ((b'.num.toNat : ℕ) : ℚ) = (b'.num : ℚ) := by exact_mod_cast this
    rw [h2]; exact Rat.num_div_den b'
  have hcop : Nat.Coprime b'.num.toNat b'.den := by
    have h : b'.num.natAbs = b'.num.toNat := by omega
    rw [← h]; exact b'.reduced
  have hIC : IsCoprime ((b'.num.toNat : ℕ) : ℤ) (b'.den : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have hS : InS N n (conjVec γ' (Yvec ((b'.num.toNat : ℚ) / b'.den))) := by
    rw [hu, hγ']; exact hW
  have hiff := (conj_mem_iff N n hn γ' hγ'N (b'.num.toNat : ℤ) b'.den hd (by exact_mod_cast hIC)).1
    (by push_cast; exact hS)
  refine ⟨b'.den, hd, hiff.2, b'.num.toNat, by omega, hcop, γ', hiff.1, ?_⟩
  rw [hu, hγ']

theorem delta_alg (a b c d t x y : ℝ) (hy : 0 < y) (hD : (a - c * x) ^ 2 + (c * y) ^ 2 ≠ 0)
    (hdet : a * d - b * c = 1) :
    (2 * c * (d - c * t) * (x * x + y * y) - 2 * (1 + 2 * c * (b - a * t)) * x - 2 * (a ^ 2 * t - a * b)) / y =
      -2 * (((-d * c) * (x ^ 2 + y ^ 2) + (d * a + b * c) * x + (-b) * a) / ((a - c * x) ^ 2 + (c * y) ^ 2) + t) /
        (y / ((a - c * x) ^ 2 + (c * y) ^ 2)) := by
  have h1 : -2 * (((-d * c) * (x ^ 2 + y ^ 2) + (d * a + b * c) * x + (-b) * a) / ((a - c * x) ^ 2 + (c * y) ^ 2) + t) /
        (y / ((a - c * x) ^ 2 + (c * y) ^ 2)) =
      -2 * (((-d * c) * (x ^ 2 + y ^ 2) + (d * a + b * c) * x + (-b) * a) + t * ((a - c * x) ^ 2 + (c * y) ^ 2)) / y := by
    have hD' : (a - c * x) ^ 2 + c ^ 2 * y ^ 2 ≠ 0 := by simpa [mul_pow] using hD
    field_simp
  rw [h1]
  congr 1
  linear_combination (2 * x) * hdet

/-- `δ_z(γ Y_t γ⁻¹) = δ_{γ⁻¹ z}(Y_t) = −2(x + t)/y` at `w = γ⁻¹ z`. -/
theorem delta_conjVec (g : SL(2, ℤ)) (t : ℚ) (z : ℍ) :
    delta z (fun i => ((conjVec g (Yvec t) i : ℚ) : ℝ)) =
      -2 * ((g⁻¹ • z).re + (t : ℝ)) / (g⁻¹ • z).im := by
  obtain ⟨him, hre⟩ := sl_smul_re_im g⁻¹ z
  obtain ⟨v0, v1, v2⟩ := conjVec_Yvec g t
  have hy := z.im_pos
  have hn : (((g⁻¹ : SL(2, ℤ)) 1 0 * z.re + (g⁻¹ : SL(2, ℤ)) 1 1 : ℝ) ^ 2 +
      ((g⁻¹ : SL(2, ℤ)) 1 0 * z.im : ℝ) ^ 2) ≠ 0 := by
    have := (g⁻¹ • z).im_pos
    rw [him] at this
    intro h
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  have hinv : ∀ i j, (g⁻¹ : SL(2, ℤ)) i j = (Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => rfl
  have hdet : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := det_cast_q g
    exact_mod_cast this
  rw [him, hre]
  simp only [hinv, Matrix.adjugate_fin_two] at hn ⊢
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Matrix.empty_val', Matrix.cons_val_zero] at hn ⊢
  have e0 : ((conjVec g (Yvec t) 0 : ℚ) : ℝ) = 1 + 2 * (g 1 0 : ℝ) * ((g 0 1 : ℝ) - g 0 0 * t) := by
    rw [v0]; push_cast; ring
  have e1 : ((conjVec g (Yvec t) 1 : ℚ) : ℝ) = 2 * ((g 0 0 : ℝ) ^ 2 * t - g 0 0 * g 0 1) := by
    rw [v1]; push_cast; ring
  have e2 : ((conjVec g (Yvec t) 2 : ℚ) : ℝ) = 2 * (g 1 0 : ℝ) * ((g 1 1 : ℝ) - g 1 0 * t) := by
    rw [v2]; push_cast; ring
  simp only [delta, e0, e1, e2, Complex.normSq_apply]
  rw [show (z : ℂ).re = z.re from rfl, show (z : ℂ).im = z.im from rfl]
  have := delta_alg (g 0 0) (g 0 1) (g 1 0) (g 1 1) t z.re z.im hy (by push_cast at hn; convert hn using 2 <;> ring) hdet
  push_cast
  convert this using 3 <;> ring

end DirichletWeylBound.POS.Unit.Xi
