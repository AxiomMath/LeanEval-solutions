module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Period.Cusp
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Fourier

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X3, X4: the Kohnen congruence and the conjugation lemma (BLUEPRINT-POS-R7.md §2.2, §3.3)

* X3 `plusEnd_conj`: every `W ∈ 𝒮_n` is `γ Y_{b₀} γ⁻¹` with `γ ∈ Γ₀(N)`, `b₀ ∈ ℚ` (reuse
  `POS.Period.exists_gamma0_conj_of_coprime`, generalised to rational `B`).
* X4 `conj_mem_iff`: for `γ ∈ Γ₀(N)`, `b₀ = u/d` in lowest terms, `n ∣ 4N`:
  `γ Y_{b₀} γ⁻¹ ∈ 𝒮_n ↔ γ ∈ Γ₀(Nnd) ∧ d ∣ 4N/n`, and then `R(W_B/2) = μ(d)/φ(d)`.
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open TernaryThetaPrincipalDomain (domain coveringDegree)
open scoped Classical

/-- Core step over `ℚ` (generalising `Period.exists_gamma0_conj_of_coprime` to a rational `B`): if the matrix
`[[A,B],[C,-A]]` has the integral vector `(p,q) ≠ 0` as a `+1`-eigenvector, then it is `γ Y_{b₀} γ⁻¹` where the first
column of `γ ∈ SL₂(ℤ)` is `(p,q)/g`, `g = gcd(p,q)`. -/
theorem exists_conj_of_eigen (A B C : ℚ) (p q : ℤ) (hpq : p ≠ 0 ∨ q ≠ 0)
    (h1 : A * p + B * q = p) (h2 : C * p - A * q = q) :
    ∃ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : ℤ), 0 < g ∧ g * γ 0 0 = p ∧ g * γ 1 0 = q ∧
      ∃ b₀ : ℚ, conjVec γ (Yvec b₀) = ![A, B, C] := by
  have hpos : 0 < Int.gcd p q := by
    rcases hpq with h | h
    · exact Int.gcd_pos_of_ne_zero_left q h
    · exact Int.gcd_pos_of_ne_zero_right p h
  obtain ⟨g0, x, y, hg0, hxy, hx0, hy0⟩ := Int.exists_gcd_one' hpos
  obtain ⟨α, β, hαβ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  have hdet : (!![x, -β; y, α] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linarith
  set γ : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![x, -β; y, α], hdet⟩ with hγ
  refine ⟨γ, g0, by exact_mod_cast hg0, by simp [hγ, hx0]; ring, by simp [hγ, hy0]; ring, ?_⟩
  have hx : (g0 : ℚ) * x = p := by exact_mod_cast (by rw [hx0]; ring : (g0 : ℤ) * x = p)
  have hy : (g0 : ℚ) * y = q := by exact_mod_cast (by rw [hy0]; ring : (g0 : ℤ) * y = q)
  have hg : (g0 : ℚ) ≠ 0 := by exact_mod_cast hg0.ne'
  have E1 : A * x + B * y = x := by
    apply mul_left_cancel₀ hg; linear_combination h1 + A * hx + B * hy - hx
  have E2 : C * x - A * y = y := by
    apply mul_left_cancel₀ hg; linear_combination h2 + C * hx - A * hy - hy
  have hdq : (x : ℚ) * α + β * y = 1 := by exact_mod_cast hαβ.symm ▸ (by ring : x * α + β * y = α * x + β * y)
  set b₀ : ℚ := (2 * A * (-β) * α + B * α ^ 2 - C * β ^ 2) / 2 with hb₀
  set Γ : Matrix (Fin 2) (Fin 2) ℚ := !![(x : ℚ), -β; y, α] with hΓ
  set M : Matrix (Fin 2) (Fin 2) ℚ := !![A, B; C, -A] with hM
  set Y : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2 * b₀; 0, -1] with hY
  have hdetQ : Γ.det = 1 := by
    rw [hΓ, Matrix.det_fin_two_of]; push_cast; linarith
  have hGG : Γ * Γ.adjugate = 1 := by rw [Matrix.mul_adjugate, hdetQ]; simp
  have hGG' : Γ.adjugate * Γ = 1 := by rw [Matrix.adjugate_mul, hdetQ]; simp
  have hP : Γ.adjugate * M * Γ = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hΓ, hM, hY, hb₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]
    all_goals first
      | ring1
      | linear_combination (α : ℚ) * E1 + (β : ℚ) * E2 + hdq
      | linear_combination (-(y : ℚ)) * E1 + (x : ℚ) * E2
      | linear_combination (α : ℚ) * E1 + (β : ℚ) * E2 - hdq
      | linear_combination (-(y : ℚ)) * E1 + (x : ℚ) * E2 - hdq
      | linear_combination (-(y : ℚ)) * E1 + (x : ℚ) * E2 + hdq
      | linear_combination (-(α : ℚ)) * E1 + (-(β : ℚ)) * E2 - hdq
      | linear_combination (-(α : ℚ)) * E1 + (-(β : ℚ)) * E2 + hdq
  have hMeq : M = Γ * Y * Γ.adjugate := by
    have : Γ * (Γ.adjugate * M * Γ) * Γ.adjugate = (Γ * Γ.adjugate) * M * (Γ * Γ.adjugate) := by
      simp only [Matrix.mul_assoc]
    rw [hP, hGG, Matrix.one_mul, Matrix.mul_one] at this
    exact this.symm
  refine ⟨b₀, ?_⟩
  have hv : vecMat (Yvec b₀) = Y := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [vecMat, Yvec, hY]
  have e1 : (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ) = Γ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hΓ, hγ]
  have e2 : (((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)).map (Int.cast : ℤ → ℚ) =
      Γ.adjugate := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hΓ, hγ, Matrix.adjugate_fin_two]
  have : conjVec γ (Yvec b₀) = ![(Γ * Y * Γ.adjugate) 0 0, (Γ * Y * Γ.adjugate) 0 1,
      (Γ * Y * Γ.adjugate) 1 0] := by
    simp only [conjVec, hv, e1, e2]
  rw [this, ← hMeq]
  simp [hM]

/-- **X3 (plusEnd_conj).**  Kohnen congruence: for `n ∣ 4N` and `W ∈ 𝒮_n`, the `+1`-eigenline of `W` is spanned by
`(W_A+1, W_C) ∝ (1 + Nn j', Nn c'')` with `gcd(1+Nnj', N) = 1`, hence one endpoint is `Γ₀(N)`-equivalent to `∞`:
`W = γ Y_{b₀} γ⁻¹` with `γ ∈ Γ₀(N)`, `b₀ ∈ ℚ` (unique mod 1).  R7 §2.2.  Core step: `Period.exists_gamma0_conj_of_coprime`
(generalise `discOneMatrix` to rational `B`).  Numerically checked for `N ∈ {9,25,36,100,900}`. -/
theorem plusEnd_conj (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∣ 4 * N) (W : Fin 3 → ℚ) (hW : InS N n W) :
    ∃ γ ∈ CongruenceSubgroup.Gamma0 N, ∃ b₀ : ℚ, conjVec γ (Yvec b₀) = W := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, ⟨c, hc⟩, hQ⟩ := hW
  have hWeq : W = ![W 0, W 1, W 2] := by
    ext i; fin_cases i <;> rfl
  have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  set p : ℤ := 1 + N * n * k with hp
  set q : ℤ := N * n * c with hq
  have hA : W 0 = 2 * p - 1 := by rw [hk, hp]; push_cast; ring
  have hC : W 2 = 2 * q := by rw [hc, hq]; push_cast; ring
  have E1 : W 0 * p + W 1 * q = p := by
    rw [hA, hC] at hQ
    rw [hA]; linear_combination (1/2 : ℚ) * hQ
  have E2 : W 2 * p - W 0 * q = q := by
    rw [hA, hC]; ring
  by_cases hpq : p ≠ 0 ∨ q ≠ 0
  · obtain ⟨γ, g, hg, h1, h2, b₀, hb⟩ := exists_conj_of_eigen (W 0) (W 1) (W 2) p q hpq E1 E2
    refine ⟨γ, ?_, b₀, hb.trans hWeq.symm⟩
    rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcop : IsCoprime p (N : ℤ) := ⟨1, -(n * k), by rw [hp]; ring⟩
    have hgp : IsCoprime g (N : ℤ) := hcop.of_isCoprime_of_dvd_left ⟨γ 0 0, h1.symm⟩
    have : (N : ℤ) ∣ g * γ 1 0 := by rw [h2, hq]; exact ⟨n * c, by ring⟩
    exact hgp.symm.dvd_of_dvd_mul_left this
  · push Not at hpq
    obtain ⟨hp0, hq0⟩ := hpq
    have hN1 : N = 1 := by
      have : (N : ℤ) ∣ 1 := ⟨-(n * k), by linarith [hp0, hp]⟩
      exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this
    subst hN1
    have hA' : W 0 = -1 := by rw [hA, hp0]; norm_num
    have hC' : W 2 = 0 := by rw [hC, hq0]; norm_num
    obtain ⟨γ, g, hg, h1, h2, b₀, hb⟩ := exists_conj_of_eigen (W 0) (W 1) (W 2) (n * l) 4
      (Or.inr (by norm_num)) (by rw [hA', hl]; push_cast; field_simp; ring)
      (by rw [hA', hC']; push_cast; ring)
    refine ⟨γ, ?_, b₀, hb.trans hWeq.symm⟩
    rw [CongruenceSubgroup.Gamma0_mem]
    exact Subsingleton.elim _ _

theorem conjVec_Yvec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℚ) :
    conjVec γ (Yvec b) 0 = 1 + 2 * (γ 1 0 : ℚ) * ((γ 0 1 : ℚ) - γ 0 0 * b) ∧
    conjVec γ (Yvec b) 1 = 2 * ((γ 0 0 : ℚ) ^ 2 * b - γ 0 0 * γ 0 1) ∧
    conjVec γ (Yvec b) 2 = 2 * (γ 1 0 : ℚ) * ((γ 1 1 : ℚ) - γ 1 0 * b) := by
  have hdet : (γ 0 0 : ℚ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  simp only [conjVec, vecMat, Yvec, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    first | linear_combination hdet | linear_combination (0:ℚ) * hdet

theorem conjVec_Yvec_Q (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (b : ℚ) :
    conjVec γ (Yvec b) 0 ^ 2 + conjVec γ (Yvec b) 1 * conjVec γ (Yvec b) 2 = 1 := by
  obtain ⟨h0, h1, h2⟩ := conjVec_Yvec γ b
  have hdet : (γ 0 0 : ℚ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  rw [h0, h1, h2]
  linear_combination (4 * (γ 1 0 : ℚ) * ((γ 0 1 : ℚ) - γ 0 0 * b)) * (-hdet)

/-- **X4a (conj_mem_iff).**  Pure algebra (R7 §3.3): for `γ = (α x; Ny₁ δ) ∈ Γ₀(N)`, `b₀ = u/d` in lowest terms (`d > 0`)
and `n ∣ 4N`: `γ Y_{b₀} γ⁻¹ ∈ 𝒮_n ↔ γ ∈ Γ₀(N n d) ∧ d ∣ 4N/n`.
With `W_A − 1 = 2Ny₁(x − αb₀)`, `W_B/2 = α²b₀ − αx`, `W_C = 2Ny₁(δ − Ny₁b₀)`; `δ y₁(x−αb₀) − x y₁(δ−Ny₁b₀) = −y₁b₀`;
on `Γ₀(Nnd)`, `gcd(α,d) = 1`.  Checked on 1.3·10⁵ random cases. -/
theorem conj_mem_iff (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∣ 4 * N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (u : ℤ) (d : ℕ) (hd : 0 < d) (hud : IsCoprime u (d : ℤ)) :
    InS N n (conjVec γ (Yvec ((u : ℚ) / d))) ↔
      γ ∈ CongruenceSubgroup.Gamma0 (N * n * d) ∧ d ∣ 4 * N / n := by
  obtain ⟨hA, hB, hC⟩ := conjVec_Yvec γ ((u : ℚ) / d)
  have hQ := conjVec_Yvec_Q γ ((u : ℚ) / d)
  have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at this
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨y, hy⟩ : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγ
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  have hyq : (γ 1 0 : ℚ) = N * y := by exact_mod_cast hy
  have hmem : ∀ M : ℕ, γ ∈ CongruenceSubgroup.Gamma0 M ↔ (M : ℤ) ∣ γ 1 0 := fun M => by
    rw [CongruenceSubgroup.Gamma0_mem]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  set w : ℚ := (u : ℚ) / d with hw
  have hu : (u : ℚ) = w * d := by rw [hw]; field_simp
  have hud0 := hud
  unfold InS
  rw [hA, hB, hC]
  rw [hA, hB, hC] at hQ
  constructor
  · rintro ⟨⟨kA, hA'⟩, ⟨kB, hB'⟩, ⟨kC, hC'⟩, -⟩
    have e1 : (y : ℚ) * (γ 0 1 * d - γ 0 0 * u) = n * kA * d := by
      have : (N : ℚ) * (d * ((y : ℚ) * (γ 0 1 - γ 0 0 * w) - n * kA)) = 0 := by
        rw [hyq] at hA'
        linear_combination (d / 2 : ℚ) * hA'
      have := (mul_eq_zero.1 this).resolve_left hN
      have := (mul_eq_zero.1 this).resolve_left hdq
      rw [hu]
      linear_combination (d : ℚ) * this
    have e2 : (y : ℚ) * (γ 1 1 * d - γ 1 0 * u) = n * kC * d := by
      have : (N : ℚ) * (d * ((y : ℚ) * (γ 1 1 - γ 1 0 * w) - n * kC)) = 0 := by
        rw [hyq] at hC' ⊢
        linear_combination (d / 2 : ℚ) * hC'
      have := (mul_eq_zero.1 this).resolve_left hN
      have := (mul_eq_zero.1 this).resolve_left hdq
      rw [hu, hyq]
      rw [hyq] at this
      linear_combination (d : ℚ) * this
    have e1Z : y * (γ 0 1 * d - γ 0 0 * u) = n * kA * d := by exact_mod_cast e1
    have e2Z : y * (γ 1 1 * d - γ 1 0 * u) = n * kC * d := by exact_mod_cast e2
    have hyu : y * u = γ 0 1 * (n * kC * d) - γ 1 1 * (n * kA * d) := by
      rw [← e1Z, ← e2Z, hy]
      rw [hy] at hdetZ
      linear_combination (-(y * u)) * hdetZ
    have hyd : y * d = γ 0 0 * (n * kC * d) - N * y * (n * kA * d) := by
      rw [← e1Z, ← e2Z, hy]
      rw [hy] at hdetZ
      linear_combination (-(y * d)) * hdetZ
    obtain ⟨s, t, hst⟩ := hud0
    have hnd : ((n : ℤ) * d) ∣ y := by
      have : y = s * (y * u) + t * (y * d) := by linear_combination (-y) * hst
      rw [this, hyu, hyd]
      refine dvd_add (Dvd.dvd.mul_left ?_ _) (Dvd.dvd.mul_left ?_ _)
      · exact ⟨γ 0 1 * kC - γ 1 1 * kA, by ring⟩
      · exact ⟨γ 0 0 * kC - N * y * kA, by ring⟩
    obtain ⟨y', hy'⟩ := hnd
    have h3 : ((N * n * d : ℕ) : ℤ) ∣ γ 1 0 := by
      push_cast
      rw [hy, hy']
      exact ⟨y', by ring⟩
    have hcop : IsCoprime (γ 0 0) (d : ℤ) := by
      refine ⟨γ 1 1, -(γ 0 1 * (N * n * y')), ?_⟩
      rw [hy, hy'] at hdetZ
      linear_combination hdetZ
    refine ⟨(hmem _).2 h3, ?_⟩
    obtain ⟨m, hm⟩ := hn
    have hm' : 4 * N / n = m := by rw [hm]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hn0)
    rw [hm']
    have hB2 : (m : ℚ) * ((γ 0 0) ^ 2 * u - γ 0 0 * γ 0 1 * d) = kB * d := by
      have h4 : (4 : ℚ) * N = n * m := by exact_mod_cast hm
      have : (n : ℚ) * ((m : ℚ) * ((γ 0 0) ^ 2 * u - γ 0 0 * γ 0 1 * d) - kB * d) = 0 := by
        rw [eq_div_iff (by positivity)] at hB'
        rw [hu]
        linear_combination (d : ℚ) * hB' - (d * (γ 0 0 ^ 2 * w - γ 0 0 * γ 0 1) : ℚ) * h4
      have := (mul_eq_zero.1 this).resolve_left hnq
      linear_combination this
    have hB2Z : (m : ℤ) * ((γ 0 0) ^ 2 * u - γ 0 0 * γ 0 1 * d) = kB * d := by exact_mod_cast hB2
    have : (d : ℤ) ∣ m * (γ 0 0 ^ 2 * u) := by
      have : (m : ℤ) * (γ 0 0 ^ 2 * u) = d * (kB + m * γ 0 0 * γ 0 1) := by linear_combination hB2Z
      exact ⟨_, this⟩
    have := ((hcop.pow_left (m := 2)).mul_left hud).symm.dvd_of_dvd_mul_right this
    exact_mod_cast this
  · rintro ⟨h3, e, he⟩
    obtain ⟨z, hz⟩ := (hmem _).1 h3
    push_cast at hz
    have hm : 4 * N / n * n = 4 * N := Nat.div_mul_cancel hn
    rw [he] at hm
    have h4 : (4 : ℚ) * N = d * e * n := by exact_mod_cast hm.symm
    have hzq : (γ 1 0 : ℚ) = N * n * d * z := by exact_mod_cast hz
    refine ⟨⟨z * (γ 0 1 * d - γ 0 0 * u), ?_⟩, ⟨e * γ 0 0 ^ 2 * u - d * e * γ 0 0 * γ 0 1, ?_⟩,
      ⟨z * (γ 1 1 * d - γ 1 0 * u), ?_⟩, hQ⟩
    · push_cast
      rw [hzq, hu]; ring
    · push_cast
      rw [eq_div_iff (by positivity), hu]
      linear_combination (γ 0 0 ^ 2 * w - γ 0 0 * γ 0 1) * h4
    · push_cast
      rw [hzq, hu]; ring

/-- **X4b (conj_ramanujan).**  Under the equivalent conditions of `conj_mem_iff`, the phase average of the `B`-coordinate is
`R(W_B/2) = μ(d)/φ(d)` (`W_B/2 = α²b₀ − αx`, `gcd(α,d) = 1`, then `ramanujan_avg`).  R7 §3.3. -/
theorem conj_ramanujan (N : ℕ) [NeZero N] (n : ℕ) (hn : n ∣ 4 * N) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (u : ℤ) (d : ℕ) (hd : 0 < d) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (N * n * d)) (hud : IsCoprime u (d : ℤ))
    (hdn : d ∣ 4 * N / n) :
    ramanujanAvg N (conjVec γ (Yvec ((u : ℚ) / d)) 1 / 2) =
      ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (Nat.totient d : ℂ) := by
  obtain ⟨-, hB, -⟩ := conjVec_Yvec γ ((u : ℚ) / d)
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨z, hz⟩ : ((N * n * d : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hγ
  have hdetZ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at this
  have hcop : IsCoprime (γ 0 0) (d : ℤ) := by
    refine ⟨γ 1 1, -(γ 0 1 * (N * n * z)), ?_⟩
    rw [hz] at hdetZ
    push_cast at hdetZ
    linear_combination hdetZ
  have hd4 : d ∣ 4 * N := hdn.trans (Nat.div_dvd_of_dvd hn)
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have key : conjVec γ (Yvec ((u : ℚ) / d)) 1 / 2 =
      (((γ 0 0 ^ 2 * u - γ 0 0 * γ 0 1 * d : ℤ) : ℚ)) / d := by
    rw [hB]; push_cast; field_simp
  have h1 : IsCoprime (γ 0 0 ^ 2 * u) (d : ℤ) := (hcop.pow_left).mul_left hud
  have h2 : (γ 0 0 ^ 2 * u - γ 0 0 * γ 0 1 * d : ℤ) = γ 0 0 ^ 2 * u + (d : ℤ) * (-(γ 0 0 * γ 0 1)) := by ring
  have hcp : IsCoprime (γ 0 0 ^ 2 * u - γ 0 0 * γ 0 1 * d : ℤ) (d : ℤ) := by
    rw [h2]; exact IsCoprime.add_mul_left_left h1 _
  rw [key, ramanujan_avg N d hd4 _ hcp]

end DirichletWeylBound.POS.Unit.Xi
