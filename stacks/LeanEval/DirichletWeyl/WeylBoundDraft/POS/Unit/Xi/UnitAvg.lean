module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Defs
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Lattice
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.K0Orbit
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.Conj
public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Unit.Xi.OrbitParam

set_option maxSynthPendingDepth 3

/-!
# POS-Ξ X5 (S3): the unit average of the lattice sums is the orbit-decomposed kernel

`thetaPhi_unit_avg` (BLUEPRINT-POS-R7.md §2.1–2.2, §3.3), split into
* `unit_avg_lattice` (rescale `V = W/n`, phase average over the units = `ramanujanAvg`),
* `lattice_orbit_param` (orbit parametrisation `W = γ Y_{u/d} γ⁻¹` of `𝒮_n`).
-/

@[expose] public section

noncomputable section

namespace DirichletWeylBound.POS.Unit.Xi

open HyperbolicQuotient UpperHalfPlane MeasureTheory Set TernaryThetaRectangularDiscriminant TernaryThetaAffineCoordinates
open TernaryThetaCosetTranslation (e)
open scoped Classical

variable {q : ℕ} [NeZero q]

/-- The normalising constant `c(v)`: `√v e^{−2πv}` (even), `v^{3/2} e^{−2πv}` (odd) — the prefactor of `kernelCoeff`
at `μ = 1`, after the scaling `W = nV` of R7 §2.1 (the `n`-powers cancel against `xiExp`). -/
def cfun : Bool → ℝ → ℝ
  | false, v => Real.sqrt v * Real.exp (-2 * Real.pi * v)
  | true, v => v ^ (3 / 2 : ℝ) * Real.exp (-2 * Real.pi * v)

/-- The test weight `−δ_w(Y_t) = 2(x+t)/y` (odd) resp. `1` (even), of the translated geodesic `Y_t = (1, 2t, 0)`. -/
def gjW : Bool → ℝ → ℍ → ℂ
  | false, _, _ => 1
  | true, t, w => ((2 * (w.re + t) / w.im : ℝ) : ℂ)

/-- The Gaussian orbit term `gjW · e^{−πvδ_w(Y_t)²}`, `δ_w(Y_t) = −2(x+t)/y`: the summand of the lattice sum at the
vector `γ Y_t γ⁻¹` is `gj b v t (γ⁻¹ • z)` (R7 §3.2). -/
def gj (b : Bool) (v t : ℝ) (w : ℍ) : ℂ :=
  gjW b t w * ((Real.exp (-4 * Real.pi * v * ((w.re + t) / w.im) ^ 2) : ℝ) : ℂ)

/-- The orbit sum `Σ_{γ ∈ Γ₀(m)/±} gj(γ w)`. -/
def orbitSum (m : ℕ) (b : Bool) (v t : ℝ) (w : ℍ) : ℂ :=
  ∑' γ : effectiveGamma0 m, gj b v t (γ • w)

/-- The orbit-decomposed kernel (R7 §3.2–3.3): `c(v) Σ_{n ∣ 4N} Σ_{d ∣ 4N/n} Σ_{u mod d, (u,d)=1} (μ(d)/φ(d))
Σ_{γ ∈ Γ₀(Nnd)/±} gj(γ z)`, for `N = q²`. -/
def thetaR (q : ℕ) [NeZero q] (b : Bool) (v : ℝ) (z : ℍ) : ℂ :=
  (cfun b v : ℂ) * ∑ n ∈ (4 * (q * q)).divisors, ∑ d ∈ (4 * (q * q) / n).divisors,
    ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
      ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ) *
        orbitSum (q * q * n * d) b v ((u : ℝ) / d) z

/-- The unit scalings as a homomorphism `(ℤ/4N)ˣ →* Sym(Residues)`. -/
def unitHom (N : ℕ) [NeZero N] : (ZMod (period N))ˣ →* Equiv.Perm (Residues (width N) (period N)) where
  toFun := unitAct N
  map_one' := by
    ext r <;> simp [unitAct]
  map_mul' a a' := by
    ext r <;> simp [unitAct, mul_assoc] <;> ring

/-- The sum over the components `s(n,j)` defining `Θ^U`, for a single element `σ` of `Sym(Residues)`:
`Θ^U = |imageU|⁻¹ Σ_{σ ∈ imageU} Θ^σ`. -/
def thetaPhi (q : ℕ) [NeZero q] (b : Bool) (v : ℝ) (z : ℍ)
    (σ : Equiv.Perm (Residues (width (q * q)) (period (q * q)))) : ℂ :=
  ∑ n ∈ (4 * (q * q)).divisors, (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
    ∑ j : ZMod (period (q * q)), e (-((n : ℝ) * (j.val : ℝ) / (4 * (q * q : ℕ)))) *
      kernelCoeff (q * q) b (σ (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z

/-! ### The lattice `𝒮_n` -/

/-- The real vector `W_n(x) = (1 + 2Nnx₀, n x₁/(2N), 2Nnx₂)` of the lattice `𝒮_n` (R7 §2.1). -/
def Wn (N n : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℝ :=
  ![1 + 2 * N * n * (x 0 : ℝ), n * (x 1 : ℝ) / (2 * N), 2 * N * n * (x 2 : ℝ)]

/-- The Gaussian part of the lattice sum at `W_n(x)`, restricted to `Q = 1`. -/
def Hn (N : ℕ) (b : Bool) (v : ℝ) (z : ℍ) (n : ℕ) (x : Fin 3 → ℤ) : ℂ :=
  if quadForm (Wn N n x) = 1 then kerTerm b v z (Wn N n x) else 0

/-- The phase average `R(W_B/2)` at `W_n(x)`. -/
def Rn (N : ℕ) [NeZero N] (n : ℕ) (x : Fin 3 → ℤ) : ℂ :=
  ramanujanAvg N ((n * x 1 : ℚ) / (4 * N))

section PartA

variable {N : ℕ} [NeZero N]

theorem delta_smul (z : ℍ) (c : ℝ) (V : Fin 3 → ℝ) : delta z (c • V) = c * delta z V := by
  simp only [delta, Pi.smul_apply, smul_eq_mul]
  ring

theorem quadForm_smul (c : ℝ) (V : Fin 3 → ℝ) : quadForm (c • V) = c ^ 2 * quadForm V := by
  simp only [quadForm, Pi.smul_apply, smul_eq_mul]
  ring

/-- The integer index `x = (w₀, (aj).val + 4N w₁, w₂)` of the lattice vector. -/
def xj (N : ℕ) [NeZero N] (a : (ZMod (period N))ˣ) (j : ZMod (period N)) (w : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![w 0, (((a : ZMod (period N)) * j).val : ℤ) + 4 * N * w 1, w 2]

theorem cosetPt_unit_ff (n : ℕ) (hn : n ∣ 4 * N) (a : (ZMod (period N))ˣ) (j : ZMod (period N))
    (w : Fin 3 → ℤ) :
    cosetPt N (POS.Unit.unitAct N a (firstFamily N n j)) w = (1 / (n : ℝ)) • Wn N n (xj N a j w) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hlt : 4 * N / n < 2 * (width N) ^ 2 := by
    have : 4 * N / n ≤ 4 * N := Nat.div_le_self _ _
    have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
    simp only [width]
    nlinarith
  have hval : (((4 * N / n : ℕ) : ZMod (2 * (width N) ^ 2))).val = 4 * N / n := ZMod.val_natCast_of_lt hlt
  have hdiv : ((4 * N / n : ℕ) : ℝ) = 4 * N / n := by
    rw [Nat.cast_div hn hnR]; push_cast; ring
  funext i
  fin_cases i
  · simp [cosetPt, POS.Unit.unitAct, firstFamily, Wn, xj, hval, hdiv]
    field_simp
  · simp [cosetPt, POS.Unit.unitAct, firstFamily, Wn, xj]
    field_simp
    push_cast
    ring
  · simp [cosetPt, POS.Unit.unitAct, firstFamily, Wn, xj]
    field_simp

theorem rpow_two_div (n : ℝ) (hn : 0 < n) (v : ℝ) (hv : 0 < v) :
    (n ^ 2 * v) ^ (3 / 2 : ℝ) = n ^ 3 * v ^ (3 / 2 : ℝ) := by
  rw [Real.mul_rpow (by positivity) hv.le]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
  rw [← Real.rpow_natCast]
  norm_num

theorem kernelCoeff_eq_kerTerm (b : Bool) (s : Residues (width N) (period N)) (μ v : ℝ) (z : ℍ) :
    kernelCoeff N b s μ v z = ((if b then v ^ (3 / 2 : ℝ) else Real.sqrt v) * Real.exp (-2 * Real.pi * μ * v) : ℝ) *
      ∑' w : Fin 3 → ℤ, if quadForm (cosetPt N s w) = μ then kerTerm b v z (cosetPt N s w) else 0 := by
  cases b
  · simp only [kernelCoeff, kerTerm, Bool.false_eq_true, if_false]
  · simp only [kernelCoeff, kerTerm, if_true]

theorem kernelCoeff_ff (n : ℕ) (hn : n ∣ 4 * N) (a : (ZMod (period N))ˣ) (j : ZMod (period N))
    (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
      kernelCoeff N b (POS.Unit.unitAct N a (firstFamily N n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z =
    (cfun b v : ℂ) * ∑' w : Fin 3 → ℤ, Hn N b v z n (xj N a j w) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  have hQ : ∀ w, quadForm (cosetPt N (POS.Unit.unitAct N a (firstFamily N n j)) w) = 1 / (n : ℝ) ^ 2 ↔
      quadForm (Wn N n (xj N a j w)) = 1 := by
    intro w
    rw [cosetPt_unit_ff n hn, quadForm_smul]
    constructor
    · intro h; field_simp at h; linarith
    · intro h; rw [h]; field_simp
  have hk : ∀ w, kerTerm b ((n : ℝ) ^ 2 * v) z ((1 / (n : ℝ)) • Wn N n (xj N a j w)) =
      (if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1) * kerTerm b v z (Wn N n (xj N a j w)) := by
    intro w
    cases b
    · simp only [kerTerm, delta_smul, Bool.false_eq_true, if_false, one_mul]
      congr 2
      field_simp
    · simp only [kerTerm, delta_smul, if_true]
      push_cast
      field_simp
  rw [kernelCoeff_eq_kerTerm]
  have hinner : (∑' w : Fin 3 → ℤ, if quadForm (cosetPt N (POS.Unit.unitAct N a (firstFamily N n j)) w) =
      1 / (n : ℝ) ^ 2 then kerTerm b ((n : ℝ) ^ 2 * v) z
        (cosetPt N (POS.Unit.unitAct N a (firstFamily N n j)) w) else 0) =
      (if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1) * ∑' w : Fin 3 → ℤ, Hn N b v z n (xj N a j w) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun w => ?_
    simp only [Hn]
    by_cases h : quadForm (Wn N n (xj N a j w)) = 1
    · rw [if_pos ((hQ w).2 h), if_pos h, cosetPt_unit_ff n hn, hk]
    · rw [if_neg (fun h' => h ((hQ w).1 h')), if_neg h, mul_zero]
  rw [hinner]
  have hscal : (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
      (((if b then ((n : ℝ) ^ 2 * v) ^ (3 / 2 : ℝ) else Real.sqrt ((n : ℝ) ^ 2 * v)) *
        Real.exp (-2 * Real.pi * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * v)) : ℝ) : ℂ) *
      (if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1) = (cfun b v : ℂ) := by
    have this : -2 * Real.pi * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * v) = -2 * Real.pi * v := by field_simp
    cases b
    · simp only [xiExp, cfun, Bool.false_eq_true, if_false, mul_one]
      rw [Real.rpow_neg_one, Real.sqrt_mul (by positivity), Real.sqrt_sq hnR.le, this]
      push_cast
      field_simp
    · simp only [xiExp, oddExp, cfun, if_true]
      rw [rpow_two_div _ hnR _ hv, this]
      rw [show ((n : ℝ) ^ (-2 : ℝ)) = ((n : ℝ) ^ 2)⁻¹ by
        rw [Real.rpow_neg hnR.le]; norm_cast]
      push_cast
      field_simp
  rw [← hscal]
  ring

@[simp] theorem xj_zero (a : (ZMod (period N))ˣ) (j : ZMod (period N)) (w : Fin 3 → ℤ) : xj N a j w 0 = w 0 := rfl
@[simp] theorem xj_one (a : (ZMod (period N))ˣ) (j : ZMod (period N)) (w : Fin 3 → ℤ) :
    xj N a j w 1 = (((a : ZMod (period N)) * j).val : ℤ) + 4 * N * w 1 := rfl
@[simp] theorem xj_two (a : (ZMod (period N))ˣ) (j : ZMod (period N)) (w : Fin 3 → ℤ) : xj N a j w 2 = w 2 := rfl

theorem four_N_ne : (4 * N : ℤ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero (by norm_num) (NeZero.ne N)

theorem xj_injective (a : (ZMod (period N))ˣ) (j : ZMod (period N)) : Function.Injective (xj N a j) := by
  intro w w' hw
  have h0 := congrFun hw 0
  have h1 := congrFun hw 1
  have h2 := congrFun hw 2
  simp only [xj_zero, xj_one, xj_two] at h0 h1 h2
  funext i
  fin_cases i
  · exact h0
  · exact mul_left_cancel₀ (four_N_ne (N := N)) (add_left_cancel h1)
  · exact h2

theorem range_xj (a : (ZMod (period N))ˣ) (j : ZMod (period N)) :
    Set.range (xj N a j) = {x | ((x 1 : ℤ) : ZMod (period N)) = (a : ZMod (period N)) * j} := by
  have hp : ((period N : ℕ) : ℤ) = 4 * N := by simp [period]
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    simp only [Set.mem_setOf_eq, xj_one]
    have h4 : ((4 * N : ℤ) : ZMod (period N)) = 0 := by
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (4 * N : ℤ) (period N)).2 ⟨1, by rw [hp]; ring⟩
    push_cast at h4 ⊢
    rw [h4]
    simp
  · intro hx
    simp only [Set.mem_setOf_eq] at hx
    have hd : ((period N : ℕ) : ℤ) ∣ x 1 - (((a : ZMod (period N)) * j).val : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx]
      rw [ZMod.natCast_zmod_val]
      ring
    rw [hp] at hd
    obtain ⟨m, hm⟩ := hd
    refine ⟨![x 0, m, x 2], ?_⟩
    funext i
    fin_cases i
    · rfl
    · have h1 : (![x 0, m, x 2] : Fin 3 → ℤ) 1 = m := rfl
      show xj N a j ![x 0, m, x 2] 1 = x 1
      rw [xj_one, h1]
      linarith
    · rfl

theorem summable_of_xj (f : (Fin 3 → ℤ) → ℂ) (h : ∀ j : ZMod (period N), Summable fun w => f (xj N 1 j w)) :
    Summable f := by
  have hF : ∀ j : ZMod (period N), Summable ((Set.range (xj N 1 j)).indicator f) := by
    intro j
    refine ((xj_injective 1 j).summable_iff (f := (Set.range (xj N 1 j)).indicator f) ?_).1 ?_
    · intro x hx
      exact Set.indicator_of_notMem hx f
    · refine (h j).congr fun w => ?_
      simp [Set.indicator_of_mem (Set.mem_range_self w)]
  have hmem : ∀ (x : Fin 3 → ℤ) (j : ZMod (period N)),
      x ∈ Set.range (xj N 1 j) ↔ ((x 1 : ℤ) : ZMod (period N)) = j := by
    intro x j
    rw [range_xj]
    exact ⟨fun h => by simpa using h, fun h => by simpa using h⟩
  have hpt : ∀ x : Fin 3 → ℤ, ∑ j : ZMod (period N), (Set.range (xj N 1 j)).indicator f x = f x := by
    intro x
    rw [Finset.sum_eq_single ((x 1 : ℤ) : ZMod (period N))]
    · exact Set.indicator_of_mem ((hmem _ _).2 rfl) f
    · intro j _ hj
      exact Set.indicator_of_notMem (fun h => hj ((hmem x j).1 h).symm) f
    · intro h
      exact absurd (Finset.mem_univ _) h
  exact (summable_sum (s := Finset.univ) fun j _ => hF j).congr hpt

theorem kerTerm_scale (b : Bool) (n : ℕ) (hn : 0 < n) (v : ℝ) (z : ℍ) (W : Fin 3 → ℝ) :
    kerTerm b ((n : ℝ) ^ 2 * v) z ((1 / (n : ℝ)) • W) =
      (if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1) * kerTerm b v z W := by
  have hnne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  cases b
  · simp only [kerTerm, delta_smul, Bool.false_eq_true, if_false, one_mul]
    congr 2
    field_simp
  · simp only [kerTerm, delta_smul, if_true]
    have e1 : (-Real.pi * ((n : ℝ) ^ 2 * v) * (1 / (n : ℝ) * delta z W) ^ 2) = -Real.pi * v * delta z W ^ 2 := by
      field_simp
    rw [e1]
    push_cast
    ring

theorem summable_Hn (n : ℕ) (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    Summable (Hn N b v z n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnne : (n : ℝ) ≠ 0 := hnR.ne'
  refine summable_of_xj (N := N) _ fun j => ?_
  set s := POS.Unit.unitAct N 1 (firstFamily N n j) with hs
  have hv' : 0 < (n : ℝ) ^ 2 * v := by positivity
  have hτ : (UpperHalfPlane.ofComplex (⟨0, (n : ℝ) ^ 2 * v⟩ : ℂ)).im = (n : ℝ) ^ 2 * v := by
    have : 0 < (⟨0, (n : ℝ) ^ 2 * v⟩ : ℂ).im := hv'
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos this]
    rfl
  have hsum := summable_ampl N b s z (UpperHalfPlane.ofComplex (⟨0, (n : ℝ) ^ 2 * v⟩ : ℂ))
  rw [hτ] at hsum
  have hc : 0 < Real.exp (-2 * Real.pi * v) / n := by positivity
  refine Summable.of_norm_bounded (hsum.div_const (Real.exp (-2 * Real.pi * v) / n)) fun w => ?_
  rw [le_div_iff₀ hc]
  by_cases hQ : quadForm (Wn N n (xj N 1 j w)) = 1
  · have hQ' : quadForm (cosetPt N s w) = 1 / (n : ℝ) ^ 2 := by
      rw [hs, cosetPt_unit_ff n hn, quadForm_smul, hQ]; field_simp
    have h1 := exp_ampl N b s z (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) w hQ'
    have hexp : -2 * Real.pi * (1 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * v) = -2 * Real.pi * v := by field_simp
    rw [hexp, hs, cosetPt_unit_ff n hn, kerTerm_scale b n (Nat.pos_of_ne_zero hn0)] at h1
    simp only [Hn, if_pos hQ]
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have : (1 / (n : ℝ)) ≤ ‖if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1‖ := by
      cases b
      · simp
        rw [inv_le_one₀ hnR]
        exact_mod_cast Nat.pos_of_ne_zero hn0
      · simp
    calc _ = ‖kerTerm b v z (Wn N n (xj N 1 j w))‖ * Real.exp (-2 * Real.pi * v) * (1 / n) := by
          field_simp
      _ ≤ ‖kerTerm b v z (Wn N n (xj N 1 j w))‖ * Real.exp (-2 * Real.pi * v) *
          ‖if b then ((1 / (n : ℝ) : ℝ) : ℂ) else 1‖ := by gcongr
      _ = _ := by ring
  · simp only [Hn, if_neg hQ, norm_zero, zero_mul]
    positivity

theorem sum_j_tsum (a : (ZMod (period N))ˣ) (f : ZMod (period N) → ℂ) (Φ : (Fin 3 → ℤ) → ℂ)
    (hΦ : Summable Φ) :
    ∑ j : ZMod (period N), f j * ∑' w : Fin 3 → ℤ, Φ (xj N a j w) =
      ∑' x : Fin 3 → ℤ, f (((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N))) * Φ x := by
  have step1 : ∀ j : ZMod (period N), ∑' w : Fin 3 → ℤ, Φ (xj N a j w) =
      ∑' x : Fin 3 → ℤ, (Set.range (xj N a j)).indicator Φ x := by
    intro j
    rw [← (xj_injective a j).tsum_eq (f := (Set.range (xj N a j)).indicator Φ)]
    · exact tsum_congr fun w => (Set.indicator_of_mem (Set.mem_range_self w) Φ).symm
    · intro x hx
      by_contra hr
      exact hx (Set.indicator_of_notMem hr Φ)
  simp_rw [step1]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun j _ => ((hΦ.indicator _).mul_left (f j))]
  refine tsum_congr fun x => ?_
  have hmem : ∀ j : ZMod (period N), x ∈ Set.range (xj N a j) ↔
      j = ((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N)) := by
    intro j
    rw [range_xj]
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h; rw [h, ← mul_assoc]; simp
    · intro h; rw [h, ← mul_assoc]; simp
  rw [Finset.sum_eq_single (((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N)))]
  · rw [Set.indicator_of_mem ((hmem _).2 rfl)]
  · intro j _ hj
    rw [Set.indicator_of_notMem (fun h => hj ((hmem j).1 h)), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem phase_eq (n : ℕ) (a : (ZMod (period N))ˣ) (x : Fin 3 → ℤ) :
    e (-((n : ℝ) * ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N))).val : ℝ) /
        (4 * (N : ℝ)))) =
      e (-((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)).val : ℝ) * (((n * x 1 : ℚ) / (4 * N) : ℚ) : ℝ))) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hp : ((period N : ℕ) : ℤ) = 4 * N := by simp [period]
  set J : ℤ := ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N))).val : ℤ) with hJ
  set A : ℤ := ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N))).val : ℤ) with hA
  have hd : ((period N : ℕ) : ℤ) ∣ J - A * x 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [hJ, hA]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [hp] at hd
  obtain ⟨m, hm⟩ := hd
  apply TernaryThetaCosetTranslation.e_eq_of_integral_sub
  refine ⟨-(n * m), ?_⟩
  have hJ'' : ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N)) * ((x 1 : ℤ) : ZMod (period N))).val : ℝ) =
      ((((a⁻¹ : (ZMod (period N))ˣ) : ZMod (period N))).val : ℝ) * (x 1 : ℝ) + 4 * N * m := by
    exact_mod_cast (by linarith : J = A * x 1 + 4 * N * m)
  rw [hJ'']
  push_cast
  field_simp
  ring

end PartA

theorem unitHom_apply (N : ℕ) [NeZero N] (a : (ZMod (period N))ˣ) (r : Residues (width N) (period N)) :
    unitHom N a r = POS.Unit.unitAct N a r := rfl

theorem thetaPhi_unit (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) (a : (ZMod (period (q * q)))ˣ) :
    thetaPhi q b v z (unitHom (q * q) a) = (cfun b v : ℂ) * ∑ n ∈ (4 * (q * q)).divisors, ∑' x : Fin 3 → ℤ,
      e (-((n : ℝ) * ((((a⁻¹ : (ZMod (period (q * q)))ˣ) : ZMod (period (q * q))) *
        ((x 1 : ℤ) : ZMod (period (q * q)))).val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        Hn (q * q) b v z n x := by
  unfold thetaPhi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ∣ 4 * (q * q) := (Nat.mem_divisors.1 hn).1
  rw [Finset.mul_sum]
  have h1 : ∀ j : ZMod (period (q * q)), (((n : ℝ) ^ (xiExp b) : ℝ) : ℂ) *
      (e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        kernelCoeff (q * q) b (unitHom (q * q) a (firstFamily (q * q) n j)) (1 / (n : ℝ) ^ 2) ((n : ℝ) ^ 2 * v) z) =
      (cfun b v : ℂ) * (e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        ∑' w : Fin 3 → ℤ, Hn (q * q) b v z n (xj (q * q) a j w)) := by
    intro j
    have key := kernelCoeff_ff n hn' a j b v hv z
    rw [unitHom_apply]
    linear_combination (e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ))))) * key
  simp_rw [h1]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_j_tsum a (fun j => e (-((n : ℝ) * (j.val : ℝ) / (4 * ((q * q : ℕ) : ℝ))))) (Hn (q * q) b v z n)
    (summable_Hn n hn' b v hv z)

/-- (a)+(b) of `thetaU_eq_avg`: the unit average of the lattice sums, after the rescale `V = W/n`, is
`c(v) Σ_n Σ_{W ∈ 𝒮_n} R(W_B/2) Gauss(W)`. -/
theorem unit_avg_lattice (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    (Fintype.card (ZMod (period (q * q)))ˣ : ℂ)⁻¹ *
      ∑ a : (ZMod (period (q * q)))ˣ, thetaPhi q b v z (unitHom (q * q) a) =
    (cfun b v : ℂ) * ∑ n ∈ (4 * (q * q)).divisors, ∑' x : Fin 3 → ℤ,
      Rn (q * q) n x * Hn (q * q) b v z n x := by
  simp_rw [thetaPhi_unit b v hv z]
  rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' : n ∣ 4 * (q * q) := (Nat.mem_divisors.1 hn).1
  have hsum : ∀ a : (ZMod (period (q * q)))ˣ, Summable fun x : Fin 3 → ℤ =>
      e (-((n : ℝ) * ((((a⁻¹ : (ZMod (period (q * q)))ˣ) : ZMod (period (q * q))) *
        ((x 1 : ℤ) : ZMod (period (q * q)))).val : ℝ) / (4 * ((q * q : ℕ) : ℝ)))) *
        Hn (q * q) b v z n x := by
    intro a
    refine Summable.of_norm_bounded (summable_Hn n hn' b v hv z).norm fun x => ?_
    rw [norm_mul, TernaryThetaFrequency.norm_e, one_mul]
  rw [← Summable.tsum_finsetSum fun a _ => hsum a, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  simp_rw [phase_eq n _ x]
  unfold Rn ramanujanAvg
  congr 1
  exact Fintype.sum_equiv (Equiv.inv _) _ _ (fun a => rfl)

section PartB

/-- The rational matrix of an element of `SL₂(ℤ)`. -/
def Hq (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℚ :=
  (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℚ)

theorem Hq_mul (g h : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Hq (g * h) = Hq g * Hq h := by
  unfold Hq
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  exact (Int.castRingHom ℚ).mapMatrix.map_mul _ _

theorem Hq_one : Hq 1 = 1 := by
  unfold Hq
  simp only [Matrix.SpecialLinearGroup.coe_one]
  exact (Int.castRingHom ℚ).mapMatrix.map_one

theorem Hq_inv_mul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Hq g⁻¹ * Hq g = 1 := by
  rw [← Hq_mul, inv_mul_cancel, Hq_one]

theorem Hq_mul_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Hq g * Hq g⁻¹ = 1 := by
  rw [← Hq_mul, mul_inv_cancel, Hq_one]

theorem conjVec_def (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (W : Fin 3 → ℚ) :
    conjVec γ W = ![(Hq γ * vecMat W * Hq γ⁻¹) 0 0, (Hq γ * vecMat W * Hq γ⁻¹) 0 1,
      (Hq γ * vecMat W * Hq γ⁻¹) 1 0] := rfl

theorem vecMat_conjVec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (W : Fin 3 → ℚ) :
    vecMat (conjVec γ W) = Hq γ * vecMat W * Hq γ⁻¹ := by
  have htr : (Hq γ * vecMat W * Hq γ⁻¹).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Hq_inv_mul, Matrix.one_mul]
    simp [Matrix.trace_fin_two, vecMat]
  rw [conjVec_def]
  generalize Hq γ * vecMat W * Hq γ⁻¹ = P at htr ⊢
  rw [Matrix.trace_fin_two] at htr
  have h11 : P 1 1 = -P 0 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMat, h11]

/-- Uniqueness of the data `(h, t)` in `W = h Y_t h⁻¹`: the transition matrix `h₂⁻¹ h₁` is `±T^m`. -/
theorem conjVec_eq_imp (h₁ h₂ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t₁ t₂ : ℚ)
    (heq : conjVec h₁ (Yvec t₁) = conjVec h₂ (Yvec t₂)) :
    (∃ m : ℤ, t₁ - t₂ = m) ∧ (t₁ = t₂ → h₁ = h₂ ∨ h₁ = -h₂) := by
  have hM := congrArg vecMat heq
  rw [vecMat_conjVec, vecMat_conjVec] at hM
  set k : Matrix.SpecialLinearGroup (Fin 2) ℤ := h₂⁻¹ * h₁ with hk
  have e1 : Hq h₂⁻¹ * (Hq h₁ * vecMat (Yvec t₁) * Hq h₁⁻¹) * Hq h₁ = Hq h₂⁻¹ * Hq h₁ * vecMat (Yvec t₁) := by
    simp only [Matrix.mul_assoc]; rw [Hq_inv_mul, Matrix.mul_one]
  have e2 : Hq h₂⁻¹ * (Hq h₂ * vecMat (Yvec t₂) * Hq h₂⁻¹) * Hq h₁ = vecMat (Yvec t₂) * (Hq h₂⁻¹ * Hq h₁) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Hq h₂⁻¹) (Hq h₂), Hq_inv_mul, Matrix.one_mul]
  have hkM : Hq k * vecMat (Yvec t₁) = vecMat (Yvec t₂) * Hq k := by
    rw [hk, Hq_mul, ← e1, ← e2, hM]
  have hdet : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe k
    rwa [Matrix.det_fin_two] at this
  have c10 := congrFun (congrFun hkM 1) 0
  have c01 := congrFun (congrFun hkM 0) 1
  simp [Hq, vecMat, Yvec, Matrix.mul_apply, Fin.sum_univ_two] at c10 c01
  have hr : k 1 0 = 0 := by
    have : (k 1 0 : ℚ) = 0 := by linarith
    exact_mod_cast this
  rw [hr] at hdet
  have hp : k 0 0 * k 1 1 = 1 := by linarith
  have hpp : k 0 0 = k 1 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
    · rw [h] at hp ⊢; omega
    · rw [h] at hp ⊢; omega
  have hpq : ((k 0 0 : ℤ) : ℚ) = ((k 1 1 : ℤ) : ℚ) := by exact_mod_cast hpp
  have hq : ((k 0 1 : ℤ) : ℚ) = ((k 0 0 : ℤ) : ℚ) * (t₁ - t₂) := by
    linear_combination (-1 / 2 : ℚ) * c01 + t₂ * hpq
  have hsq : ((k 0 0 : ℤ) : ℚ) ^ 2 = 1 := by
    have : ((k 0 0 : ℤ) : ℚ) * ((k 1 1 : ℤ) : ℚ) = 1 := by exact_mod_cast hp
    rw [← hpq] at this; linarith
  refine ⟨⟨k 0 0 * k 0 1, ?_⟩, fun ht => ?_⟩
  · push_cast
    rw [hq]
    linear_combination (-(t₁ - t₂)) * hsq
  · have hk01 : k 0 1 = 0 := by
      have : ((k 0 1 : ℤ) : ℚ) = 0 := by rw [hq, ht]; ring
      exact_mod_cast this
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hp with h | h
    · left
      have hk1 : k = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, ← hpp, hk01, hr]
      rw [hk] at hk1
      exact (inv_mul_eq_one.1 hk1).symm
    · right
      have hk1 : k = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h, ← hpp, hk01, hr]
      rw [hk] at hk1
      have := inv_mul_eq_iff_eq_mul.1 hk1
      rw [this]; simp

theorem conjVec_neg_Yvec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℚ) :
    conjVec (-γ) (Yvec t) = conjVec γ (Yvec t) := by
  obtain ⟨a0, a1, a2⟩ := conjVec_Yvec γ t
  obtain ⟨b0, b1, b2⟩ := conjVec_Yvec (-γ) t
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg] at b0 b1 b2
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, b0, a0]; ring
  · simp only [Fin.mk_one, b1, a1]; ring
  · simp only [Fin.reduceFinMk, b2, a2]; ring

/-- Right multiplication by `T^m` shifts the cusp: `γ T^m Y_b (γ T^m)⁻¹ = γ Y_{b−m} γ⁻¹`. -/
def Tpow (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem conjVec_Tpow (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : ℤ) (b : ℚ) :
    conjVec (γ * Tpow m) (Yvec b) = conjVec γ (Yvec (b - m)) := by
  obtain ⟨a0, a1, a2⟩ := conjVec_Yvec (γ * Tpow m) b
  obtain ⟨b0, b1, b2⟩ := conjVec_Yvec γ (b - m)
  have e : ∀ i j, ((γ * Tpow m : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) i 0 * (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 0 j +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) i 1 * (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 1 j := by
    intro i j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [e] at a0 a1 a2
  have t00 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
  have t01 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = m := rfl
  have t10 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  have t11 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := rfl
  simp only [t00, t01, t10, t11] at a0 a1 a2
  funext i
  fin_cases i
  · simp only [Fin.zero_eta, a0, b0]; push_cast; ring
  · simp only [Fin.mk_one, a1, b1]; push_cast; ring
  · simp only [Fin.reduceFinMk, a2, b2]; push_cast; ring

theorem delta_conjVec_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℚ) (z : ℍ) :
    delta z (fun i => (((conjVec g⁻¹ (Yvec t)) i : ℚ) : ℝ)) =
      -2 * ((g • z).re + (t : ℝ)) / (g • z).im := by
  obtain ⟨him, hre⟩ := sl_smul_re_im g z
  have hy := z.im_pos
  have hn : ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) ≠ 0 := by
    have := (g • z).im_pos
    rw [him] at this
    intro h
    rw [h, div_zero] at this
    exact lt_irrefl _ this
  obtain ⟨h0, h1, h2⟩ := conjVec_Yvec g⁻¹ t
  have hdet : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe g
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hinv : ∀ i j, (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) i j =
      (Matrix.adjugate (g : Matrix (Fin 2) (Fin 2) ℤ)) i j := fun i j => rfl
  simp only [hinv, Matrix.adjugate_fin_two] at h0 h1 h2
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at h0 h1 h2
  have g0 := congrArg (fun r : ℚ => (r : ℝ)) h0
  have g1 := congrArg (fun r : ℚ => (r : ℝ)) h1
  have g2 := congrArg (fun r : ℚ => (r : ℝ)) h2
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_neg] at g0 g1 g2
  have hδ : delta z (fun i => (((conjVec g⁻¹ (Yvec t)) i : ℚ) : ℝ)) =
      -2 * (((g 0 0 * g 1 0 : ℝ) * (z.re ^ 2 + z.im ^ 2) + (g 0 0 * g 1 1 + g 0 1 * g 1 0 : ℝ) * z.re
        + g 0 1 * g 1 1) + t * ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2)) / z.im := by
    simp only [delta, g0, g1, g2, Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
    congr 1
    push_cast
    linear_combination (2 * z.re) * hdet
  rw [hδ, him, hre]
  generalize ((g 1 0 * z.re + g 1 1 : ℝ) ^ 2 + (g 1 0 * z.im : ℝ) ^ 2) = D at hn ⊢
  field_simp

theorem kerTerm_conj (b : Bool) (v : ℝ) (z : ℍ) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℚ) :
    kerTerm b v z (fun i => (((conjVec g⁻¹ (Yvec t)) i : ℚ) : ℝ)) = gj b v (t : ℝ) (g • z) := by
  have hy := (g • z).im_pos.ne'
  have hδ := delta_conjVec_inv g t z
  cases b
  · simp only [kerTerm, gj, gjW, one_mul, hδ]
    congr 2
    field_simp
    ring
  · simp only [kerTerm, gj, gjW, hδ]
    rw [← Complex.ofReal_mul]
    congr 1
    have e1 : -Real.pi * v * (-2 * ((g • z).re + (t : ℝ)) / (g • z).im) ^ 2 =
        -4 * Real.pi * v * (((g • z).re + (t : ℝ)) / (g • z).im) ^ 2 := by
      field_simp
      ring
    rw [e1]
    congr 1
    ring

/-- Decomposition of a summable sum over a countable set into sums over injectively parametrised
disjoint pieces covering the support. -/
theorem tsum_decomp {β ι : Type} (G : β → ℂ) (hG : Summable G) (s : Finset ι) (X : ι → Type)
    (Θ : ∀ i, X i → β) (hinj : ∀ i, Function.Injective (Θ i))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, Θ i x ≠ Θ j y)
    (hcov : ∀ b, G b ≠ 0 → ∃ i ∈ s, ∃ x, Θ i x = b) :
    ∑' b, G b = ∑ i ∈ s, ∑' x, G (Θ i x) := by
  have step : ∀ i, ∑' x, G (Θ i x) = ∑' b, (Set.range (Θ i)).indicator G b := by
    intro i
    rw [← (hinj i).tsum_eq (f := (Set.range (Θ i)).indicator G)]
    · exact tsum_congr fun x => (Set.indicator_of_mem (Set.mem_range_self x) G).symm
    · intro b hb
      by_contra hr
      exact hb (Set.indicator_of_notMem hr G)
  simp_rw [step]
  rw [← Summable.tsum_finsetSum fun i _ => hG.indicator _]
  refine tsum_congr fun b => ?_
  by_cases hb : G b = 0
  · rw [hb]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    by_cases h : b ∈ Set.range (Θ i)
    · rw [Set.indicator_of_mem h, hb]
    · rw [Set.indicator_of_notMem h]
  · obtain ⟨i₀, hi₀, x₀, hx₀⟩ := hcov b hb
    rw [Finset.sum_eq_single i₀]
    · exact (Set.indicator_of_mem (Set.mem_range.2 ⟨x₀, hx₀⟩) G).symm
    · intro j hj hne
      rw [Set.indicator_of_notMem]
      rintro ⟨y, hy⟩
      exact hdisj j hj i₀ hi₀ hne y x₀ (hy.trans hx₀.symm)
    · intro h; exact absurd hi₀ h

/-- The rational vector `W_n(x)` of `𝒮_n`. -/
def Wq (N n : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℚ :=
  ![1 + 2 * N * n * (x 0 : ℚ), n * (x 1 : ℚ) / (2 * N), 2 * N * n * (x 2 : ℚ)]

theorem Wq_cast (N n : ℕ) (x : Fin 3 → ℤ) : (fun i => ((Wq N n x i : ℚ) : ℝ)) = Wn N n x := by
  funext i
  fin_cases i <;> simp [Wq, Wn]

theorem Wq_injective (N n : ℕ) [NeZero N] (hn : n ≠ 0) : Function.Injective (Wq N n) := by
  intro x y h
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [Wq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  funext i
  fin_cases i
  · have : (x 0 : ℚ) = y 0 :=
      mul_left_cancel₀ (by positivity : (2 * N * n : ℚ) ≠ 0) (add_left_cancel h0)
    exact_mod_cast this
  · have : (x 1 : ℚ) = y 1 := by
      field_simp at h1
      exact h1
    exact_mod_cast this
  · have : (x 2 : ℚ) = y 2 := mul_left_cancel₀ (by positivity : (2 * N * n : ℚ) ≠ 0) h2
    exact_mod_cast this

theorem inS_Wq_iff (N n : ℕ) [NeZero N] (x : Fin 3 → ℤ) : InS N n (Wq N n x) ↔ quadForm (Wn N n x) = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  constructor
  · rintro ⟨-, -, -, hQ⟩
    have := congrArg (fun r : ℚ => (r : ℝ)) hQ
    simp only [Wq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    simp only [quadForm, Wn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast at this
    linarith
  · intro hQ
    refine ⟨⟨x 0, ?_⟩, ⟨x 1, ?_⟩, ⟨x 2, ?_⟩, ?_⟩
    · simp [Wq]
    · simp [Wq]
    · simp [Wq]
    · have : ((((Wq N n x 0) ^ 2 + Wq N n x 1 * Wq N n x 2 : ℚ)) : ℝ) = 1 := by
        simp only [quadForm, Wn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons] at hQ
        simp only [Wq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons]
        push_cast
        linarith
      exact_mod_cast this

theorem exists_Wq (N n : ℕ) [NeZero N] (W : Fin 3 → ℚ) (h : InS N n W) : ∃ x, Wq N n x = W := by
  obtain ⟨⟨k, hk⟩, ⟨l, hl⟩, ⟨c, hc⟩, -⟩ := h
  refine ⟨![k, l, c], ?_⟩
  funext i
  fin_cases i
  · simp [Wq, hk]
  · simp [Wq, hl]
  · simp [Wq, hc]

theorem norm_ramanujanAvg_le (N : ℕ) [NeZero N] (b : ℚ) : ‖ramanujanAvg N b‖ ≤ 1 := by
  unfold ramanujanAvg
  have hc : (0 : ℝ) < Fintype.card (ZMod (period N))ˣ := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have : ‖∑ a : (ZMod (period N))ˣ, e (-(((a : ZMod (period N)).val : ℝ) * (b : ℝ)))‖ ≤
      Fintype.card (ZMod (period N))ˣ := by
    refine (norm_sum_le _ _).trans ?_
    simp [TernaryThetaFrequency.norm_e]
  calc _ ≤ (Fintype.card (ZMod (period N))ˣ : ℝ)⁻¹ * Fintype.card (ZMod (period N))ˣ := by gcongr
    _ = 1 := inv_mul_cancel₀ hc.ne'

/-- The function on `ℚ³` whose sum over `𝒮_n` is the lattice sum. -/
def Gq (N n : ℕ) [NeZero N] (b : Bool) (v : ℝ) (z : ℍ) (W : Fin 3 → ℚ) : ℂ :=
  if InS N n W then ramanujanAvg N (W 1 / 2) * kerTerm b v z (fun i => (W i : ℝ)) else 0

theorem Gq_Wq (N n : ℕ) [NeZero N] (b : Bool) (v : ℝ) (z : ℍ) (x : Fin 3 → ℤ) :
    Gq N n b v z (Wq N n x) = Rn N n x * Hn N b v z n x := by
  unfold Gq Rn Hn
  by_cases h : quadForm (Wn N n x) = 1
  · rw [if_pos ((inS_Wq_iff N n x).2 h), if_pos h, Wq_cast]
    congr 2
    have : Wq N n x 1 = n * x 1 / (2 * N) := rfl
    rw [this]
    push_cast
    ring
  · rw [if_neg (fun h' => h ((inS_Wq_iff N n x).1 h')), if_neg h, mul_zero]

theorem Gq_support (N n : ℕ) [NeZero N] (b : Bool) (v : ℝ) (z : ℍ) (W : Fin 3 → ℚ) (h : Gq N n b v z W ≠ 0) :
    ∃ x, Wq N n x = W := by
  unfold Gq at h
  by_cases hI : InS N n W
  · exact exists_Wq N n W hI
  · rw [if_neg hI] at h; exact absurd rfl h

theorem summable_Gq (N n : ℕ) [NeZero N] (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    Summable (Gq N n b v z) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have h1 : Summable (Gq N n b v z ∘ Wq N n) := by
    simp only [Function.comp_def, Gq_Wq]
    refine Summable.of_norm_bounded (summable_Hn n hn b v hv z).norm fun x => ?_
    rw [norm_mul]
    calc _ ≤ 1 * ‖Hn N b v z n x‖ := by
          gcongr
          exact norm_ramanujanAvg_le N _
      _ = _ := one_mul _
  refine ((Wq_injective N n hn0).summable_iff (f := Gq N n b v z) ?_).1 h1
  intro W hW
  by_contra h
  exact hW (Set.mem_range.2 (Gq_support N n b v z W h))

theorem tsum_Gq (N n : ℕ) [NeZero N] (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (z : ℍ) :
    ∑' x : Fin 3 → ℤ, Rn N n x * Hn N b v z n x = ∑' W, Gq N n b v z W := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  rw [← (Wq_injective N n hn0).tsum_eq (f := Gq N n b v z)]
  · exact tsum_congr fun x => (Gq_Wq N n b v z x).symm
  · intro W hW
    exact Set.mem_range.2 (Gq_support N n b v z W hW)

theorem gamma0_mono_sl {N m : ℕ} (h : N ∣ m) :
    CongruenceSubgroup.Gamma0 m ≤ CongruenceSubgroup.Gamma0 N := by
  intro A hA
  rw [CongruenceSubgroup.Gamma0_mem] at hA ⊢
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((Int.natCast_dvd_natCast.mpr h).trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hA))

theorem exists_lift (m : ℕ) : ∃ ψ : effectiveGamma0 m → Matrix.SpecialLinearGroup (Fin 2) ℤ,
    ∀ g, ψ g ∈ CongruenceSubgroup.Gamma0 m ∧ effectiveProjection (ψ g) = g.val := by
  choose ψ hψ using fun g : effectiveGamma0 m => Subgroup.mem_map.mp g.2
  exact ⟨ψ, hψ⟩

theorem coprime_isCoprime {u d : ℕ} (h : Nat.Coprime u d) : IsCoprime (((u : ℤ) : ℤ)) (d : ℤ) :=
  Nat.isCoprime_iff_coprime.2 h

theorem Gq_orbit (N n : ℕ) [NeZero N] (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (z : ℍ) (d u : ℕ)
    (hd : d ∈ (4 * N / n).divisors) (hu : u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d))
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 (N * n * d)) :
    InS N n (conjVec γ⁻¹ (Yvec ((u : ℚ) / d))) ∧
      Gq N n b v z (conjVec γ⁻¹ (Yvec ((u : ℚ) / d))) =
        ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ) *
          gj b v ((u : ℝ) / d) (γ • z) := by
  obtain ⟨hd', hd4⟩ := Nat.mem_divisors.1 hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd' (Nat.pos_of_ne_zero (fun h => hd4 (by simp [h])))
  have hud : IsCoprime ((u : ℤ)) (d : ℤ) := coprime_isCoprime (Finset.mem_filter.1 hu).2
  have hγ' : γ⁻¹ ∈ CongruenceSubgroup.Gamma0 (N * n * d) := inv_mem hγ
  have hN : γ⁻¹ ∈ CongruenceSubgroup.Gamma0 N :=
    gamma0_mono_sl ⟨n * d, by ring⟩ hγ'
  have hq : ((u : ℤ) : ℚ) / d = (u : ℚ) / d := by simp
  have hI : InS N n (conjVec γ⁻¹ (Yvec ((u : ℚ) / d))) := by
    rw [← hq]
    exact (conj_mem_iff N n hn γ⁻¹ hN (u : ℤ) d hd0 hud).2 ⟨hγ', hd'⟩
  refine ⟨hI, ?_⟩
  unfold Gq
  rw [if_pos hI]
  have hR := conj_ramanujan N n hn γ⁻¹ (u : ℤ) d hd0 hγ' hud hd'
  rw [hq] at hR
  rw [hR]
  have hk := kerTerm_conj b v z γ ((u : ℚ) / d)
  rw [hk]
  push_cast
  ring

theorem Tpow_mem (N : ℕ) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (hγ : γ ∈ CongruenceSubgroup.Gamma0 N) (m : ℤ) :
    γ * Tpow m ∈ CongruenceSubgroup.Gamma0 N := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ ⊢
  have e : ((γ * Tpow m : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 +
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have t00 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := rfl
  have t10 : (Tpow m : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := rfl
  have : ((γ * Tpow m : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = γ 1 0 := by
    rw [e, t00, t10]; ring
  rw [this]
  exact hγ

theorem Gq_cover (N n : ℕ) [NeZero N] (hn : n ∣ 4 * N) (W : Fin 3 → ℚ) (hW : InS N n W) :
    ∃ d ∈ (4 * N / n).divisors, ∃ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
      ∃ γ ∈ CongruenceSubgroup.Gamma0 (N * n * d), conjVec γ⁻¹ (Yvec ((u : ℚ) / d)) = W := by
  obtain ⟨γ, hγ, b₀, hb⟩ := plusEnd_conj N n hn W hW
  set d : ℕ := b₀.den with hd
  have hd0 : 0 < d := b₀.den_pos
  set u₀ : ℤ := b₀.num with hu₀
  have hcop : IsCoprime u₀ (d : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by simpa [Int.gcd] using b₀.reduced)
  set m : ℤ := u₀ / (d : ℤ) with hm
  set r : ℤ := u₀ % (d : ℤ) with hr
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd0
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hdZ.ne'
  have hrd : r < d := Int.emod_lt_of_pos _ hdZ
  have hu₀r : u₀ = r + d * m := (Int.emod_add_mul_ediv u₀ d).symm
  have hb0 : b₀ = (r : ℚ) / d + m := by
    have : b₀ = (u₀ : ℚ) / d := (Rat.num_div_den b₀).symm
    rw [this, hu₀r]
    push_cast
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
  have hrc : IsCoprime r (d : ℤ) := by
    have : r = u₀ + d * (-m) := by rw [hu₀r]; ring
    rw [this]
    exact IsCoprime.add_mul_left_left hcop _
  set γ₁ := γ * Tpow (-m) with hγ₁
  have hγ₁N : γ₁ ∈ CongruenceSubgroup.Gamma0 N := Tpow_mem N γ hγ _
  have hW1 : conjVec γ₁ (Yvec ((r : ℚ) / d)) = W := by
    rw [hγ₁, conjVec_Tpow, ← hb]
    congr 2
    rw [hb0]; push_cast; ring
  have hIn : InS N n (conjVec γ₁ (Yvec ((r : ℚ) / d))) := by rw [hW1]; exact hW
  obtain ⟨hγ₁', hd'⟩ := (conj_mem_iff N n hn γ₁ hγ₁N r d hd0 hrc).1 hIn
  have h4 : 0 < 4 * N / n := Nat.div_pos (Nat.le_of_dvd (by have := NeZero.pos N; omega) hn)
    (Nat.pos_of_ne_zero (fun h => by simp [h] at hn; exact NeZero.ne N hn))
  refine ⟨d, Nat.mem_divisors.2 ⟨hd', h4.ne'⟩, r.toNat, ?_, γ₁⁻¹, inv_mem hγ₁', ?_⟩
  · have hrt : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    exact Nat.isCoprime_iff_coprime.1 (by rw [hrt]; exact hrc)
  · rw [inv_inv]
    have hrt : (((r.toNat : ℕ) : ℚ)) = (r : ℚ) := by
      have : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
      exact_mod_cast this
    rw [hrt]
    exact hW1

theorem conjVec_Yvec_of_proj_eq (h h' : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℚ)
    (hp : effectiveProjection h = effectiveProjection h') : conjVec h (Yvec t) = conjVec h' (Yvec t) := by
  have : effectiveProjection (h * h'⁻¹) = 1 := by rw [map_mul, map_inv, hp, mul_inv_cancel]
  rcases (effectiveProjection_eq_one_iff _).1 this with h1 | h1
  · rw [mul_inv_eq_one] at h1; rw [h1]
  · have : h = -h' := by
      rw [mul_inv_eq_iff_eq_mul] at h1
      rw [h1]; simp
    rw [this, conjVec_neg_Yvec]

theorem proj_eq_of_conjVec_eq (h h' : Matrix.SpecialLinearGroup (Fin 2) ℤ) (t : ℚ)
    (heq : conjVec h (Yvec t) = conjVec h' (Yvec t)) : effectiveProjection h = effectiveProjection h' := by
  rcases (conjVec_eq_imp h h' t t heq).2 rfl with h1 | h1
  · rw [h1]
  · rw [h1, effectiveProjection_neg]

theorem unit_t_eq {d u d' u' : ℕ} (hu : u < d) (hu' : u' < d') (hc : Nat.Coprime u d) (hc' : Nat.Coprime u' d')
    (hd : 0 < d) (hd' : 0 < d') (m : ℤ) (hm : (u : ℚ) / d - (u' : ℚ) / d' = m) : d = d' ∧ u = u' := by
  have h1 : (u : ℚ) / d < 1 := by rw [div_lt_one (by exact_mod_cast hd)]; exact_mod_cast hu
  have h1' : (u' : ℚ) / d' < 1 := by rw [div_lt_one (by exact_mod_cast hd')]; exact_mod_cast hu'
  have h0 : (0 : ℚ) ≤ (u : ℚ) / d := by positivity
  have h0' : (0 : ℚ) ≤ (u' : ℚ) / d' := by positivity
  have hm0 : m = 0 := by
    have a : (m : ℚ) < 1 := by linarith
    have b : (-1 : ℚ) < m := by linarith
    have a' : m < 1 := by exact_mod_cast a
    have b' : -1 < m := by exact_mod_cast b
    omega
  rw [hm0] at hm
  simp only [Int.cast_zero] at hm
  have hq : (u : ℚ) * d' = u' * d := by
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have : (d' : ℚ) ≠ 0 := by exact_mod_cast hd'.ne'
    field_simp at hm
    linarith
  have hn : u * d' = u' * d := by exact_mod_cast hq
  have e1 : d ∣ d' := hc.symm.dvd_of_dvd_mul_left ⟨u', by rw [mul_comm u' d] at hn; exact hn⟩
  have e2 : d' ∣ d := hc'.symm.dvd_of_dvd_mul_left ⟨u, by rw [mul_comm u d'] at hn; exact hn.symm⟩
  have hdd : d = d' := Nat.dvd_antisymm e1 e2
  refine ⟨hdd, ?_⟩
  subst hdd
  exact Nat.eq_of_mul_eq_mul_right hd hn

end PartB

/-! ### Orbit parametrisation of `𝒮_n` (R7 §3.2–3.3) -/

section OrbitParam

open scoped MatrixGroups

variable {N : ℕ} [NeZero N]

/-- The rational vector `W_n(x)` of the lattice `𝒮_n`. -/
def orbWq (N n : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℚ :=
  ![1 + 2 * N * n * (x 0 : ℚ), n * (x 1 : ℚ) / (2 * N), 2 * N * n * (x 2 : ℚ)]

theorem Wn_eq_cast (n : ℕ) (x : Fin 3 → ℤ) : Wn N n x = fun i => ((orbWq N n x i : ℚ) : ℝ) := by
  funext i
  fin_cases i <;> simp [Wn, orbWq]

theorem orbWq_injective (n : ℕ) (hn : n ∣ 4 * N) : Function.Injective (orbWq N n) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
    exact NeZero.ne N hn
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
  intro x y h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [orbWq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h0 h1 h2
  funext i
  fin_cases i
  · have : (x 0 : ℚ) = y 0 := by
      have := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero) hN) hn') (by linarith : 2 * (N : ℚ) * n * x 0 = 2 * N * n * y 0)
      exact this
    exact_mod_cast this
  · have : (x 1 : ℚ) = y 1 := by
      field_simp at h1
      exact h1
    exact_mod_cast this
  · have : (x 2 : ℚ) = y 2 := by
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (two_ne_zero) hN) hn') (by linarith : 2 * (N : ℚ) * n * x 2 = 2 * N * n * y 2)
    exact_mod_cast this

theorem exists_x_of_InS (n : ℕ) (W : Fin 3 → ℚ) (hW : InS N n W) : ∃ x, orbWq N n x = W := by
  obtain ⟨⟨k0, h0⟩, ⟨k1, h1⟩, ⟨k2, h2⟩, -⟩ := hW
  refine ⟨![k0, k1, k2], ?_⟩
  funext i
  fin_cases i <;> simp [orbWq, h0, h1, h2]

theorem quadForm_cast_of_InS (n : ℕ) (W : Fin 3 → ℚ) (hW : InS N n W) :
    quadForm (fun i => ((W i : ℚ) : ℝ)) = 1 := by
  have := hW.2.2.2
  simp only [quadForm]
  exact_mod_cast this

theorem InS_Wq_of_quadForm (n : ℕ) (x : Fin 3 → ℤ) (h : quadForm (Wn N n x) = 1) : InS N n (orbWq N n x) := by
  refine ⟨⟨x 0, by simp [orbWq]⟩, ⟨x 1, by simp [orbWq]⟩, ⟨x 2, by simp [orbWq]⟩, ?_⟩
  rw [Wn_eq_cast] at h
  simp only [quadForm] at h
  exact_mod_cast h

theorem norm_Rn_le (n : ℕ) (x : Fin 3 → ℤ) : ‖Rn N n x‖ ≤ 1 := by
  unfold Rn ramanujanAvg
  have hpos : (0 : ℝ) < Fintype.card (ZMod (period N))ˣ := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have : ‖∑ a : (ZMod (period N))ˣ, TernaryThetaCosetTranslation.e
      (-(((a : ZMod (period N)).val : ℝ) * (((n * x 1 : ℚ) / (4 * N) : ℚ) : ℝ)))‖ ≤
      Fintype.card (ZMod (period N))ˣ :=
    (norm_sum_le _ _).trans (by simp [TernaryThetaFrequency.norm_e])
  rw [inv_mul_le_iff₀ hpos]
  simpa using this

theorem summable_RnHn (n : ℕ) (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    Summable fun x => Rn N n x * Hn N b v z n x := by
  refine Summable.of_norm_bounded (summable_Hn n hn b v hv z).norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_Rn_le n x)

/-- A chosen lift to `SL₂(ℤ)` of an element of `Γ₀(m)/±`. -/
def lift0 (m : ℕ) (γ : effectiveGamma0 m) : SL(2, ℤ) := (Subgroup.mem_map.mp γ.2).choose

theorem lift0_mem (m : ℕ) (γ : effectiveGamma0 m) : lift0 m γ ∈ CongruenceSubgroup.Gamma0 m :=
  (Subgroup.mem_map.mp γ.2).choose_spec.1

theorem lift0_proj (m : ℕ) (γ : effectiveGamma0 m) : effectiveProjection (lift0 m γ) = γ.val :=
  (Subgroup.mem_map.mp γ.2).choose_spec.2

theorem lift0_smul (m : ℕ) (γ : effectiveGamma0 m) (w : ℍ) : γ • w = lift0 m γ • w := by
  rw [Subgroup.smul_def, ← lift0_proj m γ, effectiveProjection_smul]

/-- The finite index set of pairs `(d, u)`, `d ∣ 4N/n`, `0 ≤ u < d`, `(u,d) = 1`. -/
def Pset (N n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (4 * N / n).divisors.sigma fun d => (Finset.range d).filter (fun u => Nat.Coprime u d)

theorem Pset_spec {n : ℕ} (p : Pset N n) :
    0 < p.1.1 ∧ p.1.1 ∣ 4 * N / n ∧ p.1.2 < p.1.1 ∧ Nat.Coprime p.1.2 p.1.1 := by
  have := p.2
  simp only [Pset, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range] at this
  exact ⟨Nat.pos_of_dvd_of_pos this.1.1 (Nat.pos_of_ne_zero this.1.2), this.1.1, this.2.1, this.2.2⟩

/-- The index type of the parametrisation: `(d, u, γ)` with `γ ∈ Γ₀(N n d)/±`. -/
abbrev OrbIdx (N n : ℕ) := Σ p : Pset N n, effectiveGamma0 (N * n * p.1.1)

/-- The conjugating matrix `γ⁻¹` of the parametrisation `W = γ⁻¹ Y_{u/d} γ`. -/
def gOf {n : ℕ} (i : OrbIdx N n) : SL(2, ℤ) := (lift0 _ i.2)⁻¹

def tOf {n : ℕ} (i : OrbIdx N n) : ℚ := (i.1.1.2 : ℚ) / i.1.1.1

def Wfam {n : ℕ} (i : OrbIdx N n) : Fin 3 → ℚ := conjVec (gOf i) (Yvec (tOf i))

theorem gOf_mem {n : ℕ} (i : OrbIdx N n) : gOf i ∈ CongruenceSubgroup.Gamma0 (N * n * i.1.1.1) :=
  inv_mem (lift0_mem _ _)

theorem Wfam_InS {n : ℕ} (hn : n ∣ 4 * N) (i : OrbIdx N n) : InS N n (Wfam i) := by
  obtain ⟨hd, hdn, -, hcop⟩ := Pset_spec i.1
  have hIC : IsCoprime ((i.1.1.2 : ℕ) : ℤ) ((i.1.1.1 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have := (conj_mem_iff N n hn (gOf i) (gamma0_mono ⟨n * i.1.1.1, by ring⟩ (gOf_mem i))
    (i.1.1.2 : ℤ) i.1.1.1 hd hIC).2 ⟨gOf_mem i, hdn⟩
  simpa [Wfam, tOf] using this

/-- The lattice point `x` with `W_n(x) = Wfam i`. -/
def orbPhi {n : ℕ} (hn : n ∣ 4 * N) (i : OrbIdx N n) : Fin 3 → ℤ :=
  (exists_x_of_InS n _ (Wfam_InS hn i)).choose

theorem orbWq_Phi {n : ℕ} (hn : n ∣ 4 * N) (i : OrbIdx N n) : orbWq N n (orbPhi hn i) = Wfam i :=
  (exists_x_of_InS n _ (Wfam_InS hn i)).choose_spec

theorem orbPhi_injective {n : ℕ} (hn : n ∣ 4 * N) : Function.Injective (orbPhi (N := N) (n := n) hn) := by
  rintro ⟨⟨⟨d, u⟩, hp⟩, γ⟩ ⟨⟨⟨d', u'⟩, hp'⟩, γ'⟩ h
  have hW : Wfam (⟨⟨⟨d, u⟩, hp⟩, γ⟩ : OrbIdx N n) = Wfam ⟨⟨⟨d', u'⟩, hp'⟩, γ'⟩ := by
    rw [← orbWq_Phi hn, ← orbWq_Phi hn ⟨⟨⟨d', u'⟩, hp'⟩, γ'⟩, h]
  obtain ⟨k, hk, hk0⟩ := conj_Yvec_inj _ _ _ _ hW
  obtain ⟨hd, -, hud, hcop⟩ := Pset_spec (⟨⟨d, u⟩, hp⟩ : Pset N n)
  obtain ⟨hd', -, hud', hcop'⟩ := Pset_spec (⟨⟨d', u'⟩, hp'⟩ : Pset N n)
  simp only [tOf] at hk hk0
  have hdq : (0 : ℚ) < d := by exact_mod_cast hd
  have hdq' : (0 : ℚ) < d' := by exact_mod_cast hd'
  have h1 : (0 : ℚ) ≤ (u : ℚ) / d := by positivity
  have h2 : (u : ℚ) / d < 1 := by rw [div_lt_one hdq]; exact_mod_cast hud
  have h3 : (0 : ℚ) ≤ (u' : ℚ) / d' := by positivity
  have h4 : (u' : ℚ) / d' < 1 := by rw [div_lt_one hdq']; exact_mod_cast hud'
  have hk1 : (k : ℚ) < 1 := by linarith
  have hk2 : (-1 : ℚ) < k := by linarith
  have hk3 : k < 1 := by exact_mod_cast hk1
  have hk4 : -1 < k := by exact_mod_cast hk2
  have hk5 : k = 0 := by omega
  subst hk5
  simp only [Int.cast_zero, add_zero] at hk
  have hc : (u' : ℚ) * d = u * d' := by
    field_simp at hk
    linarith
  have hcN : u' * d = u * d' := by exact_mod_cast hc
  have e1 : d ∣ d' := (Nat.Coprime.dvd_mul_left hcop.symm).1 ⟨u', by rw [← hcN]; ring⟩
  have e2 : d' ∣ d := (Nat.Coprime.dvd_mul_left hcop'.symm).1 ⟨u, by rw [hcN]; ring⟩
  obtain rfl : d = d' := Nat.dvd_antisymm e1 e2
  obtain rfl : u = u' := by
    have : u' * d = u * d := hcN
    exact (Nat.eq_of_mul_eq_mul_right hd this).symm
  have hγ : γ = γ' := by
    have hp : effectiveProjection (gOf (⟨⟨⟨d, u⟩, hp⟩, γ⟩ : OrbIdx N n)) =
        effectiveProjection (gOf (⟨⟨⟨d, u⟩, hp'⟩, γ'⟩ : OrbIdx N n)) := by
      rcases hk0 rfl with h | h
      · rw [h]
      · rw [h, effectiveProjection_neg]
    simp only [gOf, map_inv, lift0_proj, inv_inj] at hp
    exact Subtype.ext hp
  subst hγ
  rfl

theorem orbPhi_quad {n : ℕ} (hn : n ∣ 4 * N) (i : OrbIdx N n) : quadForm (Wn N n (orbPhi hn i)) = 1 := by
  rw [Wn_eq_cast, orbWq_Phi]
  exact quadForm_cast_of_InS n _ (Wfam_InS hn i)

theorem Rn_Phi {n : ℕ} (hn : n ∣ 4 * N) (i : OrbIdx N n) :
    Rn N n (orbPhi hn i) = ((ArithmeticFunction.moebius i.1.1.1 : ℤ) : ℂ) / (Nat.totient i.1.1.1 : ℂ) := by
  obtain ⟨hd, hdn, -, hcop⟩ := Pset_spec i.1
  have hIC : IsCoprime ((i.1.1.2 : ℕ) : ℤ) ((i.1.1.1 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 hcop
  have h1 := congrFun (orbWq_Phi hn i) 1
  simp [orbWq] at h1
  have hN : (N : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 : ((n : ℚ) * (orbPhi hn i 1 : ℤ)) / (4 * N) = Wfam i 1 / 2 := by
    rw [← h1]; field_simp; ring
  unfold Rn
  rw [h2]
  have := conj_ramanujan N n hn (gOf i) ((i.1.1.2 : ℕ) : ℤ) i.1.1.1 hd (gOf_mem i) hIC hdn
  simpa [Wfam, tOf] using this

theorem Hn_Phi {n : ℕ} (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (z : ℍ) (i : OrbIdx N n) :
    Hn N b v z n (orbPhi hn i) = gj b v ((i.1.1.2 : ℝ) / i.1.1.1) (lift0 _ i.2 • z) := by
  unfold Hn
  rw [if_pos (orbPhi_quad hn i), Wn_eq_cast, orbWq_Phi]
  set w : ℍ := lift0 _ i.2 • z with hw
  set t : ℝ := (i.1.1.2 : ℝ) / i.1.1.1 with ht
  have hδ : delta z (fun j => ((Wfam i j : ℚ) : ℝ)) = -2 * ((w.re + t) / w.im) := by
    have := delta_conjVec (gOf i) (tOf i) z
    simp only [gOf, inv_inv] at this
    unfold Wfam
    rw [show (conjVec (gOf i) (Yvec (tOf i))) = conjVec (lift0 _ i.2)⁻¹ (Yvec (tOf i)) from rfl, this]
    simp only [tOf, hw, ht]
    push_cast
    ring
  have hexp : -Real.pi * v * (-2 * ((w.re + t) / w.im)) ^ 2 = -4 * Real.pi * v * ((w.re + t) / w.im) ^ 2 := by
    ring
  have hodd : -(-2 * ((w.re + t) / w.im)) = 2 * (w.re + t) / w.im := by ring
  cases b
  · simp only [kerTerm, gj, gjW, hδ, hexp, one_mul]
  · simp only [kerTerm, gj, gjW, hδ, hexp, hodd]
    push_cast
    ring

theorem mem_range_Phi {n : ℕ} (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (z : ℍ) (x : Fin 3 → ℤ)
    (hx : Rn N n x * Hn N b v z n x ≠ 0) : x ∈ Set.range (orbPhi hn) := by
  have hq : quadForm (Wn N n x) = 1 := by
    by_contra h
    apply hx
    simp [Hn, h]
  obtain ⟨d, hd, hdn, u, hu, hcop, g, hg, hgW⟩ := exists_orbit_param N n hn _ (InS_Wq_of_quadForm n x hq)
  have h4N : 0 < 4 * N := Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero (NeZero.ne N))
  have hn0 : 0 < n := Nat.pos_of_dvd_of_pos hn h4N
  have hm : 4 * N / n ≠ 0 := (Nat.div_pos (Nat.le_of_dvd h4N hn) hn0).ne'
  have hp : (⟨d, u⟩ : Σ _ : ℕ, ℕ) ∈ Pset N n := by
    simp only [Pset, Finset.mem_sigma, Nat.mem_divisors, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨hdn, hm⟩, hu, hcop⟩
  let γ0 : effectiveGamma0 (N * n * (⟨⟨d, u⟩, hp⟩ : Pset N n).1.1) :=
    ⟨effectiveProjection g⁻¹, Subgroup.mem_map.2 ⟨g⁻¹, inv_mem hg, rfl⟩⟩
  refine ⟨⟨⟨⟨d, u⟩, hp⟩, γ0⟩, orbWq_injective n hn ?_⟩
  rw [orbWq_Phi, ← hgW]
  have h1 : effectiveProjection (lift0 _ γ0 * g) = 1 := by
    rw [map_mul, lift0_proj]
    simp [γ0]
  have hc : conjVec (lift0 _ γ0) (conjVec g (Yvec ((u : ℚ) / d))) = Yvec ((u : ℚ) / d) := by
    rw [← conjVec_mul]
    rcases (effectiveProjection_eq_one_iff _).1 h1 with h | h <;> rw [h]
    · exact conjVec_one _
    · exact conjVec_neg_one _
  unfold Wfam gOf
  have := congrArg (conjVec (lift0 _ γ0)⁻¹) hc
  rw [conjVec_inv_conjVec] at this
  exact this.symm

/-- **Orbit parametrisation (general level).**  See `lattice_orbit_param`. -/
theorem lattice_orbit_param_gen (n : ℕ) (hn : n ∣ 4 * N) (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    ∑' x : Fin 3 → ℤ, Rn N n x * Hn N b v z n x =
      ∑ d ∈ (4 * N / n).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
        ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ) *
          orbitSum (N * n * d) b v ((u : ℝ) / d) z := by
  have hf := summable_RnHn n hn b v hv z
  rw [← (orbPhi_injective hn).tsum_eq (f := fun x => Rn N n x * Hn N b v z n x)
    (fun x hx => mem_range_Phi hn b v z x hx)]
  have hsum : Summable fun i : OrbIdx N n => Rn N n (orbPhi hn i) * Hn N b v z n (orbPhi hn i) :=
    hf.comp_injective (orbPhi_injective hn)
  rw [hsum.tsum_sigma' (fun p => hsum.sigma_factor p)]
  have hfib : ∀ p : Pset N n, ∑' γ : effectiveGamma0 (N * n * p.1.1),
      Rn N n (orbPhi hn ⟨p, γ⟩) * Hn N b v z n (orbPhi hn ⟨p, γ⟩) =
      ((((ArithmeticFunction.moebius p.1.1 : ℤ) : ℚ) / (Nat.totient p.1.1 : ℚ) : ℚ) : ℂ) *
        orbitSum (N * n * p.1.1) b v ((p.1.2 : ℝ) / p.1.1) z := by
    intro p
    unfold orbitSum
    rw [← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [Rn_Phi, Hn_Phi, lift0_smul]
    push_cast
    rfl
  simp_rw [hfib]
  rw [tsum_fintype, Finset.sum_coe_sort (Pset N n)
    (fun q : Σ _ : ℕ, ℕ => ((((ArithmeticFunction.moebius q.1 : ℤ) : ℚ) / (Nat.totient q.1 : ℚ) : ℚ) : ℂ) *
        orbitSum (N * n * q.1) b v ((q.2 : ℝ) / q.1) z), Pset, Finset.sum_sigma']

end OrbitParam

/-- (c) of `thetaU_eq_avg`: orbit parametrisation `W = γ Y_{u/d} γ⁻¹`, `γ ∈ Γ₀(Nnd)/±`, of `𝒮_n`. -/
theorem pos_of_mem_div {a d : ℕ} (hd : d ∈ a.divisors) : 0 < d :=
  Nat.pos_of_dvd_of_pos (Nat.mem_divisors.1 hd).1 (Nat.pos_of_ne_zero (Nat.mem_divisors.1 hd).2)

theorem lattice_orbit_param (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) (n : ℕ) (hn : n ∈ (4 * (q * q)).divisors) :
    ∑' x : Fin 3 → ℤ, Rn (q * q) n x * Hn (q * q) b v z n x =
      ∑ d ∈ (4 * (q * q) / n).divisors, ∑ u ∈ (Finset.range d).filter (fun u => Nat.Coprime u d),
        ((((ArithmeticFunction.moebius d : ℤ) : ℚ) / (Nat.totient d : ℚ) : ℚ) : ℂ) *
          orbitSum (q * q * n * d) b v ((u : ℝ) / d) z :=
  lattice_orbit_param_gen n (Nat.mem_divisors.1 hn).1 b v hv z

/-- **Leaf S3 (thetaPhi_unit_avg).**  The unit average of the lattice sums is the orbit-decomposed kernel `Θ^R`
(R7 §2.1–2.2, §3.3: steps (a)–(c) of `thetaU_eq_avg`). -/
theorem thetaPhi_unit_avg (b : Bool) (v : ℝ) (hv : 0 < v) (z : ℍ) :
    (Fintype.card (ZMod (period (q * q)))ˣ : ℂ)⁻¹ *
      ∑ a : (ZMod (period (q * q)))ˣ, thetaPhi q b v z (unitHom (q * q) a) = thetaR q b v z := by
  rw [unit_avg_lattice b v hv z]
  unfold thetaR
  congr 1
  exact Finset.sum_congr rfl fun n hn => lattice_orbit_param b v hv z n hn

end DirichletWeylBound.POS.Unit.Xi
