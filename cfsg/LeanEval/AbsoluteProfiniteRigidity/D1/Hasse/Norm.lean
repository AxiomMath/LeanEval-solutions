module

public import LeanEval.AbsoluteProfiniteRigidity.D1.CoefficientRings
public import LeanEval.AbsoluteProfiniteRigidity.Eisenstein

/-!
# HAS H6: small representatives in ℤ[ω]

Blueprint node HAS (step H6). Norm `nrm` on `ℤ[ω]`, units, hexagonal rounding, and `exists_small_rep` / `nrm_quot_lt` for the descent. Reference: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and hyperbolic geometry*, Ann. Math. 192 (2020), Example 4.12.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open IsDedekindDomain

/-- The absolute value of the field norm `𝓞 → ℤ`. -/
noncomputable def nrm (x : 𝓞) : ℕ := (Algebra.norm ℤ x).natAbs


open AbsoluteProfiniteRigidity.Submission in
/-- The norm in coordinates. -/
theorem norm_coord (ω : 𝓞) (hω : ω ^ 2 + ω + 1 = 0)
    (hu : ∀ x : 𝓞, ∃! ab : ℤ × ℤ, x = ab.1 + ab.2 * ω) (a b : ℤ) :
    Algebra.norm ℤ ((a : 𝓞) + b * ω) = a ^ 2 - a * b + b ^ 2 := by
  have hli : LinearIndependent ℤ ![(1 : 𝓞), ω] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zsmul_eq_mul,
      mul_one] at hg
    have := (hu 0).unique (y₁ := (g 0, g 1)) (y₂ := (0, 0)) hg.symm (by simp)
    intro i
    fin_cases i
    · simpa using congrArg Prod.fst this
    · simpa using congrArg Prod.snd this
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range ![(1 : 𝓞), ω]) := by
    intro x _
    obtain ⟨⟨a, b⟩, h, _⟩ := hu x
    have h1 : (1 : 𝓞) ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞), ω]) :=
      Submodule.subset_span ⟨0, by simp⟩
    have h2 : ω ∈ Submodule.span ℤ (Set.range ![(1 : 𝓞), ω]) :=
      Submodule.subset_span ⟨1, by simp⟩
    rw [h]
    have := add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h2)
    simpa [zsmul_eq_mul] using this
  let B : Module.Basis (Fin 2) ℤ 𝓞 := Module.Basis.mk hli hsp
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = ω := by simp [B]
  have key : ∀ y : 𝓞, ∀ c d : ℤ, y = (c : 𝓞) + d * ω → B.repr y 0 = c ∧ B.repr y 1 = d := by
    intro y c d h
    have : y = c • B 0 + d • B 1 := by rw [hB0, hB1, h]; simp [zsmul_eq_mul]
    rw [this, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self]
    simp
  rw [Algebra.norm_eq_matrix_det B, Matrix.det_fin_two]
  simp only [Algebra.leftMulMatrix_eq_repr_mul, hB0, hB1]
  have e1 := key (((a : 𝓞) + b * ω) * 1) a b (by ring)
  have e2 := key (((a : 𝓞) + b * ω) * ω) (-b) (a - b) (by
    push_cast; linear_combination (b : 𝓞) * hω)
  rw [e1.1, e1.2, e2.1, e2.2]
  ring

/-- The norm `nrm` is multiplicative. -/
theorem nrm_mul (x y : 𝓞) : nrm (x * y) = nrm x * nrm y := by
  simp [nrm, map_mul, Int.natAbs_mul]

open AbsoluteProfiniteRigidity.Submission in
/-- `𝓞` has an element `ω` with `ω² + ω + 1 = 0` such that every element is uniquely `a + bω` with `a, b ∈ ℤ`. -/
theorem exists_om : ∃ ω : 𝓞, ω ^ 2 + ω + 1 = 0 ∧
    ∀ x : 𝓞, ∃! ab : ℤ × ℤ, x = ab.1 + ab.2 * ω := exists_omega

/-- The norm form `x² - xy + y²` is nonnegative. -/
theorem hf0 (x y : ℤ) : 0 ≤ x ^ 2 - x * y + y ^ 2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-- The norm of `a + bω` is `a² - ab + b²`. -/
theorem nrm_coord (ω : 𝓞) (hω : ω ^ 2 + ω + 1 = 0)
    (hu : ∀ x : 𝓞, ∃! ab : ℤ × ℤ, x = ab.1 + ab.2 * ω) (a b : ℤ) :
    (nrm ((a : 𝓞) + b * ω) : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  rw [nrm, norm_coord ω hω hu, Int.natCast_natAbs, abs_of_nonneg (hf0 a b)]

/-- `(a + bω)` times its conjugate `(a - b) - bω` equals the norm `a² - ab + b²`. -/
theorem conj_mul (ω : 𝓞) (hω : ω ^ 2 + ω + 1 = 0) (a b : ℤ) :
    ((a : 𝓞) + b * ω) * (((a - b : ℤ) : 𝓞) + ((-b : ℤ) : 𝓞) * ω)
      = ((a ^ 2 - a * b + b ^ 2 : ℤ) : 𝓞) := by
  push_cast
  linear_combination (-(b : 𝓞) * b) * hω

/-- An element has norm `1` iff it is a unit. -/
theorem nrm_eq_one_iff (x : 𝓞) : nrm x = 1 ↔ IsUnit x := by
  constructor
  · intro h
    obtain ⟨ω, hω, hu⟩ := exists_om
    obtain ⟨⟨a, b⟩, hx, -⟩ := hu x
    have h1 : a ^ 2 - a * b + b ^ 2 = 1 := by
      rw [← nrm_coord ω hω hu a b]; simp only at hx; rw [← hx, h]; simp
    have := conj_mul ω hω a b
    simp only at hx
    rw [← hx, h1] at this
    exact isUnit_iff_exists_inv.2 ⟨_, by simpa using this⟩
  · intro h
    have : IsUnit (Algebra.norm ℤ x) := h.map (Algebra.norm ℤ)
    rw [nrm]
    exact Int.isUnit_iff_natAbs_eq.1 this

/-- Nonzero elements have positive norm. -/
theorem nrm_pos {x : 𝓞} (hx : x ≠ 0) : 0 < nrm x := by
  rw [nrm, Int.natAbs_pos]
  simpa [Algebra.norm_eq_zero_iff] using hx

/-- A nonzero nonunit has norm at least `3`. -/
theorem three_le_nrm (b : 𝓞) (hb : b ≠ 0) (hnu : ¬ IsUnit b) : 3 ≤ nrm b := by
  have h1 := nrm_pos hb
  have h2 : nrm b ≠ 1 := fun h => hnu ((nrm_eq_one_iff b).1 h)
  have h3 : nrm b ≠ 2 := by
    intro h
    obtain ⟨ω, hω, hu⟩ := exists_om
    obtain ⟨⟨a, c⟩, hx, -⟩ := hu b
    have h4 := nrm_coord ω hω hu a c
    rw [← hx, h] at h4
    have h5 : (2 * a - c) ^ 2 + 3 * c ^ 2 = 8 := by push_cast at h4; nlinarith
    have hc : c ^ 2 ≤ 2 := by nlinarith [sq_nonneg (2 * a - c)]
    have hc' : c ∈ Finset.Icc (-1 : ℤ) 1 := by
      simp only [Finset.mem_Icc]; constructor <;> nlinarith
    have : (2 * a - c) ^ 2 = 8 - 3 * c ^ 2 := by linarith
    have hs : ∀ k : ℤ, k ^ 2 ≠ 5 ∧ k ^ 2 ≠ 8 := by
      intro k
      constructor <;> intro hk <;>
      · have : |k| ≤ 3 := by nlinarith [sq_abs k, abs_nonneg k]
        rw [abs_le] at this
        obtain ⟨l, u⟩ := this
        interval_cases k <;> omega
    simp only [Finset.mem_Icc] at hc'
    obtain ⟨l, u⟩ := hc'
    interval_cases c
    · exact (hs (2 * a + 1)).1 (by nlinarith)
    · exact (hs (2 * a)).2 (by nlinarith)
    · exact (hs (2 * a - 1)).1 (by nlinarith)
  omega

/-- Rounding in the hexagonal lattice. -/
theorem hex_round_core (U V n : ℤ) (hn : 0 < n) (hU : 0 ≤ U) (hV : V ≤ 0) (hU2 : 2 * U ≤ n)
    (hV2 : -n ≤ 2 * V) :
    ∃ s t : ℤ, 3 * ((U - n * s) ^ 2 - (U - n * s) * (V - n * t) + (V - n * t) ^ 2) ≤ n ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon 0 0
  have h1 := hcon 1 0
  have h2 := hcon 0 (-1)
  nlinarith

/-- Hexagonal rounding: `(U, V)` can be translated by `n·(s, t)` so that the norm form value is at most `n²/3`. -/
theorem hex_round (U V n : ℤ) (hn : 0 < n) (hU1 : -n ≤ 2 * U) (hU2 : 2 * U ≤ n)
    (hV1 : -n ≤ 2 * V) (hV2 : 2 * V ≤ n) :
    ∃ s t : ℤ, 3 * ((U - n * s) ^ 2 - (U - n * s) * (V - n * t) + (V - n * t) ^ 2) ≤ n ^ 2 := by
  rcases le_total 0 U with hU | hU <;> rcases le_total 0 V with hV | hV
  · exact ⟨0, 0, by nlinarith⟩
  · exact hex_round_core U V n hn hU hV hU2 hV1
  · obtain ⟨s, t, h⟩ := hex_round_core (-U) (-V) n hn (by linarith) (by linarith) (by linarith) (by linarith)
    exact ⟨-s, -t, by nlinarith [h]⟩
  · exact ⟨0, 0, by nlinarith⟩

/-- Small representatives: for `b ≠ 0`, each `x` is congruent mod `b` to some `x₀` with `3 N(x₀) ≤ N(b)`. -/
theorem exists_small_rep (b x : 𝓞) (hb : b ≠ 0) : ∃ x₀ : 𝓞, b ∣ x - x₀ ∧ 3 * nrm x₀ ≤ nrm b := by
  obtain ⟨ω, hω, hu⟩ := exists_om
  obtain ⟨⟨p, q⟩, hbx, -⟩ := hu b
  simp only at hbx
  set n : ℤ := p ^ 2 - p * q + q ^ 2 with hn
  have hnb : (nrm b : ℤ) = n := by
    have := nrm_coord ω hω hu p q
    rwa [← hbx] at this
  have hn0 : 0 < n := by have := nrm_pos hb; omega
  set cb : 𝓞 := ((p - q : ℤ) : 𝓞) + ((-q : ℤ) : 𝓞) * ω with hcb
  have hbcb : b * cb = (n : 𝓞) := by rw [hbx]; exact conj_mul ω hω p q
  have hncb : (nrm cb : ℤ) = n := by
    have := nrm_coord ω hω hu (p - q) (-q)
    rw [hcb, this, hn]; ring
  obtain ⟨⟨u, v⟩, hw, -⟩ := hu (x * cb)
  simp only at hw
  have hround : ∀ u : ℤ, ∃ s : ℤ, -n ≤ 2 * (u - n * s) ∧ 2 * (u - n * s) ≤ n := by
    intro u
    refine ⟨(2 * u + n) / (2 * n), ?_⟩
    have h1 := Int.mul_ediv_add_emod (2 * u + n) (2 * n)
    have h2 := Int.emod_nonneg (2 * u + n) (by omega : 2 * n ≠ 0)
    have h3 := Int.emod_lt_of_pos (2 * u + n) (by omega : 0 < 2 * n)
    generalize (2 * u + n) / (2 * n) = s at *
    generalize (2 * u + n) % (2 * n) = r at *
    constructor <;> nlinarith
  obtain ⟨s, hs1, hs2⟩ := hround u
  obtain ⟨t, ht1, ht2⟩ := hround v
  obtain ⟨s', t', h3⟩ := hex_round (u - n * s) (v - n * t) n hn0 hs1 hs2 ht1 ht2
  set S : ℤ := s + s'
  set T : ℤ := t + t'
  have hS : u - n * s - n * s' = u - n * S := by simp only [S]; ring
  have hT : v - n * t - n * t' = v - n * T := by simp only [T]; ring
  rw [hS, hT] at h3
  refine ⟨x - ((S : 𝓞) + (T : 𝓞) * ω) * b, ⟨(S : 𝓞) + (T : 𝓞) * ω, by ring⟩, ?_⟩
  have hx0 : (x - ((S : 𝓞) + (T : 𝓞) * ω) * b) * cb
      = ((u - n * S : ℤ) : 𝓞) + ((v - n * T : ℤ) : 𝓞) * ω := by
    have : (x - ((S : 𝓞) + (T : 𝓞) * ω) * b) * cb
        = x * cb - ((S : 𝓞) + (T : 𝓞) * ω) * (b * cb) := by ring
    rw [this, hbcb, hw]; push_cast; ring
  have hm := nrm_mul (x - ((S : 𝓞) + (T : 𝓞) * ω) * b) cb
  rw [hx0] at hm
  have hm' := congrArg (fun k : ℕ => (k : ℤ)) hm
  simp only [Nat.cast_mul] at hm'
  rw [nrm_coord ω hω hu, hncb] at hm'
  have key : 3 * (nrm (x - ((S : 𝓞) + (T : 𝓞) * ω) * b) : ℤ) * n ≤ (nrm b : ℤ) * n := by
    rw [hnb]; nlinarith
  have := le_of_mul_le_mul_right key hn0
  exact_mod_cast this

/-- Descent step: if `b t = x₀² - a` with `N(a) ≤ N(b)` and `3 N(x₀) ≤ N(b)`, then `N(t) < N(b)`. -/
theorem nrm_quot_lt (a b x₀ t : 𝓞) (hb : b ≠ 0) (hnu : ¬ IsUnit b) (ha : nrm a ≤ nrm b)
    (hx : 3 * nrm x₀ ≤ nrm b) (ht : b * t = x₀ ^ 2 - a) : nrm t < nrm b := by
  obtain ⟨ω, hω, hu⟩ := exists_om
  have hm3 := three_le_nrm b hb hnu
  obtain ⟨⟨p, q⟩, hy, -⟩ := hu (x₀ ^ 2)
  obtain ⟨⟨r, s⟩, hz, -⟩ := hu a
  simp only at hy hz
  have hd : x₀ ^ 2 - a = ((p - r : ℤ) : 𝓞) + ((q - s : ℤ) : 𝓞) * ω := by
    rw [hy, hz]; push_cast; ring
  have hNy : (nrm (x₀ ^ 2) : ℤ) = p ^ 2 - p * q + q ^ 2 := by
    have := nrm_coord ω hω hu p q; rwa [← hy] at this
  have hNz : (nrm a : ℤ) = r ^ 2 - r * s + s ^ 2 := by
    have := nrm_coord ω hω hu r s; rwa [← hz] at this
  have hNd : (nrm (b * t) : ℤ) = (p - r) ^ 2 - (p - r) * (q - s) + (q - s) ^ 2 := by
    rw [ht, hd]; exact nrm_coord ω hω hu _ _
  have hpow : nrm (x₀ ^ 2) = nrm x₀ ^ 2 := by
    rw [pow_two, nrm_mul, pow_two]
  rw [nrm_mul] at hNd
  rw [hpow] at hNy
  obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = (nrm b : ℤ) := ⟨_, rfl⟩
  set A : ℤ := p ^ 2 - p * q + q ^ 2 with hA
  set B : ℤ := r ^ 2 - r * s + s ^ 2 with hB
  set c : ℤ := 2 * p * r - p * s - q * r + 2 * q * s with hc
  have hm3' : (3 : ℤ) ≤ m := by rw [hmdef]; exact_mod_cast hm3
  have hA9 : 9 * A ≤ m ^ 2 := by
    have h1 : (3 * nrm x₀ : ℤ) ≤ m := by rw [hmdef]; exact_mod_cast hx
    have h2 : A = (nrm x₀ : ℤ) ^ 2 := by rw [← hNy]; push_cast; ring
    have h0 : (0 : ℤ) ≤ nrm x₀ := by positivity
    nlinarith
  have hBm : B ≤ m := by rw [← hNz, hmdef]; exact_mod_cast ha
  have hA0 : 0 ≤ A := hf0 p q
  have hB0 : 0 ≤ B := hf0 r s
  have hcs : c ^ 2 ≤ 4 * A * B := by
    have : 4 * A * B - c ^ 2 = 3 * (p * s - q * r) ^ 2 := by simp only [hA, hB, hc]; ring
    nlinarith [sq_nonneg (p * s - q * r)]
  have hexp : m * (nrm t : ℤ) = A + B - c := by
    rw [hmdef]; push_cast at hNd; rw [hNd]; simp only [hA, hB, hc]; ring
  have hD : 0 < m ^ 2 - A - B := by nlinarith
  have h4 : 4 * A * B < (m ^ 2 - A - B) ^ 2 := by
    nlinarith [mul_nonneg hA0 hB0, mul_le_mul hA9 hBm hB0 (by positivity : (0:ℤ) ≤ m ^ 2)]
  have hlt : A + B - c < m ^ 2 := by
    have : c ^ 2 < (m ^ 2 - A - B) ^ 2 := lt_of_le_of_lt hcs h4
    have := abs_lt_of_sq_lt_sq' this hD.le
    linarith [this.1]
  have hfin : m * (nrm t : ℤ) < m * m := by
    rw [hexp, ← sq]; exact hlt
  have := lt_of_mul_lt_mul_left hfin (by omega)
  rw [hmdef] at this; exact_mod_cast this

end AbsoluteProfiniteRigidity.Submission.D1
