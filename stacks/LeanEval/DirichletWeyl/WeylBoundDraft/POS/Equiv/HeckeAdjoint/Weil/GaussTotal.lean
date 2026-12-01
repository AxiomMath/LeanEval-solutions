module

public import LeanEval.DirichletWeyl.WeylBoundDraft.POS.Equiv.HeckeAdjoint.Weil.Words

set_option maxSynthPendingDepth 3

/-!
# Phase leaf L3: the total quadratic Gauss sum over `Residues`

`gauss_total`: `∑ t : Residues (2N) (4N), tPhase t ^ m = 8 N² (1 + i^m)` for `m` prime to `2N`.
The sum factors into the hyperbolic part `∑_{y,z mod 4N} e(m y z/4N) = 4N` and the `x`-part
`∑_{x mod 8N²} e(m x²/16N²) = 2N (1 + i^m)`; see `BLUEPRINT-POS-PHASE.md` §4 (L3).
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.Equiv.Weil
open TernaryThetaRectangularDiscriminant TernaryThetaRectangularVectorTranslation

namespace GaussTotal

/-- `e(k / b)` for an integer `k`. -/
def eb (b : ℕ) (k : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / b)

lemma eb_add (b : ℕ) (k l : ℤ) : eb b (k + l) = eb b k * eb b l := by
  unfold eb; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma eb_eq_one_iff {b : ℕ} (hb : b ≠ 0) (k : ℤ) : eb b k = 1 ↔ (b : ℤ) ∣ k := by
  unfold eb
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (k : ℂ) = b * n := by
      field_simp at hn
      exact hn
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    field_simp

lemma eb_nat_mul (b : ℕ) (k : ℤ) (n : ℕ) : eb b (k * n) = eb b k ^ n := by
  unfold eb; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma eb_mul_self {b : ℕ} (hb : b ≠ 0) (k : ℤ) : eb b (b * k) = 1 :=
  (eb_eq_one_iff hb _).2 (dvd_mul_right _ _)

lemma eb_congr {b : ℕ} (hb : b ≠ 0) {k l : ℤ} (h : (b : ℤ) ∣ k - l) : eb b k = eb b l := by
  have : k = l + (k - l) := by ring
  rw [this, eb_add, (eb_eq_one_iff hb _).2 h, mul_one]

/-- Orthogonality over `c` periods. -/
lemma sum_range_eb {b : ℕ} (hb : b ≠ 0) (c : ℕ) (k : ℤ) :
    ∑ z ∈ Finset.range (c * b), eb b (k * z) =
      if (b : ℤ) ∣ k then ((c * b : ℕ) : ℂ) else 0 := by
  simp_rw [eb_nat_mul]
  split_ifs with h
  · simp [(eb_eq_one_iff hb k).2 h]
  · have h1 : eb b k ≠ 1 := fun h' => h ((eb_eq_one_iff hb k).1 h')
    rw [geom_sum_eq h1, pow_mul', ]
    have : eb b k ^ b = 1 := by
      rw [← eb_nat_mul, mul_comm]
      simpa [mul_comm] using eb_mul_self hb k
    simp [this]

lemma sum_zmod_val (n : ℕ) [NeZero n] (f : ℕ → ℂ) : ∑ x : ZMod n, f x.val = ∑ k ∈ Finset.range n,
    f k := by
  refine Finset.sum_nbij' (fun x => x.val) (fun k => (k : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro x _; simpa using ZMod.val_lt x
  · intro k _; simp
  · intro x _; simp
  · intro k hk; simpa using ZMod.val_cast_of_lt (Finset.mem_range.1 hk)
  · intro x _; rfl

lemma eb_scale {b : ℕ} (c : ℕ) (hc : c ≠ 0) (hb : b ≠ 0) (k : ℤ) : eb (c * b) (c * k) = eb b k := by
  unfold eb
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  congr 1; push_cast; field_simp

lemma eb_four (m : ℤ) : eb 4 m = Complex.I ^ m := by
  unfold eb
  have : (2 * Real.pi * Complex.I * m / (4 : ℕ) : ℂ) = m * (Real.pi / 2 * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

lemma I_zpow_emod (m : ℤ) : Complex.I ^ m = Complex.I ^ (m % 4).toNat := by
  have h0 : 0 ≤ m % 4 := Int.emod_nonneg _ (by norm_num)
  have h1 : ((m % 4).toNat : ℤ) = m % 4 := Int.toNat_of_nonneg h0
  rw [← zpow_natCast, h1]
  conv_lhs => rw [← Int.emod_add_mul_ediv m 4]
  rw [zpow_add₀ Complex.I_ne_zero, zpow_mul]
  have : Complex.I ^ (4 : ℤ) = 1 := by norm_num [Complex.I_pow_four]
  rw [this, one_zpow, mul_one]

lemma sum_range_mul (g : ℕ → ℂ) (a b : ℕ) :
    ∑ k ∈ Finset.range (a * b), g k = ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b,
        g (j + b * i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]; ring_nf

lemma isCoprime_four_mul {m : ℤ} {N : ℕ} (hm : IsCoprime m (2 * N)) : IsCoprime m ((4 *
    N : ℕ) : ℤ) := by
  have h2 : IsCoprime m 2 := hm.of_mul_right_left
  have : ((4 * N : ℕ) : ℤ) = 2 * (2 * N) := by push_cast; ring
  rw [this]; exact h2.mul_right hm

/-- The hyperbolic part. -/
lemma sum_hyp (N : ℕ) [NeZero N] (m : ℤ) (hm : IsCoprime m (2 * N)) :
    ∑ y ∈ Finset.range (4 * N), ∑ z ∈ Finset.range (4 * N), eb (4 * N) (m * y * z) = 4 * N := by
  have hb : 4 * N ≠ 0 := by have := NeZero.ne N; omega
  have hcop := isCoprime_four_mul hm
  have key : ∀ y ∈ Finset.range (4 * N),
      ∑ z ∈ Finset.range (4 * N), eb (4 * N) (m * y * z) = if y = 0 then (4 * N : ℂ) else 0 := by
    intro y hy
    have := sum_range_eb hb 1 (m * y)
    rw [one_mul] at this
    rw [this]
    have hdiv : ((4 * N : ℕ) : ℤ) ∣ m * y ↔ y = 0 := by
      constructor
      · intro h
        have h' : ((4 * N : ℕ) : ℤ) ∣ (y : ℤ) := hcop.symm.dvd_of_dvd_mul_left h
        have hy' := Finset.mem_range.1 hy
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h' (by rw [Int.natAbs_natCast,
                                                                Int.natAbs_natCast]; exact hy')
        exact_mod_cast this
      · rintro rfl; simp
    by_cases hy0 : y = 0
    · simp [hy0]
    · rw [ite_eq_right (mt hdiv.1 hy0), ite_eq_right hy0]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' ]
  simp

/-- The `x`-part, over `[0, 16N²)`. -/
lemma sum_x_full (N : ℕ) [NeZero N] (m : ℤ) (hm : IsCoprime m (2 * N)) :
    ∑ k ∈ Finset.range (16 * N ^ 2), eb (16 * N ^ 2) (m * (k : ℤ) ^ 2) = 4 * N * (1 +
        Complex.I ^ m) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hb2 : 2 * N ≠ 0 := by omega
  have hb16 : 16 * N ^ 2 ≠ 0 := by positivity
  have hsplit : 16 * N ^ 2 = 4 * N * (4 * N) := by ring
  rw [hsplit, sum_range_mul, Finset.sum_comm]
  have key : ∀ u ∈ Finset.range (4 * N),
      ∑ v ∈ Finset.range (4 * N), eb (4 * N * (4 * N)) (m * ((u + 4 * N * v : ℕ) : ℤ) ^ 2) =
        if (u = 0 ∨ u = 2 * N) then 4 * N * eb (4 * N * (4 * N)) (m * (u : ℤ) ^ 2) else 0 := by
    intro u hu
    have hexp : ∀ v : ℕ, eb (4 * N * (4 * N)) (m * ((u + 4 * N * v : ℕ) : ℤ) ^ 2) =
        eb (4 * N * (4 * N)) (m * (u : ℤ) ^ 2) * eb (2 * N) (m * u * v) := by
      intro v
      have h1 : m * ((u + 4 * N * v : ℕ) : ℤ) ^ 2 =
          m * (u : ℤ) ^ 2 + ((8 * N : ℕ) : ℤ) * (m * u * v) + (4 * N * (4 * N) : ℕ) * (m *
              v ^ 2) := by
        push_cast; ring
      rw [h1, eb_add, eb_add, eb_mul_self (by positivity), mul_one]
      have e1 : 4 * N * (4 * N) = 8 * N * (2 * N) := by ring
      rw [e1]
      exact congrArg _ (eb_scale (b := 2 * N) (8 * N) (by omega) hb2 (m * u * v))
    simp_rw [hexp]
    rw [← Finset.mul_sum]
    have h2 := sum_range_eb hb2 2 (m * u)
    have h4 : 2 * (2 * N) = 4 * N := by ring
    rw [h4] at h2
    rw [h2]
    have hcop : IsCoprime m ((2 * N : ℕ) : ℤ) := by simpa using hm
    have hdiv : ((2 * N : ℕ) : ℤ) ∣ m * u ↔ (u = 0 ∨ u = 2 * N) := by
      have hu' := Finset.mem_range.1 hu
      constructor
      · intro h
        obtain ⟨q, hq0⟩ := hcop.symm.dvd_of_dvd_mul_left h
        have hq : (u : ℤ) = 2 * N * q := by exact_mod_cast hq0
        have hNpos : (0 : ℤ) < 2 * N := by have : 0 < N := Nat.pos_of_ne_zero hN; positivity
        have h3 : (u : ℤ) < 4 * N := by exact_mod_cast hu'
        have this : q = 0 ∨ q = 1 := by
          have hq1 : 0 ≤ q := by
            by_contra hneg
            have : q < 0 := not_le.1 hneg
            nlinarith [(Int.natCast_nonneg u)]
          have hq2 : q < 2 := by
            by_contra hge
            have : 2 ≤ q := not_lt.1 hge
            nlinarith
          omega
        rcases this with rfl | rfl
        · left; simpa using hq
        · right; exact_mod_cast (by linarith : (u : ℤ) = 2 * N)
      · rintro (rfl | rfl)
        · simp
        · push_cast; exact dvd_mul_of_dvd_right (dvd_refl _) _
    simp only [hdiv]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl key]
  have hne : (0 : ℕ) ≠ 2 * N := by omega
  rw [Finset.sum_eq_add_of_mem 0 (2 * N) (by simp; omega) (by simp; omega) hne]
  · simp only [true_or, or_true, ite_true]
    rw [← hsplit]
    have e2 : eb (16 * N ^ 2) (m * ((2 * N : ℕ) : ℤ) ^ 2) = Complex.I ^ m := by
      rw [← eb_four]
      have : 16 * N ^ 2 = (4 * N ^ 2) * 4 := by ring
      rw [this]
      have h5 : m * ((2 * N : ℕ) : ℤ) ^ 2 = ((4 * N ^ 2 : ℕ) : ℤ) * m := by push_cast; ring
      rw [h5]
      exact eb_scale (b := 4) (4 * N ^ 2) (by positivity) (by norm_num) m
    have h0 : eb (16 * N ^ 2) (m * ((0 : ℕ) : ℤ) ^ 2) = 1 := by simp [eb]
    rw [e2, h0]
    ring
  · intro c _ hc
    rw [ite_eq_right (by tauto)]

/-- The `x`-part, over `[0, 8N²)`. -/
lemma sum_x (N : ℕ) [NeZero N] (m : ℤ) (hm : IsCoprime m (2 * N)) :
    ∑ k ∈ Finset.range (8 * N ^ 2), eb (16 * N ^ 2) (m * (k : ℤ) ^ 2) = 2 * N * (1 +
        Complex.I ^ m) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hb16 : 16 * N ^ 2 ≠ 0 := by positivity
  have h := sum_x_full N m hm
  have hs : 16 * N ^ 2 = 8 * N ^ 2 + 8 * N ^ 2 := by ring
  have h' := Finset.sum_range_add (fun k : ℕ => eb (16 * N ^ 2) (m * (k : ℤ) ^ 2)) (8 * N ^ 2) (8 *
      N ^ 2)
  rw [← hs, h] at h'
  have hper : ∀ x ∈ Finset.range (8 * N ^ 2), eb (16 * N ^ 2) (m * ((8 * N ^ 2 + x : ℕ) : ℤ) ^ 2) =
      eb (16 * N ^ 2) (m * (x : ℤ) ^ 2) := by
    intro x _
    apply eb_congr hb16
    refine ⟨m * (N ^ 2 * 4 + x), ?_⟩
    push_cast; ring
  rw [Finset.sum_congr rfl hper] at h'
  have h2 : (2 : ℂ) * ∑ k ∈ Finset.range (8 * N ^ 2), eb (16 * N ^ 2) (m * (k : ℤ) ^ 2) =
      2 * (2 * N * (1 + Complex.I ^ m)) := by
    linear_combination -h'
  exact mul_left_cancel₀ two_ne_zero h2

end GaussTotal

open GaussTotal TernaryThetaAffineCoordinates

variable {N : ℕ} [NeZero N]

lemma tPhase_zpow_eq (m : ℤ) (x : ZMod (2 * (width N) ^ 2)) (y z : ZMod (period N)) :
    tPhase (width N) (period N) (x, y, z) ^ m =
      eb (16 * N ^ 2) (m * (x.val : ℤ) ^ 2) * eb (4 * N) (m * y.val * z.val) := by
  have ht : ((x, y, z) : Residues (width N) (period N)) =
      residue (width N) (period N) ![(x.val : ℤ), (y.val : ℤ), (z.val : ℤ)] := by
    simp [residue]
  rw [ht, Heis.tPhase_residue, TernaryThetaCosetTranslation.e, ← Complex.exp_int_mul]
  unfold eb Heis.Qr
  rw [← Complex.exp_add]
  congr 1
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [width, period]
  simp
  field_simp
  ring

/-- **Total quadratic Gauss sum** over the discriminant group `Residues (2N) (4N)`:
`∑ t, tPhase t ^ m = 8 N² (1 + i^m)` for `m` prime to `2N` (L3 of `BLUEPRINT-POS-PHASE.md`). -/
lemma gauss_total (m : ℤ) (hm : IsCoprime m (2 * N)) :
    ∑ t : Residues (width N) (period N), tPhase (width N) (period N) t ^ m =
      8 * (N : ℂ) ^ 2 * (1 + Complex.I ^ (m % 4).toNat) := by
  have hyp : ∑ y : ZMod (period N), ∑ z : ZMod (period N), eb (4 * N) (m * y.val * z.val) = 4 *
      N := by
    have h1 : ∀ y : ZMod (period N), ∑ z : ZMod (period N), eb (4 * N) (m * y.val * z.val) =
        ∑ z ∈ Finset.range (4 * N), eb (4 * N) (m * y.val * z) :=
      fun y => sum_zmod_val (4 * N) (fun z => eb (4 * N) (m * y.val * z))
    simp_rw [h1]
    exact (sum_zmod_val (4 * N) (fun y => ∑ z ∈ Finset.range (4 * N), eb (4 * N) (m * y * z))).trans
      (sum_hyp N m hm)
  have hxx : ∑ x : ZMod (2 * (width N) ^ 2), eb (16 * N ^ 2) (m * (x.val : ℤ) ^ 2) =
      2 * N * (1 + Complex.I ^ m) :=
    (sum_zmod_val (2 * (width N) ^ 2) (fun x => eb (16 * N ^ 2) (m * (x : ℤ) ^ 2))).trans (by
      have e : 2 * (width N) ^ 2 = 8 * N ^ 2 := by simp only [width]; ring
      rw [e]; exact sum_x N m hm)
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, tPhase_zpow_eq]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, hyp, hxx, I_zpow_emod]
  ring

end DirichletWeylBound.POS.Equiv.Weil
