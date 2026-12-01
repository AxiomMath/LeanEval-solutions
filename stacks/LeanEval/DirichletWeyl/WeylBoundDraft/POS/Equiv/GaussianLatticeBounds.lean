module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

set_option maxSynthPendingDepth 3

/-!
# Uniform bounds for Gaussian lattice sums (helpers for `CuspSplit.thetaAbs_far`)

* `gaussInt_le`: `∑_{n∈ℤ} exp(-π a n²) ≤ θ₀ (1 + 1/√a)`.
* `shifted_gauss_le`: the same for an arbitrary shift and step, uniformly in the shift.
* `sep_gauss_le`: Gaussian sums over a `σ`-separated family of reals.
-/

@[expose] public section

noncomputable section
namespace DirichletWeylBound.POS.GaussBounds
open Real Filter

/-- The theta constant `∑_{n∈ℤ} exp(-π n²)`. -/
def θ0 : ℝ := ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2)

theorem summable_gauss_int {b : ℝ} (hb : 0 < b) : Summable fun n : ℤ => Real.exp (-b * (n : ℝ) ^ 2) := by
  have hr : Real.exp (-b) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.2 hb)
  have hg : Summable fun n : ℤ => Real.exp (-b) ^ n.natAbs := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using summable_geometric_of_lt_one (Real.exp_pos _).le hr,
      by simpa using summable_geometric_of_lt_one (Real.exp_pos _).le hr⟩
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hg
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have h1 : (n.natAbs : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h : |n| ≤ n ^ 2 := by
      cases abs_cases n <;> nlinarith
    rw [← Int.cast_natCast, Int.natCast_natAbs]; exact_mod_cast h
  nlinarith

theorem θ0_nonneg : 0 ≤ θ0 := tsum_nonneg fun n => (Real.exp_pos _).le

theorem gaussInt_le {a : ℝ} (ha : 0 < a) :
    ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2) ≤ θ0 * (1 + 1 / Real.sqrt a) := by
  have hπ := Real.pi_pos
  have hs1 : Summable fun n : ℤ => Real.exp (-π * (n : ℝ) ^ 2) := by
    simpa using summable_gauss_int hπ
  have hθ := θ0_nonneg
  rcases le_or_gt 1 a with h | h
  · have : ∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2) ≤ θ0 := by
      refine Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr ?_)
        (by simpa [mul_assoc] using summable_gauss_int (mul_pos hπ ha)) hs1
      nlinarith [sq_nonneg (n : ℝ), mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.2 h), hπ]
    have h2 : 0 ≤ 1 / Real.sqrt a := by positivity
    nlinarith
  · rw [Real.tsum_exp_neg_mul_int_sq ha, ← Real.sqrt_eq_rpow]
    have : ∑' n : ℤ, Real.exp (-π / a * (n : ℝ) ^ 2) ≤ θ0 := by
      refine Summable.tsum_le_tsum (fun n => Real.exp_le_exp.mpr ?_)
        (by simpa [neg_div, ← mul_div_assoc] using summable_gauss_int (div_pos hπ ha)) hs1
      have : π ≤ π / a := by rw [le_div_iff₀ ha]; nlinarith
      have := mul_le_mul_of_nonneg_right this (sq_nonneg (n : ℝ))
      rw [neg_div]; linarith
    have h0 : 0 ≤ 1 / Real.sqrt a := by positivity
    calc 1 / Real.sqrt a * ∑' n : ℤ, Real.exp (-π / a * (n : ℝ) ^ 2) ≤ 1 / Real.sqrt a * θ0 :=
          mul_le_mul_of_nonneg_left this h0
      _ ≤ θ0 * (1 + 1 / Real.sqrt a) := by nlinarith

theorem summable_gauss_step {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    Summable fun n : ℤ => Real.exp (-a * (m * n) ^ 2) := by
  have := summable_gauss_int (mul_pos ha (mul_pos hm hm))
  refine this.congr fun n => ?_
  congr 1; ring

/-- Shifted Gaussian lattice sums are bounded by twice the unshifted one, uniformly in the shift. -/
theorem shifted_gauss_le {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ) :
    Summable (fun n : ℤ => Real.exp (-a * (s + m * n) ^ 2)) ∧
    ∑' n : ℤ, Real.exp (-a * (s + m * n) ^ 2) ≤ 2 * ∑' n : ℤ, Real.exp (-a * (m * n) ^ 2) := by
  set k : ℤ := ⌊s / m⌋ with hk
  set s0 : ℝ := s - m * k with hs0
  have h0 : 0 ≤ s0 := by
    have := Int.floor_le (s / m)
    rw [← hk, le_div_iff₀ hm] at this; linarith
  have h1 : s0 < m := by
    have := Int.lt_floor_add_one (s / m)
    rw [← hk, div_lt_iff₀ hm] at this; linarith
  have e : (fun n : ℤ => Real.exp (-a * (s + m * n) ^ 2)) ∘ (Equiv.subRight k) =
      fun n : ℤ => Real.exp (-a * (s0 + m * n) ^ 2) := by
    funext n; simp only [Function.comp, Equiv.subRight_apply, hs0]; congr 2; push_cast; ring
  have hdom : ∀ n : ℤ, Real.exp (-a * (s0 + m * n) ^ 2) ≤
      Real.exp (-a * (m * n) ^ 2) + Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2) := by
    intro n
    have hp1 := Real.exp_pos (-a * (m * n) ^ 2)
    have hp2 := Real.exp_pos (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2)
    rcases le_or_gt 0 n with hn | hn
    · have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
      have : Real.exp (-a * (s0 + m * n) ^ 2) ≤ Real.exp (-a * (m * n) ^ 2) := by
        apply Real.exp_le_exp.mpr
        have : (m * n) ^ 2 ≤ (s0 + m * n) ^ 2 := by nlinarith [mul_nonneg hm.le hn']
        nlinarith
      linarith
    · have hn' : (n : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : n + 1 ≤ 0)
      have : Real.exp (-a * (s0 + m * n) ^ 2) ≤ Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have : (m * (n + 1)) ^ 2 ≤ (s0 + m * n) ^ 2 := by
          nlinarith [mul_nonneg hm.le (neg_nonneg.2 hn')]
        nlinarith
      linarith
  have hsh : Summable fun n : ℤ => Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr (summable_gauss_step ha hm)
  have hg : Summable fun n : ℤ => Real.exp (-a * (m * n) ^ 2) + Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2) :=
    (summable_gauss_step ha hm).add hsh
  have hsum0 : Summable fun n : ℤ => Real.exp (-a * (s0 + m * n) ^ 2) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hdom hg
  have hsum : Summable (fun n : ℤ => Real.exp (-a * (s + m * n) ^ 2)) := by
    rw [← e] at hsum0; exact (Equiv.subRight k).summable_iff.mp hsum0
  refine ⟨hsum, ?_⟩
  have : ∑' n : ℤ, Real.exp (-a * (s + m * n) ^ 2) = ∑' n : ℤ, Real.exp (-a * (s0 + m * n) ^ 2) := by
    rw [← (Equiv.subRight k).tsum_eq (fun n : ℤ => Real.exp (-a * (s + m * n) ^ 2))]
    exact tsum_congr (congrFun e)
  rw [this]
  calc _ ≤ ∑' n : ℤ, (Real.exp (-a * (m * n) ^ 2) + Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2)) :=
        Summable.tsum_le_tsum hdom hsum0 hg
    _ = _ := by
      rw [Summable.tsum_add (summable_gauss_step ha hm) hsh]
      rw [show (∑' n : ℤ, Real.exp (-a * (m * ((n + 1 : ℤ) : ℝ)) ^ 2)) =
        ∑' n : ℤ, Real.exp (-a * (m * n) ^ 2) from (Equiv.addRight (1 : ℤ)).tsum_eq
          (fun n : ℤ => Real.exp (-a * (m * n) ^ 2))]
      ring

/-- Explicit form: `∑_n exp(-a (s + m n)²) ≤ 2 θ₀ (1 + √(1/ (a m²/π)))`. -/
theorem shifted_gauss_le' {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (s : ℝ) :
    ∑' n : ℤ, Real.exp (-a * (s + m * n) ^ 2) ≤
      2 * θ0 * (1 + 1 / Real.sqrt (a * m ^ 2 / π)) := by
  have h := (shifted_gauss_le ha hm s).2
  have h2 := gaussInt_le (a := a * m ^ 2 / π) (by have := Real.pi_pos; positivity)
  have e : ∀ n : ℤ, Real.exp (-π * (a * m ^ 2 / π) * (n : ℝ) ^ 2) = Real.exp (-a * (m * n) ^ 2) := by
    intro n; congr 1; field_simp
  simp_rw [e] at h2
  linarith

/-! ### Discreteness of the transversal coordinate -/

/-- If `C + ℤ A + ℤ B` avoids `(-δ, δ) \ {0}` and `(A, B) ≠ 0`, then `A, B` are integer multiples of a
common `g > 0`. -/
theorem exists_common_step {A B C δ : ℝ} (hδ : 0 < δ) (hne : A ≠ 0 ∨ B ≠ 0)
    (hd : ∀ n0 n1 : ℤ, C + n0 * A + n1 * B = 0 ∨ δ ≤ |C + n0 * A + n1 * B|) :
    ∃ g : ℝ, 0 < g ∧ ∃ α β : ℤ, A = α * g ∧ B = β * g := by
  set S : AddSubgroup ℝ := AddSubgroup.closure ({A, B} : Set ℝ) with hS
  rcases AddSubgroup.dense_or_isCyclic S with hdense | hcyc
  · exfalso
    have ho : IsOpen {h : ℝ | |C + h| < δ ∧ C + h ≠ 0} :=
      (isOpen_lt (f := fun h : ℝ => |C + h|) (by fun_prop) continuous_const).inter
        (isOpen_ne_fun (f := fun h : ℝ => C + h) (by fun_prop) continuous_const)
    obtain ⟨h, hhS, hh1, hh2⟩ := hdense.exists_mem_open ho ⟨-C + δ / 2, by
      refine ⟨?_, ?_⟩
      · rw [show C + (-C + δ / 2) = δ / 2 by ring, abs_of_pos (by linarith)]; linarith
      · rw [show C + (-C + δ / 2) = δ / 2 by ring]; positivity⟩
    obtain ⟨m, n, hmn⟩ := AddSubgroup.mem_closure_pair.mp hhS
    rcases hd m n with h0 | h0
    · apply hh2; rw [← hmn]; simpa [zsmul_eq_mul, add_assoc] using h0
    · rw [← hmn] at hh1; simp only [zsmul_eq_mul] at hh1
      rw [add_assoc] at h0; linarith [h0, hh1]
  · obtain ⟨g, hg⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top S).mp hcyc
    replace hg : S = AddSubgroup.closure {g} := hg.symm.trans (AddSubgroup.zmultiples_eq_closure g)
    have hA : A ∈ S := AddSubgroup.subset_closure (by simp)
    have hB : B ∈ S := AddSubgroup.subset_closure (by simp)
    rw [hg, AddSubgroup.mem_closure_singleton] at hA hB
    obtain ⟨α, hα⟩ := hA
    obtain ⟨β, hβ⟩ := hB
    simp only [zsmul_eq_mul] at hα hβ
    have hg0 : g ≠ 0 := by
      rintro rfl
      simp at hα hβ
      rcases hne with h | h
      · exact h hα.symm
      · exact h hβ.symm
    refine ⟨|g|, abs_pos.2 hg0, ?_⟩
    rcases abs_cases g with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨α, β, by rw [h1]; linarith, by rw [h1]; linarith⟩
    · exact ⟨-α, -β, by rw [h1]; push_cast; linarith, by rw [h1]; push_cast; linarith⟩

/-- Nonzero integer vectors in the kernel of the transversal form are far apart in the other coordinate. -/
theorem kernel_sep {A0 B0 A2 B2 : ℝ} (hdet : A0 * B2 - A2 * B0 ≠ 0) {κ0 κ1 : ℤ}
    (hκ : κ0 ≠ 0 ∨ κ1 ≠ 0) (hk : κ0 * A2 + κ1 * B2 = 0) :
    |A0 * B2 - A2 * B0| / (|A2| + |B2|) ≤ |κ0 * A0 + κ1 * B0| := by
  set d : ℝ := κ0 * A0 + κ1 * B0 with hd
  have e0 : κ0 * (A0 * B2 - A2 * B0) = B2 * d := by rw [hd]; linear_combination (-B0) * hk
  have e1 : κ1 * (A0 * B2 - A2 * B0) = -A2 * d := by rw [hd]; linear_combination A0 * hk
  have a0 := congrArg abs e0
  have a1 := congrArg abs e1
  rw [abs_mul, abs_mul] at a0 a1
  rw [abs_neg] at a1
  have h1 : (1 : ℝ) ≤ |(κ0 : ℝ)| + |(κ1 : ℝ)| := by
    rcases hκ with h | h
    · have : (1 : ℝ) ≤ |(κ0 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      linarith [abs_nonneg (κ1 : ℝ)]
    · have : (1 : ℝ) ≤ |(κ1 : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
      linarith [abs_nonneg (κ0 : ℝ)]
  have hS : 0 < |A2| + |B2| := by
    by_contra hcon
    have hA : A2 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg A2, abs_nonneg B2])
    have hB : B2 = 0 := abs_eq_zero.1 (by linarith [abs_nonneg A2, abs_nonneg B2])
    apply hdet; rw [hA, hB]; ring
  rw [div_le_iff₀ hS]
  have hdet' : 0 < |A0 * B2 - A2 * B0| := abs_pos.2 hdet
  nlinarith [abs_nonneg d]

/-- **Two-dimensional uniform Gaussian lattice sum.** For an injective affine map
`n ↦ (w₀(n), w₂(n))` of `ℤ²` such that `w₂` avoids `(-δ, δ) \ {0}`, the sum
`∑ exp(-((w₀ - x w₂)² + w₂²))` is bounded uniformly in the shear `x`. -/
theorem lattice2d_bound {A0 B0 C0 A2 B2 C2 δ : ℝ} (hdet : A0 * B2 - A2 * B0 ≠ 0) (hδ : 0 < δ)
    (hd : ∀ n0 n1 : ℤ, C2 + n0 * A2 + n1 * B2 = 0 ∨ δ ≤ |C2 + n0 * A2 + n1 * B2|) :
    ∃ K : ℝ, ∀ x : ℝ, Summable (fun n : ℤ × ℤ => Real.exp (-((C0 + n.1 * A0 + n.2 * B0 -
        x * (C2 + n.1 * A2 + n.2 * B2)) ^ 2 + (C2 + n.1 * A2 + n.2 * B2) ^ 2))) ∧
      ∑' n : ℤ × ℤ, Real.exp (-((C0 + n.1 * A0 + n.2 * B0 -
        x * (C2 + n.1 * A2 + n.2 * B2)) ^ 2 + (C2 + n.1 * A2 + n.2 * B2) ^ 2)) ≤ K := by
  have hne : A2 ≠ 0 ∨ B2 ≠ 0 := by
    by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
  obtain ⟨g, hg, α, β, hA, hB⟩ := exists_common_step hδ hne hd
  set σ : ℝ := |A0 * B2 - A2 * B0| / (|A2| + |B2|) with hσ
  have hS : 0 < |A2| + |B2| := by
    rcases hne with h | h
    · have := abs_pos.2 h; positivity
    · have := abs_pos.2 h; positivity
  have hσpos : 0 < σ := div_pos (abs_pos.2 hdet) hS
  set w0 : ℤ × ℤ → ℝ := fun n => C0 + n.1 * A0 + n.2 * B0 with hw0
  set j : ℤ × ℤ → ℤ := fun n => α * n.1 + β * n.2 with hj
  have hw2 : ∀ n : ℤ × ℤ, C2 + n.1 * A2 + n.2 * B2 = C2 + g * j n := by
    intro n; simp only [hj, hA, hB]; push_cast; ring
  set Ψ : ℤ × ℤ → ℤ × ℤ := fun n => (j n, ⌊w0 n / σ⌋) with hΨ
  have hinj : Function.Injective Ψ := by
    intro n n' h
    simp only [hΨ, Prod.mk.injEq] at h
    obtain ⟨hj1, hf⟩ := h
    have hk : ((n.1 - n'.1 : ℤ) : ℝ) * A2 + ((n.2 - n'.2 : ℤ) : ℝ) * B2 = 0 := by
      have : (j n : ℝ) = j n' := by exact_mod_cast hj1
      simp only [hj] at this
      push_cast at this ⊢
      rw [hA, hB]; linear_combination g * this
    by_contra hne'
    have hκ : (n.1 - n'.1 ≠ 0) ∨ (n.2 - n'.2 ≠ 0) := by
      by_contra hh; push Not at hh
      exact hne' (Prod.ext (by omega) (by omega))
    have hs := kernel_sep hdet hκ hk
    have hdd : |w0 n - w0 n'| < σ := by
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← sub_div, abs_div, abs_of_pos hσpos, div_lt_one hσpos] at this
      exact this
    have : w0 n - w0 n' = ((n.1 - n'.1 : ℤ) : ℝ) * A0 + ((n.2 - n'.2 : ℤ) : ℝ) * B0 := by
      simp only [hw0]; push_cast; ring
    rw [this] at hdd
    exact absurd hs (not_le.2 hdd)
  clear_value Ψ w0 j σ
  -- the dominating function
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℤ × ℤ → ℝ, ∀ x p, Φ x p =
      Real.exp (-(1 / 2) * (-(x * (C2 + g * p.1)) + σ * p.2) ^ 2) *
      Real.exp (-1 * (C2 + g * p.1) ^ 2) := ⟨_, fun _ _ => rfl⟩
  set Kb : ℝ := 2 * θ0 * (1 + 1 / Real.sqrt (1 / 2 * σ ^ 2 / π)) with hKb
  set Ka : ℝ := 2 * θ0 * (1 + 1 / Real.sqrt (1 * g ^ 2 / π)) with hKa
  clear_value Kb Ka
  refine ⟨Real.exp (σ ^ 2) * (Kb * Ka), fun x => ?_⟩
  have hΦnn : ∀ p, 0 ≤ Φ x p := fun p => by rw [hΦ]; positivity
  have hinner : ∀ J : ℤ, Summable (fun k : ℤ => Φ x (J, k)) ∧
      ∑' k : ℤ, Φ x (J, k) ≤ Kb * Real.exp (-1 * (C2 + g * J) ^ 2) := by
    intro J
    obtain ⟨h1, -⟩ := shifted_gauss_le (a := 1 / 2) (m := σ) (by norm_num) hσpos (-(x * (C2 + g * J)))
    have h2 := shifted_gauss_le' (a := 1 / 2) (m := σ) (by norm_num) hσpos (-(x * (C2 + g * J)))
    have hs : Summable (fun k : ℤ => Φ x (J, k)) := by
      simp only [hΦ]; exact h1.mul_right _
    refine ⟨hs, ?_⟩
    simp only [hΦ]
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (h2.trans hKb.ge) (Real.exp_pos _).le
  have hout : Summable (fun J : ℤ => ∑' k : ℤ, Φ x (J, k)) := by
    obtain ⟨h1, -⟩ := shifted_gauss_le (a := 1) (m := g) one_pos hg C2
    refine Summable.of_nonneg_of_le (fun J => tsum_nonneg fun k => hΦnn _) (fun J => (hinner J).2)
      ((h1.mul_left Kb).congr fun J => ?_)
    simp only [one_mul, neg_mul]
  have hΦs : Summable (Φ x) :=
    (summable_prod_of_nonneg hΦnn).2 ⟨fun J => (hinner J).1, hout⟩
  have hΦt : ∑' p, Φ x p ≤ Kb * Ka := by
    rw [hΦs.tsum_prod]
    have h2 := shifted_gauss_le' (a := 1) (m := g) one_pos hg C2
    calc _ ≤ ∑' J : ℤ, Kb * Real.exp (-1 * (C2 + g * J) ^ 2) :=
          Summable.tsum_le_tsum (fun J => (hinner J).2) hout
            ((shifted_gauss_le (a := 1) (m := g) one_pos hg C2).1.mul_left Kb |>.congr fun J => by
              simp only [one_mul, neg_mul])
      _ = Kb * ∑' J : ℤ, Real.exp (-1 * (C2 + g * J) ^ 2) := by rw [tsum_mul_left]
      _ ≤ Kb * Ka := by
        refine mul_le_mul_of_nonneg_left ?_ (by
          have := θ0_nonneg; rw [hKb]; positivity)
        simpa [hKa] using h2
  -- pointwise domination
  have hpt : ∀ n : ℤ × ℤ, Real.exp (-((C0 + n.1 * A0 + n.2 * B0 -
        x * (C2 + n.1 * A2 + n.2 * B2)) ^ 2 + (C2 + n.1 * A2 + n.2 * B2) ^ 2)) ≤
      Real.exp (σ ^ 2) * Φ x (Ψ n) := by
    intro n
    rw [hw2 n]
    set u := w0 n with hu
    set k := ⌊u / σ⌋ with hk
    have hk1 : σ * k ≤ u := by
      have := Int.floor_le (u / σ); rw [← hk, le_div_iff₀ hσpos] at this; linarith
    have hk2 : u < σ * k + σ := by
      have := Int.lt_floor_add_one (u / σ); rw [← hk, div_lt_iff₀ hσpos] at this; linarith
    have hu' : C0 + n.1 * A0 + n.2 * B0 = u := by simp only [hu, hw0]
    rw [hu']
    set c := x * (C2 + g * j n) with hc
    simp only [hΦ, hΨ]
    rw [← hc, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h3 : (σ * k - u) ^ 2 ≤ σ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (σ * k - u - (u - c)), sq_nonneg (C2 + g * j n)]
  have hsum : Summable (fun n : ℤ × ℤ => Real.exp (-((C0 + n.1 * A0 + n.2 * B0 -
        x * (C2 + n.1 * A2 + n.2 * B2)) ^ 2 + (C2 + n.1 * A2 + n.2 * B2) ^ 2))) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hpt
      ((hΦs.comp_injective hinj).mul_left _)
  refine ⟨hsum, ?_⟩
  calc _ ≤ ∑' n : ℤ × ℤ, Real.exp (σ ^ 2) * Φ x (Ψ n) :=
        Summable.tsum_le_tsum hpt hsum ((hΦs.comp_injective hinj).mul_left _)
    _ = Real.exp (σ ^ 2) * ∑' n : ℤ × ℤ, Φ x (Ψ n) := tsum_mul_left
    _ ≤ Real.exp (σ ^ 2) * ∑' p, Φ x p := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        exact tsum_comp_le_tsum_of_inj hΦs hΦnn hinj
    _ ≤ _ := mul_le_mul_of_nonneg_left hΦt (Real.exp_pos _).le

/-- **Three-dimensional version**: the two-dimensional lattice sum times an arbitrary shifted Gaussian
along the third (isotropic) direction. -/
theorem lattice3d_bound {A0 B0 C0 A2 B2 C2 δ m : ℝ} (hdet : A0 * B2 - A2 * B0 ≠ 0) (hδ : 0 < δ)
    (hd : ∀ n0 n1 : ℤ, C2 + n0 * A2 + n1 * B2 = 0 ∨ δ ≤ |C2 + n0 * A2 + n1 * B2|) (hm : 0 < m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (x a : ℝ) (s : ℤ × ℤ → ℝ), 0 < a →
      Summable (fun n : (ℤ × ℤ) × ℤ => Real.exp (-((C0 + n.1.1 * A0 + n.1.2 * B0 -
        x * (C2 + n.1.1 * A2 + n.1.2 * B2)) ^ 2 + (C2 + n.1.1 * A2 + n.1.2 * B2) ^ 2)) *
        Real.exp (-a * (s n.1 + m * n.2) ^ 2)) ∧
      ∑' n : (ℤ × ℤ) × ℤ, Real.exp (-((C0 + n.1.1 * A0 + n.1.2 * B0 -
        x * (C2 + n.1.1 * A2 + n.1.2 * B2)) ^ 2 + (C2 + n.1.1 * A2 + n.1.2 * B2) ^ 2)) *
        Real.exp (-a * (s n.1 + m * n.2) ^ 2) ≤
      K * (2 * θ0 * (1 + 1 / Real.sqrt (a * m ^ 2 / π))) := by
  obtain ⟨K, hK⟩ := lattice2d_bound (C0 := C0) hdet hδ hd
  refine ⟨max K 0, le_max_right _ _, fun x a s ha => ?_⟩
  obtain ⟨hs, ht⟩ := hK x
  obtain ⟨F, hF⟩ : ∃ F : ℤ × ℤ → ℝ, ∀ n, F n = Real.exp (-((C0 + n.1 * A0 + n.2 * B0 -
        x * (C2 + n.1 * A2 + n.2 * B2)) ^ 2 + (C2 + n.1 * A2 + n.2 * B2) ^ 2)) := ⟨_, fun _ => rfl⟩
  simp only [← hF] at hs ht ⊢
  have hFnn : ∀ p, 0 ≤ F p := fun p => by rw [hF]; positivity
  set T : ℝ := 2 * θ0 * (1 + 1 / Real.sqrt (a * m ^ 2 / π)) with hT
  have hT0 : 0 ≤ T := by have := θ0_nonneg; rw [hT]; positivity
  clear_value T
  have hnn : ∀ n : (ℤ × ℤ) × ℤ, 0 ≤ F n.1 * Real.exp (-a * (s n.1 + m * n.2) ^ 2) :=
    fun n => mul_nonneg (hFnn _) (Real.exp_pos _).le
  have hin : ∀ p : ℤ × ℤ, Summable (fun k : ℤ => F p * Real.exp (-a * (s p + m * k) ^ 2)) ∧
      ∑' k : ℤ, F p * Real.exp (-a * (s p + m * k) ^ 2) ≤ F p * T := by
    intro p
    obtain ⟨h1, -⟩ := shifted_gauss_le ha hm (s p)
    refine ⟨h1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (by simpa [hT] using shifted_gauss_le' ha hm (s p)) (hFnn p)
  have hout : Summable (fun p : ℤ × ℤ => ∑' k : ℤ, F p * Real.exp (-a * (s p + m * k) ^ 2)) :=
    Summable.of_nonneg_of_le (fun p => tsum_nonneg fun k => mul_nonneg (hFnn _) (Real.exp_pos _).le)
      (fun p => (hin p).2) (hs.mul_right T)
  have hall : Summable (fun n : (ℤ × ℤ) × ℤ => F n.1 * Real.exp (-a * (s n.1 + m * n.2) ^ 2)) :=
    (summable_prod_of_nonneg hnn).2 ⟨fun p => (hin p).1, hout⟩
  refine ⟨hall, ?_⟩
  rw [hall.tsum_prod]
  calc _ ≤ ∑' p : ℤ × ℤ, F p * T := Summable.tsum_le_tsum (fun p => (hin p).2) hout (hs.mul_right T)
    _ = (∑' p, F p) * T := tsum_mul_right
    _ ≤ max K 0 * T := mul_le_mul_of_nonneg_right (ht.trans (le_max_left _ _)) hT0

end DirichletWeylBound.POS.GaussBounds
