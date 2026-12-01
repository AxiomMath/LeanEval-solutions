module

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Int.Star
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Two discrete valuations with the same valuation ring on a subfield (helper, cluster P-deg)

If `φ, φ' : K → ℤ` are additive on nonzero elements, have the same nonnegativity locus on a
subfield `F`, then the "least positive value" generator of `φ` is sent to the least positive
value of `φ'` (the value groups on `F^*` are `eℤ`, `e'ℤ` and the kernels agree).
-/

@[expose] public noncomputable section

namespace KLOS.Pdeg

variable {K : Type*} [Field K]

theorem add_of_mul_aux (φ : K → ℤ) (hφ : ∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b) :
    φ 1 = 0 ∧ ∀ a, a ≠ 0 → φ a⁻¹ = - φ a := by
  have h1 : φ 1 = 0 := by
    have := hφ 1 1 one_ne_zero one_ne_zero
    simp only [mul_one] at this
    omega
  refine ⟨h1, fun a ha => ?_⟩
  have := hφ a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, h1] at this
  omega

theorem zpow_aux (φ : K → ℤ) (hφ : ∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b) {g : K}
    (hg : g ≠ 0) (n : ℤ) : φ (g ^ n) = n * φ g := by
  obtain ⟨h1, hinv⟩ := add_of_mul_aux φ hφ
  induction n using Int.induction_on with
  | zero => simp [h1]
  | succ n ih =>
    rw [zpow_add_one₀ hg, hφ _ _ (zpow_ne_zero _ hg) hg, ih]; ring
  | pred n ih =>
    rw [zpow_sub_one₀ hg, hφ _ _ (zpow_ne_zero _ hg) (inv_ne_zero hg), ih, hinv g hg]; ring

theorem leastPos_eq (F : Subfield K) (φ φ' : K → ℤ)
    (hφ : ∀ a b, a ≠ 0 → b ≠ 0 → φ (a * b) = φ a + φ b)
    (hφ' : ∀ a b, a ≠ 0 → b ≠ 0 → φ' (a * b) = φ' a + φ' b)
    (hiff : ∀ a ∈ F, a ≠ 0 → (0 ≤ φ a ↔ 0 ≤ φ' a))
    (e e' : ℕ) (he' : 0 < e') (g g' : K) (hgF : g ∈ F) (hg0 : g ≠ 0) (hg'F : g' ∈ F) (hg'0 : g' ≠ 0)
    (he : 0 < e) (hge : φ g = e)
    (hmin : ∀ a ∈ F, a ≠ 0 → 0 < φ a → (e : ℤ) ≤ φ a) (hg'e : φ' g' = e')
    (hmin' : ∀ a ∈ F, a ≠ 0 → 0 < φ' a → (e' : ℤ) ≤ φ' a) : φ' g = e' := by
  obtain ⟨h1, hinv⟩ := add_of_mul_aux φ hφ
  obtain ⟨h1', hinv'⟩ := add_of_mul_aux φ' hφ'
  -- zero loci agree
  have hzero : ∀ a ∈ F, a ≠ 0 → φ a = 0 → φ' a = 0 := by
    intro a haF ha0 h
    have h2 : 0 ≤ φ' a := (hiff a haF ha0).1 h.ge
    have h3 : 0 ≤ φ' a⁻¹ := (hiff a⁻¹ (F.inv_mem haF) (inv_ne_zero ha0)).1 (by rw [hinv a ha0, h]; simp)
    rw [hinv' a ha0] at h3
    omega
  have hpos : ∀ a ∈ F, a ≠ 0 → 0 < φ a → 0 < φ' a := by
    intro a haF ha0 h
    have h2 : 0 ≤ φ' a := (hiff a haF ha0).1 h.le
    have h3 : φ' a ≠ 0 := by
      intro h0
      have : 0 ≤ φ a⁻¹ := (hiff a⁻¹ (F.inv_mem haF) (inv_ne_zero ha0)).2
        (by rw [hinv' a ha0, h0]; simp)
      rw [hinv a ha0] at this
      omega
    omega
  have hc : 0 < φ' g := hpos g hgF hg0 (by rw [hge]; exact_mod_cast he)
  -- write g' as a power of g up to the kernel
  obtain ⟨q, r, hqr, hr0, hrlt⟩ : ∃ q r : ℤ, φ g' = e * q + r ∧ 0 ≤ r ∧ r < e :=
    ⟨φ g' / e, φ g' % e, (Int.mul_ediv_add_emod _ _).symm,
      Int.emod_nonneg _ (by exact_mod_cast he.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast he)⟩
  have hb : g' * g ^ (-q) ∈ F := F.mul_mem hg'F (F.zpow_mem hgF _)
  have hb0 : g' * g ^ (-q) ≠ 0 := mul_ne_zero hg'0 (zpow_ne_zero _ hg0)
  have hφb : φ (g' * g ^ (-q)) = r := by
    rw [hφ _ _ hg'0 (zpow_ne_zero _ hg0), zpow_aux φ hφ hg0, hge, hqr]; ring
  have hr : r = 0 := by
    by_contra hne
    have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
    have := hmin _ hb hb0 (by rw [hφb]; exact hrpos)
    rw [hφb] at this
    omega
  have hkernel : φ' g' = q * φ' g := by
    have := hzero _ hb hb0 (by rw [hφb, hr])
    rw [hφ' _ _ hg'0 (zpow_ne_zero _ hg0), zpow_aux φ' hφ' hg0] at this
    linarith
  have hle : (e' : ℤ) ≤ φ' g := hmin' g hgF hg0 hc
  have he'pos : (0 : ℤ) < e' := by exact_mod_cast he'
  have hq1 : 1 ≤ q := by
    by_contra h
    have : q ≤ 0 := by omega
    nlinarith
  nlinarith

end KLOS.Pdeg

end
