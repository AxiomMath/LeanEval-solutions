module

public import LeanEval.RamanujanPetersson.TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization

set_option maxSynthPendingDepth 3

/-!
# Node CM-L: the CM lattice `ℤ[π]`

For `t ∈ ℤ`, `q ∈ ℕ` with `t² < 4q`, `π = (t + i √(4q - t²)) / 2` is a root of `X² - tX + q` with
positive imaginary part, and `L = ℤπ + ℤ` is a period pair (Mathlib's `PeriodPair`), the lattice
`ℤτ + ℤ` of the point `τ = π` of the upper half-plane (`cmLattice_eq_periodPair`). Every `a + bπ` (`a, b ∈ ℤ`) multiplies `L` into itself. Sub-blueprint
`blueprint/L10-CM.md`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- `π = (t + i √(4q - t²)) / 2`. -/
def cmPi (t : ℤ) (q : ℕ) : ℂ :=
  ((t : ℂ) + Complex.I * ((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ)) / 2

theorem cmPi_im_pos {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) : 0 < (cmPi t q).im := by
  have h : (0 : ℝ) < 4 * q - t ^ 2 := by
    have : ((t ^ 2 : ℤ) : ℝ) < ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at this; linarith
  simp [cmPi, Real.sqrt_pos.mpr h]

theorem cmPi_sq {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    cmPi t q ^ 2 = (t : ℂ) * cmPi t q - q := by
  have h : (0 : ℝ) ≤ 4 * q - t ^ 2 := by
    have : ((t ^ 2 : ℤ) : ℝ) < ((4 * (q : ℤ) : ℤ) : ℝ) := by exact_mod_cast ht
    push_cast at this; linarith
  have hs : (((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ)) ^ 2 = 4 * q - (t : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]; push_cast; ring
  unfold cmPi
  linear_combination (-1 / 4 : ℂ) * hs + (1/4 : ℂ) * ((Real.sqrt (4 * q - t ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq

theorem cmPi_indep {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    LinearIndependent ℝ ![cmPi t q, 1] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have him := congrArg Complex.im hab
  have hre := congrArg Complex.re hab
  have hp := cmPi_im_pos ht
  simp at him hre
  rcases him with h | h
  · subst h; simp at hre; exact ⟨rfl, hre⟩
  · exact absurd h hp.ne'

/-- The lattice `ℤπ + ℤ`. -/
def cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) : PeriodPair where
  ω₁ := cmPi t q
  ω₂ := 1
  indep := cmPi_indep ht

theorem cmLattice_lattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    (cmLattice ht).lattice = Submodule.span ℤ {cmPi t q, 1} := (rfl)

/-- `a + bπ` multiplies `ℤπ + ℤ` into itself. -/
theorem mul_mem_cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) :
    ∀ l ∈ (cmLattice ht).lattice, ((a : ℂ) + b * cmPi t q) * l ∈ (cmLattice ht).lattice := by
  intro l hl
  rw [cmLattice_lattice] at hl ⊢
  induction hl using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · have : ((a : ℂ) + b * cmPi t q) * cmPi t q =
          ((a + b * t : ℤ) : ℂ) * cmPi t q + ((-(b * q) : ℤ) : ℂ) * 1 := by
        push_cast; linear_combination (b : ℂ) * cmPi_sq ht
      rw [this]
      refine Submodule.add_mem _ ?_ ?_ <;> rw [← zsmul_eq_mul]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have : ((a : ℂ) + b * cmPi t q) * 1 = (b : ℤ) • cmPi t q + (a : ℤ) • (1 : ℂ) := by
        simp [zsmul_eq_mul]; ring
      rw [this]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx

/-- `ℤπ + ℤ` is the lattice of the point `π` of the upper half-plane. -/
theorem cmLattice_eq_periodPair {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    cmLattice ht = (⟨cmPi t q, cmPi_im_pos ht⟩ : UpperHalfPlane).periodPair :=
  PeriodPair.ext (by rw [UpperHalfPlane.periodPair_ω₁]; rfl) (by rw [UpperHalfPlane.periodPair_ω₂]; rfl)

end RamanujanPetersson.CM
