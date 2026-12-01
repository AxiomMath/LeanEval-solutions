module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.Lattice
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.Deuring.Exists.CM.JKron
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.ModularForms.Kronecker.Integral

set_option maxSynthPendingDepth 3

/-!
# Node CM-J: `j(ℤ[π])` is an algebraic integer (Kronecker)

`π` is a fixed point of `M = [[t + c, -q], [1, c]]` (`π² - tπ + q = 0`), which is primitive (its
lower-left entry is `1`) of determinant `N = c² + tc + q`; for a suitable `c` the determinant is not
a square (`exists_nonsquare_norm`). Kronecker's theorem in fixed-point form
(`RamanujanPetersson.Kronecker.isIntegral_jFun_of_fixed`) gives that `j(π) = E₄(π)³ / Δ(π)` is an
algebraic integer, and `j(π)` is the `j`-invariant of the curve of the lattice `ℤπ + ℤ`
(`UpperHalfPlane.weierstrassCurve_j_periodPair`).
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

/-- **Node CM-J.** The `j`-invariant of the curve of `ℤπ + ℤ` is an algebraic integer. -/
theorem isIntegral_j_cmLattice {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) :
    IsIntegral ℤ (cmLattice ht).weierstrassCurve.j := by
  obtain ⟨c, N, hN, hN2, hNsq⟩ := exists_nonsquare_norm ht
  haveI : NeZero N := ⟨by omega⟩
  set τ : UpperHalfPlane := ⟨cmPi t q, cmPi_im_pos ht⟩
  rw [cmLattice_eq_periodPair, UpperHalfPlane.weierstrassCurve_j_periodPair]
  refine Kronecker.isIntegral_jFun_of_fixed hNsq !![t + c, -(q : ℤ); 1, c] ?_ ?_ τ ?_
  · rw [Matrix.det_fin_two_of]; push_cast [hN]; ring
  · intro k hk
    have := hk 1 0
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at this
    exact isUnit_of_dvd_one this
  · have hsq := cmPi_sq ht
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
    change ((t + c : ℤ) : ℂ) * cmPi t q + ((-(q : ℤ) : ℤ) : ℂ) =
      cmPi t q * (((1 : ℤ) : ℂ) * cmPi t q + (c : ℂ))
    push_cast
    linear_combination -hsq

end RamanujanPetersson.CM
