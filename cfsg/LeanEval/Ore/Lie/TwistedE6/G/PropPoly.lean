module

public import LeanEval.Ore.Lie.F4.GaussH2Deg
public import LeanEval.Ore.Lie.F4.GaussH2Entry
public import LeanEval.Ore.Lie.F4.GaussH2Str

/-!
# ²E₆ item I3(C): the single-`y` conjugation polynomial of an edge (untwisted, simply laced)

For adjacent simple roots `jα, kβ` of a simply-laced type and a unipotent `U1` with nonzero `Fjk`,
the `(h_{jα}, e_{-jα})` entry of `y_{kβ}(-w) (U1 x_{kβ}(-b_k)) y_{kβ}(w)` is a nonzero polynomial of
degree `≤ 1` in `w`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell Polynomial

variable {τ : Tag} {K : Type} [Field K]

theorem ddeg_le_one_ade (hτ : τ = Tag.D4 ∨ τ = Tag.E6 ∨ τ = Tag.E7 ∨ τ = Tag.E8)
    {k i : Fin τ.rank} (hik : i ≠ k) : ddeg τ k i ≤ 1 := by
  have h1 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ Pi.single k 1 := fun h => by
    have := congrFun h i
    simp [Pi.single_apply, hik] at this
  have h2 : (-(Pi.single i 1 : Fin τ.rank → ℤ)) ≠ -Pi.single k 1 := fun h => by
    have := congrFun (neg_injective h) i
    simp [Pi.single_apply, hik] at this
  have := EvenOddRadical.string_le_one (τ := τ) hτ (isRoot_neg_single τ i) h1 h2
  unfold ddeg
  omega

theorem single_y_poly (hτ : τ = Tag.D4 ∨ τ = Tag.E6 ∨ τ = Tag.E7 ∨ τ = Tag.E8) (hU : UnitStr τ K)
    {j k : Fin τ.rank} (hne : j ≠ k) (hadj : AdjRoot τ j k) {U1 : ModGL τ K} {bk bj : K}
    (hCk : Coord τ K k U1 bk) (hCj : Coord τ K j U1 bj) (hΦ : Fjk τ K j k U1 ≠ 0) :
    ∃ R : K[X], R ≠ 0 ∧ R.natDegree ≤ 1 ∧ ∀ w : K,
      (Ymat k (-w) * natMat τ K ((U1 * xUnit τ K k (-bk) : ModGL τ K) :
        Module.End K (RootModule τ K)) * Ymat k w) (idxH j) (idxNeg j) = R.eval w := by
  classical
  obtain ⟨Nc, hNc, hcol⟩ := (Fmat_col_neg hU hne).1 hadj
  obtain ⟨N2, hN2, hent⟩ := entry_mul_xk_neg hU hne hadj
  have hentry := hent _ _ _ hCk hCj
  obtain ⟨R, hRd, hReval, hR0, hR1⟩ := y_conj_coord_poly (τ := τ) (K := K) (k := k) (i := j) hne
    (natMat τ K ((U1 * xUnit τ K k (-bk) : ModGL τ K) : Module.End K (RootModule τ K)))
  have hCjq : Coord τ K j (U1 * xUnit τ K k (-bk)) bj := hCj.mul_x hne.symm (-bk)
  have hEq := hCjq.E
  unfold Ecoord at hEq
  have hR0' : R.coeff 0 = bj := by
    rw [hR0]; exact hEq
  have hR1' : R.coeff 1 = Nc * (Fjk τ K j k U1 - bk * N2 * bj) := by
    rw [hR1, ← hentry]
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [hcol, Fmat_row_h hne, zero_mul, Finset.sum_const_zero, sub_zero]
    simp [mul_comm]
  have hRne : R ≠ 0 := by
    intro h0
    by_cases hb : bj = 0
    · have : R.coeff 1 = Nc * Fjk τ K j k U1 := by rw [hR1', hb]; ring
      rw [h0, coeff_zero] at this
      exact mul_ne_zero hNc hΦ this.symm
    · rw [h0, coeff_zero] at hR0'
      exact hb hR0'.symm
  exact ⟨R, hRne, hRd.trans (ddeg_le_one_ade hτ hne), hReval⟩

end CFSG.LeanEval.Ore.Chev
