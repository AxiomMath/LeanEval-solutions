module

public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.Step
public import LeanEval.Ore.Lie.POmegaMinus.LeviEG.PivotNonEigen

/-!
# Pivot existence for Ω⁻: the two linear-algebra inputs (statements; to be proved)

These are the only inputs of `pivot_exists` (assembled in `Pivot.lean`).

* `trans_singular`: the isometry group is transitive on nonzero singular vectors. Proof sketch
  (Eichler): write `x = xₑ E₀ + x_f F₀ + x_W`. If `x_f ≠ 0`, `E(E₀,w)` with `w = -x_W/x_f` sends
  `x` to `x_f F₀` (singularity forces the `E₀`-coordinate to vanish); swap `E₀ ↔ F₀` and scale by
  `Dt`. If `x_f = 0 ≠ xₑ`, apply `E(F₀, tw₀)` with `w₀ ∈ W`, `B(x_W,w₀) ≠ 0` (nondegeneracy of `B`
  on `W`; on the anisotropic plane `4c - b² ≠ 0` follows from `hbc`) to reach `x_f ≠ 0` (needs
  `|K| ≥ 3`). If `x ∈ W`, apply `E(E₀,w)` with `B(x,w) ≠ 0`.
* `exists_noteigen`: a non-scalar `g` moves some singular vector off its line. Proof sketch: if
  `g e ∈ ⟨e⟩` for all singular `e`, apply to `eᵢ`, `fᵢ`, `eᵢ+eⱼ`, `eᵢ+fⱼ` (i ≠ j) to get a common
  scalar on the hyperbolic basis, and to `e₁ + a - Q(a) f₁` (`a` in the anisotropic plane) to get
  the same scalar there.
-/

public section

namespace CFSG.LeanEval.Ore.OmegaMinus

open Matrix

variable {m : ℕ} {K : Type} [Field K]

theorem trans_singular [Finite K] (b c : K) (hbc : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hK : 3 ≤ Nat.card K) (hm : 1 ≤ m) (x : Idx (m + 1) → K) (hx0 : x ≠ 0)
    (hx : Q (m + 1) K b c x = 0) :
    ∃ k ∈ IsoG (Q (m + 1) K b c), act k x = E0 m :=
  trans_singular_aux b c hbc hK x hx0 hx

theorem exists_noteigen (hm : 1 ≤ m) (b c : K) (g : GL (Idx (m + 1)) K)
    (hg : g ∉ CFSG.Open.StatedScalars (Idx (m + 1)) K) :
    ∃ e : Idx (m + 1) → K, e ≠ 0 ∧ Q (m + 1) K b c e = 0 ∧ ∀ r : K, act g e ≠ r • e := by
  by_contra hcon
  push Not at hcon
  have hall : ∀ u, Q (m + 1) K b c u = 0 → u ≠ 0 →
      ∃ r : K, (g : Matrix (Idx (m + 1)) (Idx (m + 1)) K) *ᵥ u = r • u := by
    intro u hu hu0
    obtain ⟨r, hr⟩ := hcon u hu0 hu
    exact ⟨r, hr⟩
  obtain ⟨l, hl⟩ := eigen_hyp b c _ hall hm
  have hpl := plane_eig b c _ hall l hl hm
  have hsingle : ∀ k : Idx (m + 1),
      (g : Matrix (Idx (m + 1)) (Idx (m + 1)) K) *ᵥ (Pi.single k 1 : Idx (m + 1) → K) =
        l • Pi.single k 1 := by
    intro k
    rcases k with i | i | j
    · exact hl _ ⟨i, Or.inl rfl⟩
    · exact hl _ ⟨i, Or.inr rfl⟩
    · exact hpl j
  have hl0 : l ≠ 0 := by
    rintro rfl
    have h1 := hsingle (.inl 0)
    rw [zero_smul] at h1
    have h2 : ((g⁻¹ : GL (Idx (m + 1)) K) : Matrix (Idx (m + 1)) (Idx (m + 1)) K) *ᵥ
        ((g : Matrix (Idx (m + 1)) (Idx (m + 1)) K) *ᵥ (Pi.single (Sum.inl 0) 1 : Idx (m + 1) → K)) =
        Pi.single (Sum.inl 0) 1 := by
      rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_zero] at h2
    have := congrFun h2 (Sum.inl 0)
    simp at this
  apply hg
  refine ⟨Units.mk0 l hl0, Units.ext (Matrix.ext_of_mulVec_single fun k => ?_)⟩
  rw [Matrix.GeneralLinearGroup.coe_scalar, Units.val_mk0, hsingle k]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

end CFSG.LeanEval.Ore.OmegaMinus
