module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Tactic.Ring

/-!
# ²E₆ item I2: entries of `Y(-c) Q Y(c)` under shift gradings (abstract)

For endomorphisms of `Fin n →₀ K`, `Sh G s X` says that every nonzero matrix entry `X[b,a]` raises
the grading `G` by at least `s`.  Shifts add under products, so entries of a word in `F, F', Q`
vanish unless the gradings of `a, b` are far enough apart.  `conj_entry`: the `(b0,a0)` entry of
`(1-cF)(1-c'F') Q (1+cF)(1+c'F')` is `Q[b0,a0] + k10 c + k01 c' + k11 c c'` with `k10 = k11 = 0`
(resp. `k01 = k11 = 0`) when `G b0` (resp. `G' b0`) is below `G a0 + d` (resp. `G' a0 + d`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

variable {K : Type*} [Field K] {n : ℕ}

/-- every nonzero entry `X[b,a]` raises `G` by at least `s` -/
@[expose] def Sh (G : Fin n → ℤ) (s : ℤ) (X : Module.End K (Fin n →₀ K)) : Prop :=
  ∀ a b, X (Finsupp.single a 1) b ≠ 0 → G a + s ≤ G b

theorem Sh.vanish {G : Fin n → ℤ} {s : ℤ} {X : Module.End K (Fin n →₀ K)} (h : Sh G s X)
    {a b : Fin n} (hab : G b < G a + s) : X (Finsupp.single a 1) b = 0 := by
  by_contra hne
  exact absurd (h a b hne) (not_le.2 hab)

theorem Sh.mono {G : Fin n → ℤ} {s s' : ℤ} {X : Module.End K (Fin n →₀ K)} (h : Sh G s X)
    (hs : s' ≤ s) : Sh G s' X := fun a b hne => (by have := h a b hne; omega)

theorem Sh.zero (G : Fin n → ℤ) (s : ℤ) : Sh G s (0 : Module.End K (Fin n →₀ K)) :=
  fun a b hne => absurd (by simp) hne

theorem Sh.one (G : Fin n → ℤ) : Sh G 0 (1 : Module.End K (Fin n →₀ K)) := by
  intro a b hne
  by_cases h : a = b
  · subst h; exact le_of_eq (by simp)
  · exact absurd (by simp [Finsupp.single_apply, h]) hne

theorem Sh.add {G : Fin n → ℤ} {s : ℤ} {X Y : Module.End K (Fin n →₀ K)} (hX : Sh G s X)
    (hY : Sh G s Y) : Sh G s (X + Y) := by
  intro a b hne
  by_contra hlt
  rw [not_le] at hlt
  exact hne (by simp [hX.vanish hlt, hY.vanish hlt])

theorem Sh.neg {G : Fin n → ℤ} {s : ℤ} {X : Module.End K (Fin n →₀ K)} (hX : Sh G s X) :
    Sh G s (-X) := by
  intro a b hne
  by_contra hlt
  rw [not_le] at hlt
  exact hne (by simp [hX.vanish hlt])

theorem Sh.smul {G : Fin n → ℤ} {s : ℤ} {X : Module.End K (Fin n →₀ K)} (hX : Sh G s X) (c : K) :
    Sh G s (c • X) := by
  intro a b hne
  by_contra hlt
  rw [not_le] at hlt
  exact hne (by simp [hX.vanish hlt])

theorem Sh.mul {G : Fin n → ℤ} {s t : ℤ} {X Y : Module.End K (Fin n →₀ K)} (hX : Sh G s X)
    (hY : Sh G t Y) : Sh G (t + s) (Y * X) := by
  intro a b hne
  have e : (Y * X) (Finsupp.single a 1) =
      (X (Finsupp.single a 1)).sum fun m c => c • Y (Finsupp.single m 1) := by
    rw [Module.End.mul_apply]
    generalize X (Finsupp.single a 1) = v
    conv_lhs => rw [← Finsupp.sum_single v]
    rw [Finsupp.sum, map_sum, Finsupp.sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finsupp.smul_single_one, map_smul]
  rw [e, Finsupp.sum, Finsupp.finset_sum_apply] at hne
  obtain ⟨m, hm, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Finsupp.smul_apply, smul_eq_mul] at hne'
  have h1 : X (Finsupp.single a 1) m ≠ 0 := left_ne_zero_of_mul hne'
  have h2 : Y (Finsupp.single m 1) b ≠ 0 := right_ne_zero_of_mul hne'
  have := hX a m h1
  have := hY m b h2
  omega

/-- the `(b0,a0)` matrix entry as a linear functional -/
@[expose] def entry (a0 b0 : Fin n) : Module.End K (Fin n →₀ K) →ₗ[K] K :=
  (Finsupp.lapply b0) ∘ₗ (LinearMap.applyₗ (Finsupp.single a0 (1 : K)))

theorem entry_apply (a0 b0 : Fin n) (X : Module.End K (Fin n →₀ K)) :
    entry a0 b0 X = X (Finsupp.single a0 1) b0 := rfl

theorem conj_entry {G G' : Fin n → ℤ} {d : ℤ} {F F' Q : Module.End K (Fin n →₀ K)}
    (hFG : Sh G d F) (hFG' : Sh G' 0 F) (hF'G : Sh G 0 F') (hF'G' : Sh G' d F')
    (hQG : Sh G 0 Q) (hQG' : Sh G' 0 Q) (a0 b0 : Fin n)
    (hb : G b0 < G a0 + 2 * d) (hb' : G' b0 < G' a0 + 2 * d) :
    ∃ k01 k11 : K, (G b0 < G a0 + d → entry a0 b0 (Q * F) - entry a0 b0 (F * Q) = 0 ∧ k11 = 0) ∧
      (G' b0 < G' a0 + d → k01 = 0 ∧ k11 = 0) ∧
      ∀ c c' : K, entry a0 b0 (((1 + (-c) • F) * (1 + (-c') • F')) * Q *
          ((1 + c • F) * (1 + c' • F'))) = entry a0 b0 Q +
            (entry a0 b0 (Q * F) - entry a0 b0 (F * Q)) * c + k01 * c' + k11 * (c * c') := by
  -- shifts of the words
  have wFQ : Sh G d (F * Q) := (hQG.mul hFG).mono (by omega)
  have wQF : Sh G d (Q * F) := (hFG.mul hQG).mono (by omega)
  have wF'Q : Sh G' d (F' * Q) := (hQG'.mul hF'G').mono (by omega)
  have wQF' : Sh G' d (Q * F') := (hF'G'.mul hQG').mono (by omega)
  have wFF'Q : Sh G d (F * (F' * Q)) := ((hQG.mul hF'G).mul hFG).mono (by omega)
  have wFF'Q' : Sh G' d (F * (F' * Q)) := ((hQG'.mul hF'G').mul hFG').mono (by omega)
  have wF'QF : Sh G d (F' * (Q * F)) := ((hFG.mul hQG).mul hF'G).mono (by omega)
  have wF'QF' : Sh G' d (F' * (Q * F)) := ((hFG'.mul hQG').mul hF'G').mono (by omega)
  have wFQF' : Sh G d (F * (Q * F')) := ((hF'G.mul hQG).mul hFG).mono (by omega)
  have wFQF'' : Sh G' d (F * (Q * F')) := ((hF'G'.mul hQG').mul hFG').mono (by omega)
  have wQFF' : Sh G d (Q * (F * F')) := ((hF'G.mul hFG).mul hQG).mono (by omega)
  have wQFF'' : Sh G' d (Q * (F * F')) := ((hF'G'.mul hFG').mul hQG').mono (by omega)
  -- words that always vanish
  have z1 : entry a0 b0 (F * (Q * F)) = 0 := by
    have : Sh G (2 * d) (F * (Q * F)) := ((hFG.mul hQG).mul hFG).mono (by omega)
    exact this.vanish (by omega)
  have z2 : entry a0 b0 (F' * (Q * F')) = 0 := by
    have : Sh G' (2 * d) (F' * (Q * F')) := ((hF'G'.mul hQG').mul hF'G').mono (by omega)
    exact this.vanish (by omega)
  have z3 : entry a0 b0 (F * (F' * (Q * F))) = 0 := by
    have : Sh G (2 * d) (F * (F' * (Q * F))) :=
      (((hFG.mul hQG).mul hF'G).mul hFG).mono (by omega)
    exact this.vanish (by omega)
  have z4 : entry a0 b0 (F * (F' * (Q * F'))) = 0 := by
    have : Sh G' (2 * d) (F * (F' * (Q * F'))) :=
      (((hF'G'.mul hQG').mul hF'G').mul hFG').mono (by omega)
    exact this.vanish (by omega)
  have z5 : entry a0 b0 (F * (Q * (F * F'))) = 0 := by
    have : Sh G (2 * d) (F * (Q * (F * F'))) :=
      (((hF'G.mul hFG).mul hQG).mul hFG).mono (by omega)
    exact this.vanish (by omega)
  have z6 : entry a0 b0 (F' * (Q * (F * F'))) = 0 := by
    have : Sh G' (2 * d) (F' * (Q * (F * F'))) :=
      (((hF'G'.mul hFG').mul hQG').mul hF'G').mono (by omega)
    exact this.vanish (by omega)
  have z7 : entry a0 b0 (F * (F' * (Q * (F * F')))) = 0 := by
    have : Sh G (2 * d) (F * (F' * (Q * (F * F')))) :=
      ((((hF'G.mul hFG).mul hQG).mul hF'G).mul hFG).mono (by omega)
    exact this.vanish (by omega)
  refine ⟨entry a0 b0 (Q * F') - entry a0 b0 (F' * Q),
    entry a0 b0 (F * (F' * Q)) - entry a0 b0 (F' * (Q * F)) - entry a0 b0 (F * (Q * F')) +
      entry a0 b0 (Q * (F * F')), ?_, ?_, ?_⟩
  · intro h
    have e1 : entry a0 b0 (Q * F) = 0 := wQF.vanish h
    have e2 : entry a0 b0 (F * Q) = 0 := wFQ.vanish h
    have e3 : entry a0 b0 (F * (F' * Q)) = 0 := wFF'Q.vanish h
    have e4 : entry a0 b0 (F' * (Q * F)) = 0 := wF'QF.vanish h
    have e5 : entry a0 b0 (F * (Q * F')) = 0 := wFQF'.vanish h
    have e6 : entry a0 b0 (Q * (F * F')) = 0 := wQFF'.vanish h
    simp [e1, e2, e3, e4, e5, e6]
  · intro h
    have e1 : entry a0 b0 (Q * F') = 0 := wQF'.vanish h
    have e2 : entry a0 b0 (F' * Q) = 0 := wF'Q.vanish h
    have e3 : entry a0 b0 (F * (F' * Q)) = 0 := wFF'Q'.vanish h
    have e4 : entry a0 b0 (F' * (Q * F)) = 0 := wF'QF'.vanish h
    have e5 : entry a0 b0 (F * (Q * F')) = 0 := wFQF''.vanish h
    have e6 : entry a0 b0 (Q * (F * F')) = 0 := wQFF''.vanish h
    simp [e1, e2, e3, e4, e5, e6]
  · intro c c'
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul, mul_one,
      mul_assoc, map_add, map_smul, smul_eq_mul]
    rw [z1, z2, z3, z4, z5, z6, z7]
    ring

end CFSG.LeanEval.Ore.TwistedE6Core
