module

public import LeanEval.Ore.Sporadic.M3B.UPure2
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# u-pure 2-groups, part 3: element orders on small nondegenerate pieces

* `two_dim_no_ord8`: no isometry `z` of a 2-dimensional nondegenerate piece has `z⁴ = -1`.
* `two_dim_pow_four`: an isometry of 2-power order of such a piece has `z⁴ = 1`, and
  `two_dim_type`: it is `±1` or squares to `-1`.
-/

@[expose] public section

namespace CFSG.LeanEval.Ore.M3B.UPure

open Module

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {B : LinearMap.BilinForm K V}

/-- Basis-free normal form on a 2-dimensional stable piece: either `w` is an eigenvector, or
`w, z w` span and `z (z w) = a w + b (z w)`. -/
theorem eigen_or_pair {P : Submodule K V} (hP2 : finrank K P = 2) {z : V →ₗ[K] V}
    (hzP : ∀ v ∈ P, z v ∈ P) {w : V} (hw : w ∈ P) (hw0 : w ≠ 0) :
    (∃ c : K, z w = c • w) ∨
      (LinearIndependent K ![w, z w] ∧ Submodule.span K {w, z w} = P ∧
        ∃ a b : K, z (z w) = a • w + b • z w) := by
  by_cases h : ∃ c : K, z w = c • w
  · exact Or.inl h
  · push Not at h
    have hi := pair_indep hw0 h
    have hs := span_pair_eq hP2 hw (hzP w hw) hi
    refine Or.inr ⟨hi, hs, ?_⟩
    have : z (z w) ∈ Submodule.span K {w, z w} := hs ▸ hzP _ (hzP w hw)
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp this
    exact ⟨a, b, hab.symm⟩

theorem coeff_zero {w u : V} (hi : LinearIndependent K ![w, u]) {s t : K}
    (h : s • w + t • u = 0) : s = 0 ∧ t = 0 :=
  (LinearIndependent.pair_iff.mp hi) s t h

theorem pow4_ne_neg_one : ∀ c : K, c ^ 4 + 1 ≠ 0 := by decide

theorem ord8_coeffs : ∀ a b : K, a + 1 = 0 →
    a * a + b * (b * a) + 1 = 0 → a * b + b * (a + b * b) = 0 → False := by decide

/-- **No element of order 8 in `Sp₂(3)`.** -/
theorem two_dim_no_ord8 (hA : Alt B) {P : Submodule K V} (hP2 : finrank K P = 2)
    (hN : NondegOn B P) {z : V →ₗ[K] V} (hp : Pres B z) (hzP : ∀ v ∈ P, z v ∈ P)
    (h4 : ∀ v ∈ P, z (z (z (z v))) = -v) : False := by
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_of_finrank_pos (P := P) (by omega)
  rcases eigen_or_pair hP2 hzP hw hw0 with ⟨c, hc⟩ | ⟨hi, hs, a, b, hab⟩
  · have h := h4 w hw
    simp only [hc, map_smul, smul_smul] at h
    have : (c ^ 4 + 1) • w = 0 := by linear_combination (norm := module) h
    rcases smul_eq_zero.mp this with h3 | h3
    · exact pow4_ne_neg_one c h3
    · exact hw0 h3
  · set u := z w with hu
    -- the form forces `a = -1`
    have hβ : B w u ≠ 0 := by
      intro h0
      apply hw0
      apply hN w hw
      intro v hv
      rw [← hs] at hv
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hv
      simp [hA w, h0]
    have hpres := hp w u
    rw [← hu, hab, map_add, map_smul, map_smul, hA u, antisymm hA u w] at hpres
    simp only [smul_eq_mul, mul_zero, add_zero] at hpres
    have ha : a + 1 = 0 := by
      have : (a + 1) * B w u = 0 := by linear_combination (-1 : K) * hpres
      exact (mul_eq_zero.mp this).resolve_right hβ
    -- compute `z⁴ w`
    have h := h4 w hw
    rw [← hu, hab, map_add, map_smul, map_smul, ← hu, hab, map_add, map_smul, map_smul,
      map_add, map_smul, map_smul, ← hu, hab] at h
    have key : (a * a + b * (b * a) + 1) • w + (a * b + b * (a + b * b)) • u = 0 := by
      linear_combination (norm := module) h
    obtain ⟨h1, h2⟩ := coeff_zero hi key
    exact ord8_coeffs a b ha h1 h2

theorem pres_pow {z : V →ₗ[K] V} (hp : Pres B z) : ∀ n : ℕ, Pres B (z ^ n)
  | 0 => fun u v => by simp
  | n + 1 => fun u v => by rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply,
      pres_pow hp n, hp]

theorem pow_mem {P : Submodule K V} {z : V →ₗ[K] V} (hzP : ∀ v ∈ P, z v ∈ P) :
    ∀ n : ℕ, ∀ v ∈ P, (z ^ n) v ∈ P
  | 0 => fun v hv => by simpa using hv
  | n + 1 => fun v hv => by rw [pow_succ, Module.End.mul_apply]; exact pow_mem hzP n _ (hzP v hv)

theorem pow_mul_apply (z : V →ₗ[K] V) (a b : ℕ) (v : V) :
    (z ^ (a * b)) v = ((z ^ a) ^ b) v := by rw [pow_mul]

/-- On a 2-dimensional nondegenerate piece, an isometry of 2-power order has `z⁴ = 1`. -/
theorem two_dim_pow_four (hA : Alt B) {P : Submodule K V} (hP2 : finrank K P = 2)
    (hN : NondegOn B P) {z : V →ₗ[K] V} (hp : Pres B z) (hzP : ∀ v ∈ P, z v ∈ P) :
    ∀ k : ℕ, (∀ v ∈ P, (z ^ (2 ^ (k + 2))) v = v) → ∀ v ∈ P, (z ^ 4) v = v
  | 0 => fun h => by simpa using h
  | k + 1 => fun h => by
    apply two_dim_pow_four hA hP2 hN hp hzP k
    set y := z ^ (2 ^ (k + 2)) with hy
    have hyy : ∀ v ∈ P, y (y v) = v := fun v hv => by
      rw [← Module.End.mul_apply, ← pow_two, hy, ← pow_mul, ← pow_succ]
      exact h v hv
    rcases two_dim_inv hA hP2 hN (pres_pow hp _) (pow_mem hzP _) hyy with h1 | h1
    · exact h1
    · exfalso
      set x := z ^ (2 ^ k) with hx
      apply two_dim_no_ord8 hA hP2 hN (pres_pow hp _) (pow_mem hzP _)
      intro v hv
      have : x (x (x (x v))) = y v := by
        simp only [← Module.End.mul_apply, hx, hy, ← pow_add]
        congr 2
        rw [pow_succ, pow_succ]; ring
      rw [this, h1 v hv]

/-- On a 2-dimensional nondegenerate piece, an isometry of 2-power order is `±1` or squares
to `-1`. -/
theorem two_dim_type (hA : Alt B) {P : Submodule K V} (hP2 : finrank K P = 2)
    (hN : NondegOn B P) {z : V →ₗ[K] V} (hp : Pres B z) (hzP : ∀ v ∈ P, z v ∈ P) {k : ℕ}
    (hk : ∀ v ∈ P, (z ^ (2 ^ k)) v = v) :
    (∀ v ∈ P, z v = v) ∨ (∀ v ∈ P, z v = -v) ∨ (∀ v ∈ P, z (z v) = -v) := by
  have h4 : ∀ v ∈ P, (z ^ 4) v = v := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · intro v hv
      have e : 2 ^ k * 2 ^ (2 - k) = 4 := by interval_cases k <;> rfl
      rw [← e, pow_mul]
      have key : ∀ n : ℕ, ((z ^ (2 ^ k)) ^ n) v = v := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, Module.End.mul_apply, hk v hv, ih]
      exact key _
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      exact two_dim_pow_four hA hP2 hN hp hzP j hk
  have hzz : ∀ v ∈ P, (z * z) ((z * z) v) = v := fun v hv => by
    rw [← Module.End.mul_apply, ← pow_two, ← pow_two, ← pow_mul]; exact h4 v hv
  have hzzP : ∀ v ∈ P, (z * z) v ∈ P := fun v hv => hzP _ (hzP v hv)
  have hpzz : Pres B (z * z) := fun u v => by simp only [Module.End.mul_apply]; rw [hp, hp]
  rcases two_dim_inv hA hP2 hN hpzz hzzP hzz with h1 | h1
  · exact (two_dim_inv hA hP2 hN hp hzP h1).imp id Or.inl
  · exact Or.inr (Or.inr h1)

end CFSG.LeanEval.Ore.M3B.UPure
