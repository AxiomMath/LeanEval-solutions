module

public import LeanEval.Ore.Sporadic.M3B.KerQ.Fpf
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.Module.ZMod

/-!
# P11 (generic part): an automorphism of coprime order of an abelian `p`-group which is trivial on
`A[p]` is trivial.
-/

public section

namespace CFSG.LeanEval.Ore.M3B.KerQ

variable {A : Type*} [CommGroup A]

theorem aut_pow_apply (σ : MulAut A) (a t : A) (hσt : σ t = t) (hσa : σ a = t * a) :
    ∀ j : ℕ, (σ ^ j) a = t ^ j * a
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ', MulAut.mul_apply, aut_pow_apply σ a t hσt hσa j, map_mul, map_pow, hσt, hσa,
      pow_succ]
    group

theorem aut_triv_of_torsion {p : ℕ} (hp : p.Prime) (σ : MulAut A) (m : ℕ) (hm : σ ^ m = 1)
    (hmp : Nat.Coprime m p) (htriv : ∀ a : A, a ^ p = 1 → σ a = a)
    (hpg : ∀ a : A, ∃ k : ℕ, a ^ (p ^ k) = 1) : σ = 1 := by
  have key : ∀ k : ℕ, ∀ a : A, a ^ (p ^ k) = 1 → σ a = a := by
    intro k
    induction k with
    | zero => intro a ha; simp at ha; rw [ha]; simp
    | succ k ih =>
      intro a ha
      have hap : σ (a ^ p) = a ^ p := ih _ (by rw [← pow_mul, ← pow_succ']; exact ha)
      set t := σ a * a⁻¹ with ht
      have htp : t ^ p = 1 := by
        rw [ht, mul_pow, inv_pow, ← map_pow, hap]; group
      have hσt : σ t = t := htriv t htp
      have hσa : σ a = t * a := by rw [ht]; group
      have h1 := aut_pow_apply σ a t hσt hσa m
      rw [hm] at h1
      simp only [MulAut.one_apply] at h1
      have h2 : t ^ m = 1 := by
        have : t ^ m * a = 1 * a := by rw [← h1, one_mul]
        exact mul_right_cancel this
      have : t = 1 := by
        have := (pow_gcd_eq_one (a := t)).2 ⟨h2, htp⟩
        have hg : Nat.gcd m p = 1 := hmp
        rwa [hg, pow_one] at this
      rw [hσa, this, one_mul]
  ext a
  obtain ⟨k, hk⟩ := hpg a
  simpa using key k a hk

end CFSG.LeanEval.Ore.M3B.KerQ
