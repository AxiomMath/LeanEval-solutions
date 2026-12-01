module

public import CFSG.LieType.Steinberg.TwistedE6.Fixed

/-!
# ²E₆ base case (I3-base), layer 0: gradings of the 27-dimensional module

For a rational functional `c` on weights, `gdeg c a = Σ c_j wt(a)_j` is a grading of the basis; `LiftsBy deg m f`
says that `f` sends the basis vector `e_a` into the span of `e_b` with `deg b ≥ deg a + m`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Steinberg CFSG.LieType.Steinberg.Minuscule

variable {k : Type*} [Field k]

/-- grading of the basis of the 27-dimensional module by a rational functional on weights -/
@[expose] def gdeg (c : Fin (Tag.rank .E6) → ℚ) (a : Fin e6Data.d) : ℚ :=
  ∑ j, c j * (e6Data.wt a j : ℚ)

/-- `f` raises the grading `deg` by at least `m` -/
@[expose] def LiftsBy (deg : Fin e6Data.d → ℚ) (m : ℚ) (f : Module.End k (Fin e6Data.d →₀ k)) : Prop :=
  ∀ a b, f (Finsupp.single a 1) b ≠ 0 → deg a + m ≤ deg b

theorem apply_coeff (f : Module.End k (Fin e6Data.d →₀ k)) (x : Fin e6Data.d →₀ k) (b : Fin e6Data.d) :
    f x b = x.sum (fun a r => r * f (Finsupp.single a 1) b) := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun a _ => ?_
  have : Finsupp.single a (x a) = x a • Finsupp.single a (1 : k) := by simp
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul]

namespace LiftsBy

variable {deg : Fin e6Data.d → ℚ} {m m' : ℚ} {f g : Module.End k (Fin e6Data.d →₀ k)}

theorem mono (h : LiftsBy deg m f) (hm : m' ≤ m) : LiftsBy deg m' f :=
  fun a b hab => (by linarith [h a b hab] : deg a + m' ≤ deg b)

theorem zero : LiftsBy (k := k) deg m 0 := fun a b hab => absurd (by simp) hab

theorem add (hf : LiftsBy deg m f) (hg : LiftsBy deg m g) : LiftsBy deg m (f + g) := by
  intro a b hab
  rw [LinearMap.add_apply, Finsupp.add_apply] at hab
  by_cases h1 : f (Finsupp.single a 1) b = 0
  · rw [h1, zero_add] at hab; exact hg a b hab
  · exact hf a b h1

theorem neg (hf : LiftsBy deg m f) : LiftsBy deg m (-f) := by
  intro a b hab
  rw [LinearMap.neg_apply, Finsupp.neg_apply] at hab
  exact hf a b (fun h => hab (by rw [h, neg_zero]))

theorem sub (hf : LiftsBy deg m f) (hg : LiftsBy deg m g) : LiftsBy deg m (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

theorem smul (hf : LiftsBy deg m f) (r : k) : LiftsBy deg m (r • f) := by
  intro a b hab
  rw [LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at hab
  exact hf a b (fun h => hab (by rw [h, mul_zero]))

theorem mul (hf : LiftsBy deg m f) (hg : LiftsBy deg m' g) : LiftsBy deg (m + m') (f * g) := by
  intro a b hab
  rw [Module.End.mul_apply, apply_coeff] at hab
  obtain ⟨c, hc, hne⟩ : ∃ c ∈ (g (Finsupp.single a 1)).support,
      g (Finsupp.single a 1) c * f (Finsupp.single c 1) b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hab
    exact Finset.sum_eq_zero (fun c hc => hcon c hc)
  have h1 : g (Finsupp.single a 1) c ≠ 0 := left_ne_zero_of_mul hne
  have h2 : f (Finsupp.single c 1) b ≠ 0 := right_ne_zero_of_mul hne
  have := hg a c h1
  have := hf c b h2
  linarith

theorem one_of_nonneg (hm : m ≤ 0) : LiftsBy (k := k) deg m 1 := by
  intro a b hab
  rw [Module.End.one_apply] at hab
  by_cases h : a = b
  · subst h; linarith
  · rw [Finsupp.single_apply, if_neg h] at hab; exact absurd rfl hab

end LiftsBy

end CFSG.LeanEval.Ore.TwistedE6Core
