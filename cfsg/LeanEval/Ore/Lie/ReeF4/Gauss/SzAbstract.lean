module

public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Abstract rank-one Gauss step (Suzuki type)

In a group with a subgroup `X`, a subgroup `T` normalising `X`, and an involution `n` with
`n T n = T`, whose Bruhat cells `n x n ∈ T·X ∪ T·X·n·X` are exclusive, every `x ∈ X \ 1` has
exactly one `y ∈ n X n` with `x y ∉ (n X n)·T·X`.
-/

public section

namespace CFSG.LeanEval.Ore

variable {G : Type*} [Group G]

theorem sz_gauss_abstract (X T : Subgroup G) (n : G) (hnn : n * n = 1)
    (hTX : ∀ t ∈ T, ∀ x ∈ X, t * x * t⁻¹ ∈ X) (hnT : ∀ t ∈ T, n * t * n ∈ T)
    (hcells : ∀ x ∈ X, (∃ t ∈ T, ∃ y ∈ X, n * x * n = t * y) ∨
      ∃ t ∈ T, ∃ y ∈ X, ∃ y' ∈ X, n * x * n = t * y * n * y')
    (hexcl : ∀ u ∈ X, ∀ t ∈ T, ∀ y ∈ X, n * u * n = t * y → u = 1)
    {x : G} (hx : x ∈ X) (hx1 : x ≠ 1) :
    ∃ y0 ∈ X, ∀ y2 ∈ X, y2 ≠ y0 → ∃ w ∈ X, ∃ h ∈ T, ∃ x' ∈ X,
      x * (n * y2 * n) = (n * w * n) * h * x' := by
  have hn : n⁻¹ = n := inv_eq_of_mul_eq_one_right hnn
  rcases hcells x hx with ⟨t, ht, y, hy, h⟩ | ⟨t1, ht1, y1, hy1, a, ha, hz⟩
  · exact absurd (hexcl x hx t ht y hy h) hx1
  refine ⟨a⁻¹, X.inv_mem ha, fun y2 hy2 hne => ?_⟩
  have hu1 : a * y2 ≠ 1 := fun h => hne (by
    have := eq_inv_of_mul_eq_one_right h
    exact this)
  rcases hcells (a * y2) (X.mul_mem ha hy2) with ⟨t, ht, y, hy, h⟩ | ⟨t2, ht2, y3, hy3, y4, hy4, hu⟩
  · exact absurd (hexcl _ (X.mul_mem ha hy2) t ht y hy h) hu1
  have hxe : x = n * (t1 * y1 * n * a) * n := by
    rw [← hz]; simp only [mul_assoc, hnn, mul_one]
    rw [← mul_assoc n n x, hnn, one_mul]
  have y1' : t2⁻¹ * y1 * t2⁻¹⁻¹ ∈ X := hTX _ (T.inv_mem ht2) _ hy1
  set s := t1 * t2 with hs
  set w := (t2⁻¹ * y1 * t2⁻¹⁻¹) * y3 with hw
  have hsT : s ∈ T := T.mul_mem ht1 ht2
  have hwX : w ∈ X := X.mul_mem y1' hy3
  refine ⟨s * w * s⁻¹, hTX s hsT w hwX, n * s * n, hnT s hsT, y4, hy4, ?_⟩
  have key : x * (n * y2 * n) = n * t1 * y1 * (n * (a * y2) * n) := by
    rw [hxe]
    calc n * (t1 * y1 * n * a) * n * (n * y2 * n)
        = n * (t1 * y1 * n * a) * (n * n) * y2 * n := by simp only [mul_assoc]
      _ = n * t1 * y1 * (n * (a * y2) * n) := by rw [hnn]; simp only [mul_assoc, mul_one]
  rw [key, hu]
  have hsn : n * (s * w * s⁻¹) * n = (n * s * n) * (n * w * n) * (n * s * n)⁻¹ := by
    have : (n * s * n)⁻¹ = n * s⁻¹ * n := by
      simp only [mul_inv_rev, hn, inv_inv, mul_assoc]
    rw [this]
    calc n * (s * w * s⁻¹) * n = n * s * (n * n) * w * (n * n) * s⁻¹ * n := by
          rw [hnn]; simp only [mul_assoc, mul_one]
      _ = _ := by simp only [mul_assoc]
  rw [hsn]
  have e2 : (n * s * n) * (n * w * n) * (n * s * n)⁻¹ * (n * s * n) * y4 =
      n * (s * w) * n * y4 := by
    calc _ = (n * s * n) * (n * w * n) * y4 := by simp only [inv_mul_cancel_right]
      _ = n * s * (n * n) * w * n * y4 := by simp only [mul_assoc]
      _ = _ := by rw [hnn]; simp only [mul_assoc, mul_one]
  rw [e2]
  have e3 : s * w = t1 * y1 * t2 * y3 := by
    simp only [hs, hw, inv_inv, mul_assoc, mul_inv_cancel_left]
  rw [e3]
  simp only [mul_assoc]

end CFSG.LeanEval.Ore
