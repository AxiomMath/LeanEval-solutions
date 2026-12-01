module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Algebraic.Basic

set_option maxSynthPendingDepth 3

/-!
# A smooth conic with a rational point is `ℙ¹` (pure field theory; book E10, 6.5.4 (3))

`conic_adjoin_of_pt`: if `a x² + b y² = 1` in a field extension `K / k` (`a b ≠ 0`, `char k ≠ 2`),
`x` is transcendental and the conic has a `k`-rational point, either affine `(x₀, y₀)` or at infinity
(`a c² + b = 0`), then `k(x, y) = k(t)` for a transcendental `t`.
-/

@[expose] public noncomputable section

namespace KLOS

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

theorem transcendental_of_mem_adjoin {t x : K} (hx : Transcendental k x)
    (hxt : x ∈ IntermediateField.adjoin k {t}) : Transcendental k t := by
  intro ht
  have : Algebra.IsAlgebraic k (IntermediateField.adjoin k {t}) :=
    IntermediateField.isAlgebraic_adjoin_simple ht.isIntegral
  exact hx ((isAlgebraic_algebraMap_iff (a := (⟨x, hxt⟩ : IntermediateField.adjoin k {t}))
    (Subtype.val_injective)).mpr (Algebra.IsAlgebraic.isAlgebraic _))

theorem transcendental_ne_algebraMap {x : K} (hx : Transcendental k x) (c : k) :
    x - algebraMap k K c ≠ 0 := by
  intro h
  apply hx
  have : x = algebraMap k K c := sub_eq_zero.mp h
  rw [this]; exact isAlgebraic_algebraMap c

theorem conic_adjoin_of_c {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : k) ≠ 0) {x y : K}
    (hx : Transcendental k x)
    (h : algebraMap k K a * x ^ 2 + algebraMap k K b * y ^ 2 = 1) (c : k) (hc : a * c ^ 2 + b = 0) :
    ∃ t : K, Transcendental k t ∧
      IntermediateField.adjoin k {x, y} = IntermediateField.adjoin k {t} := by
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hb hc
  have hb' : b = -(a * c ^ 2) := by linear_combination hc
  set u : K := x - algebraMap k K c * y with hu
  have hprod : algebraMap k K a * (u * (x + algebraMap k K c * y)) = 1 := by
    rw [← h, hu, hb']; simp only [map_neg, map_mul, map_pow]; ring
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hprod; simp at hprod
  have hv : x + algebraMap k K c * y = (algebraMap k K a * u)⁻¹ := by
    have : algebraMap k K a ≠ 0 := by simpa using ha
    field_simp
    linear_combination hprod
  have h2K : (algebraMap k K 2) ≠ 0 := by simpa using h2
  have h2K' : (2 : K) ≠ 0 := by have := h2K; rwa [map_ofNat] at this
  have hcK : algebraMap k K c ≠ 0 := by simpa using hc0
  have hh : (2 : K) = algebraMap k K 2 := (map_ofNat _ 2).symm
  have hu' : u ∈ IntermediateField.adjoin k {u} := IntermediateField.mem_adjoin_simple_self k u
  have hw' : (algebraMap k K a * u)⁻¹ ∈ IntermediateField.adjoin k {u} :=
    inv_mem (mul_mem (IntermediateField.algebraMap_mem _ _) hu')
  have hx2 : x = (u + (algebraMap k K a * u)⁻¹) / 2 := by
    rw [← hv, hu]; field_simp; ring
  have hy2 : y = ((algebraMap k K a * u)⁻¹ - u) / (2 * algebraMap k K c) := by
    rw [← hv, hu]; field_simp; ring
  have hxm : x ∈ IntermediateField.adjoin k {u} := by
    rw [hx2]
    refine div_mem (add_mem hu' hw') ?_
    rw [hh]; exact IntermediateField.algebraMap_mem _ _
  have hym : y ∈ IntermediateField.adjoin k {u} := by
    rw [hy2]
    refine div_mem (sub_mem hw' hu') ?_
    rw [hh, ← map_mul]; exact IntermediateField.algebraMap_mem _ _
  refine ⟨u, transcendental_of_mem_adjoin hx hxm, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact hxm
    · exact hym
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    rw [hu]
    refine sub_mem (IntermediateField.subset_adjoin _ _ (by simp))
      (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.subset_adjoin _ _ (by simp)))

theorem conic_adjoin_of_pt {a b : k} (ha : a ≠ 0) (hb : b ≠ 0) (h2 : (2 : k) ≠ 0) {x y : K}
    (hx : Transcendental k x)
    (h : algebraMap k K a * x ^ 2 + algebraMap k K b * y ^ 2 = 1) (x0 y0 : k)
    (hp : a * x0 ^ 2 + b * y0 ^ 2 = 1) :
    ∃ t : K, Transcendental k t ∧
      IntermediateField.adjoin k {x, y} = IntermediateField.adjoin k {t} := by
  set s : K := x - algebraMap k K x0 with hs
  have hs0 : s ≠ 0 := transcendental_ne_algebraMap hx x0
  set t : K := (y - algebraMap k K y0) / s with ht
  have hts : t * s = y - algebraMap k K y0 := by rw [ht]; field_simp
  have hpK : algebraMap k K a * algebraMap k K x0 ^ 2 + algebraMap k K b * algebraMap k K y0 ^ 2
      = 1 := by rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_add, hp, map_one]
  have hkey : s * (algebraMap k K a + algebraMap k K b * t ^ 2)
      = -2 * (algebraMap k K a * algebraMap k K x0 + algebraMap k K b * algebraMap k K y0 * t) := by
    have hxs : x = s + algebraMap k K x0 := by rw [hs]; ring
    have hys : y = t * s + algebraMap k K y0 := by rw [hts]; ring
    rw [hxs, hys] at h
    have : s * (s * (algebraMap k K a + algebraMap k K b * t ^ 2)
        + 2 * (algebraMap k K a * algebraMap k K x0 + algebraMap k K b * algebraMap k K y0 * t)) = 0 := by
      linear_combination h - hpK
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hs0
    · linear_combination h0
  have hxm_t : t ∈ IntermediateField.adjoin k {x, y} := by
    rw [ht]
    refine div_mem (sub_mem (IntermediateField.subset_adjoin _ _ (by simp))
      (IntermediateField.algebraMap_mem _ _)) (sub_mem (IntermediateField.subset_adjoin _ _ (by simp))
      (IntermediateField.algebraMap_mem _ _))
  have hxm_s : s ∈ IntermediateField.adjoin k {x, y} :=
    sub_mem (IntermediateField.subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _)
  by_cases htk : ∃ c : k, t = algebraMap k K c
  · obtain ⟨c, hc⟩ := htk
    refine ⟨x, hx, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact IntermediateField.subset_adjoin _ _ (by simp)
      · have e : algebraMap k K c * s = z - algebraMap k K y0 := by rw [← hc]; exact hts
        have : z = algebraMap k K c * (x - algebraMap k K x0) + algebraMap k K y0 := by
          rw [← hs]; linear_combination -e
        rw [this]
        exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
          (sub_mem (IntermediateField.subset_adjoin _ _ (by simp)) (IntermediateField.algebraMap_mem _ _)))
          (IntermediateField.algebraMap_mem _ _)
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact IntermediateField.subset_adjoin _ _ (by simp)
  · push Not at htk
    have hden : algebraMap k K a + algebraMap k K b * t ^ 2 ≠ 0 := by
      intro h0
      have h1 : algebraMap k K a * algebraMap k K x0 + algebraMap k K b * algebraMap k K y0 * t = 0 := by
        have : (-2 : K) * (algebraMap k K a * algebraMap k K x0 + algebraMap k K b * algebraMap k K y0 * t) = 0 := by
          rw [← hkey, h0, mul_zero]
        have h2K : (-2 : K) ≠ 0 := by
          have : (-2 : K) = algebraMap k K (-2) := by rw [map_neg, map_ofNat]
          rw [this]; simpa using h2
        exact (mul_eq_zero.mp this).resolve_left h2K
      by_cases hy0 : y0 = 0
      · subst hy0
        simp at h1
        simp at hp
        rcases h1 with h1 | h1
        · exact ha h1
        · rw [h1] at hp; simp at hp
      · apply htk (-(a * x0) / (b * y0))
        have hbK : algebraMap k K b ≠ 0 := by simpa using hb
        have hyK : algebraMap k K y0 ≠ 0 := by simpa using hy0
        simp only [map_div₀, map_neg, map_mul]
        field_simp
        linear_combination h1
    have hs_eq : s = -2 * (algebraMap k K a * algebraMap k K x0 + algebraMap k K b * algebraMap k K y0 * t)
        / (algebraMap k K a + algebraMap k K b * t ^ 2) := by
      rw [eq_div_iff hden, ← hkey]
    have htm : t ∈ IntermediateField.adjoin k {t} := IntermediateField.mem_adjoin_simple_self k t
    have hsm : s ∈ IntermediateField.adjoin k {t} := by
      rw [hs_eq]
      have hh : (-2 : K) = algebraMap k K (-2) := by rw [map_neg, map_ofNat]
      refine div_mem (mul_mem (by rw [hh]; exact IntermediateField.algebraMap_mem _ _)
        (add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.algebraMap_mem _ _))
          (mul_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
            (IntermediateField.algebraMap_mem _ _)) htm)))
        (add_mem (IntermediateField.algebraMap_mem _ _)
          (mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem htm 2)))
    have hxm : x ∈ IntermediateField.adjoin k {t} := by
      have : x = s + algebraMap k K x0 := by rw [hs]; ring
      rw [this]; exact add_mem hsm (IntermediateField.algebraMap_mem _ _)
    have hym : y ∈ IntermediateField.adjoin k {t} := by
      have : y = t * s + algebraMap k K y0 := by rw [hts]; ring
      rw [this]; exact add_mem (mul_mem htm hsm) (IntermediateField.algebraMap_mem _ _)
    refine ⟨t, transcendental_of_mem_adjoin hx hxm, le_antisymm ?_ ?_⟩
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rcases hz with rfl | rfl
      · exact hxm
      · exact hym
    · rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      exact hxm_t

end

end KLOS

end
