module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Linearity.Conic

set_option maxSynthPendingDepth 3

/-!
# A conic over a field with a `k`-rational place has a `k`-point (book E10)

`conic_point_of_place`: let `R ⊆ F ⊆ K` where `R` is a valuation ring of the subfield `F`, containing
`k`, with residue field `k` (every `r ∈ R` is congruent mod the nonunits to an element of `k`).
If `x, y ∈ F`, `a x² + b y² = 1` with `a, b ≠ 0`, then the conic has a `k`-point, affine or at
infinity (`a c² + b = 0`).
-/

@[expose] public noncomputable section

namespace KLOS

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- `z` lies in the maximal ideal of `R` (a subring of `K`): a nonunit of `R`. -/
def InMax (R : Subring K) (z : K) : Prop := z ∈ R ∧ ∀ u ∈ R, z * u ≠ 1

variable {R : Subring K} {F : IntermediateField k K}

theorem InMax.mul_left {z : K} (hz : InMax R z) {r : K} (hr : r ∈ R) : InMax R (r * z) :=
  ⟨mul_mem hr hz.1, fun u hu h => hz.2 (r * u) (mul_mem hr hu) (by rw [← h]; ring)⟩

theorem InMax.neg {z : K} (hz : InMax R z) : InMax R (-z) := by
  have := hz.mul_left (r := -1) (neg_mem (one_mem R))
  simpa using this

theorem InMax.add (hRF : (R : Set K) ⊆ F) (hval : ∀ z ∈ F, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R)
    {z w : K} (hz : InMax R z) (hw : InMax R w) : InMax R (z + w) := by
  refine ⟨add_mem hz.1 hw.1, fun u hu h => ?_⟩
  by_cases hz0 : z = 0
  · subst hz0; exact hw.2 u hu (by simpa using h)
  by_cases hw0 : w = 0
  · subst hw0; exact hz.2 u hu (by simpa using h)
  have hzF : z ∈ F := hRF hz.1
  have hwF : w ∈ F := hRF hw.1
  rcases hval (z / w) (div_mem hzF hwF) (div_ne_zero hz0 hw0) with hq | hq
  · -- z / w ∈ R: z + w = w (1 + z/w)
    refine hw.2 ((1 + z / w) * u) (mul_mem (add_mem (one_mem R) hq) hu) ?_
    have e : w * ((1 + z / w) * u) = (z + w) * u := by field_simp; ring
    rw [e, h]
  · have hq' : (z / w)⁻¹ = w / z := inv_div z w
    rw [hq'] at hq
    refine hz.2 ((1 + w / z) * u) (mul_mem (add_mem (one_mem R) hq) hu) ?_
    have e : z * ((1 + w / z) * u) = (z + w) * u := by field_simp
    rw [e, h]

theorem InMax.inv_of_notMem (hRF : (R : Set K) ⊆ F) (hval : ∀ z ∈ F, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R)
    {z : K} (hzF : z ∈ F) (hz : z ∉ R) : InMax R z⁻¹ := by
  have hz0 : z ≠ 0 := by rintro rfl; exact hz (zero_mem R)
  refine ⟨(hval z hzF hz0).resolve_left hz, fun u hu h => hz ?_⟩
  have : u = z := by
    calc u = z * (z⁻¹ * u) := by field_simp
      _ = z := by rw [h, mul_one]
  rw [← this]; exact hu

theorem InMax.eq_zero_of_algebraMap {R : Subring K} (hk : ∀ c : k, algebraMap k K c ∈ R)
    {c : k} (hc : InMax R (algebraMap k K c)) : c = 0 := by
  by_contra h0
  refine hc.2 (algebraMap k K c⁻¹) (hk _) ?_
  rw [← map_mul, mul_inv_cancel₀ h0, map_one]

theorem conic_point_of_place {a b : k} (ha : a ≠ 0) (hb : b ≠ 0)
    (hRF : (R : Set K) ⊆ F) (hk : ∀ c : k, algebraMap k K c ∈ R)
    (hval : ∀ z ∈ F, z ≠ 0 → z ∈ R ∨ z⁻¹ ∈ R)
    (hres : ∀ r ∈ R, ∃ c : k, InMax R (r - algebraMap k K c))
    {x y : K} (hxF : x ∈ F) (hyF : y ∈ F) (hx : Transcendental k x)
    (h : algebraMap k K a * x ^ 2 + algebraMap k K b * y ^ 2 = 1) :
    (∃ x0 y0 : k, a * x0 ^ 2 + b * y0 ^ 2 = 1) ∨ ∃ c : k, a * c ^ 2 + b = 0 := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hx
    have ha' : algebraMap k K a ≠ 0 := by simpa using ha
    have : x ^ 2 = algebraMap k K a⁻¹ := by
      rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right (by simpa using h)
    have hpoly : IsAlgebraic k (x ^ 2) := by rw [this]; exact isAlgebraic_algebraMap _
    exact hpoly.of_pow (by norm_num)
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx isAlgebraic_zero
  have haK : algebraMap k K a ≠ 0 := by simpa using ha
  have hbK : algebraMap k K b ≠ 0 := by simpa using hb
  have hyIn : ∀ {z : K}, z ∈ F → z ∉ R → InMax R z⁻¹ := fun hz hn => InMax.inv_of_notMem hRF hval hz hn
  have ha0 : ∀ {z : K}, InMax R z → z = algebraMap k K a → False := fun hz e =>
    ha (InMax.eq_zero_of_algebraMap hk (e ▸ hz))
  by_cases hyR : y ∈ R
  · by_cases hxR : x ∈ R
    · left
      obtain ⟨x0, hx0m⟩ := hres x hxR
      obtain ⟨y0, hy0m⟩ := hres y hyR
      refine ⟨x0, y0, ?_⟩
      have hm : InMax R (algebraMap k K (a * x0 ^ 2 + b * y0 ^ 2 - 1)) := by
        have e : algebraMap k K (a * x0 ^ 2 + b * y0 ^ 2 - 1)
            = (-(algebraMap k K a * (x + algebraMap k K x0))) * (x - algebraMap k K x0)
              + (-(algebraMap k K b * (y + algebraMap k K y0))) * (y - algebraMap k K y0) := by
          simp only [map_sub, map_add, map_mul, map_pow, map_one]
          linear_combination h
        rw [e]
        exact InMax.add hRF hval
          (hx0m.mul_left (neg_mem (mul_mem (hk a) (add_mem hxR (hk x0)))))
          (hy0m.mul_left (neg_mem (mul_mem (hk b) (add_mem hyR (hk y0)))))
      have := InMax.eq_zero_of_algebraMap hk hm
      linear_combination this
    · exfalso
      have hxi := hyIn hxF hxR
      have hyx : InMax R (y * x⁻¹) := hxi.mul_left hyR
      refine ha0 (z := x⁻¹ * x⁻¹ + (-(algebraMap k K b * (y * x⁻¹))) * (y * x⁻¹)) ?_ ?_
      · exact InMax.add hRF hval (hxi.mul_left hxi.1) (hyx.mul_left (neg_mem (mul_mem (hk b) hyx.1)))
      · field_simp
        linear_combination -h
  · have hyi := hyIn hyF hyR
    have hq : x / y ∈ F := div_mem hxF hyF
    by_cases hqR : x / y ∈ R
    · right
      obtain ⟨q0, hq0m⟩ := hres (x / y) hqR
      refine ⟨q0, ?_⟩
      have hm : InMax R (algebraMap k K (a * q0 ^ 2 + b)) := by
        have e : algebraMap k K (a * q0 ^ 2 + b)
            = (-(algebraMap k K a * (x / y + algebraMap k K q0))) * (x / y - algebraMap k K q0)
              + y⁻¹ * y⁻¹ := by
          simp only [map_add, map_mul, map_pow]
          field_simp
          linear_combination h
        rw [e]
        exact InMax.add hRF hval
          (hq0m.mul_left (neg_mem (mul_mem (hk a) (add_mem hqR (hk q0)))))
          (hyi.mul_left hyi.1)
      exact InMax.eq_zero_of_algebraMap hk hm
    · exfalso
      have hqi := hyIn hq hqR
      have hxi : InMax R x⁻¹ := by
        have e : x⁻¹ = (x / y)⁻¹ * y⁻¹ := by field_simp
        rw [e]; exact hyi.mul_left hqi.1
      refine ha0 (z := x⁻¹ * x⁻¹ + (-(algebraMap k K b * (x / y)⁻¹)) * (x / y)⁻¹) ?_ ?_
      · exact InMax.add hRF hval (hxi.mul_left hxi.1) (hqi.mul_left (neg_mem (mul_mem (hk b) hqi.1)))
      · field_simp
        linear_combination -h

end

end KLOS

end
