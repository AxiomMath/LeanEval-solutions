module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.ArithDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Cl2.Ord

set_option maxSynthPendingDepth 3

/-!
# Overrings of the ring of integers of a number field

Let `K` be a number field and `R ⊆ K` an integrally closed subring (a `ℤ`-subalgebra) with fraction
field `K`.  Then `𝓞 K ⊆ R`, and for every prime `q` of `R` the contraction `q ∩ 𝓞 K` is `0` or a
maximal ideal `v`; in the latter case `q = {r ∈ R | v r < 1}`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Cl2

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero

variable {K : Type*} [Field K] [NumberField K] (R : Subalgebra ℤ K) [IsIntegrallyClosed R]
  [IsFractionRing R K]

theorem algebraMap_mem (x : 𝓞 K) : algebraMap (𝓞 K) K x ∈ R := by
  have h1 : IsIntegral ℤ (algebraMap (𝓞 K) K x) := (RingOfIntegers.isIntegral_coe x)
  have h2 : IsIntegral R (algebraMap (𝓞 K) K x) := h1.tower_top
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 h2
  rw [← hy]
  exact y.2

/-- The inclusion `𝓞 K ⊆ R`. -/
def ι : 𝓞 K →+* R where
  toFun x := ⟨algebraMap (𝓞 K) K x, algebraMap_mem R x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

@[simp] theorem coe_ι (x : 𝓞 K) : ((ι R x : R) : K) = algebraMap (𝓞 K) K x := rfl

variable {R}

theorem mem_comap_iff {q : Ideal R} {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) (x : 𝓞 K) : ι R x ∈ q ↔ x ∈ v.asIdeal := by
  rw [← Ideal.mem_comap, hq]

theorem val_le_one {q : Ideal R} {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) (r : R) : v.valuation K (r : K) ≤ 1 := by
  by_contra h
  push Not at h
  have hr0 : (r : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h
    exact absurd h (by simp)
  have hvy : v.valuation K (r : K)⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h
  obtain ⟨n, d, hnd⟩ := exists_primeCompl_mul_eq_of_integer v (r : K)⁻¹ hvy.le
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hvn : v.valuation K (algebraMap (𝓞 K) K n) < 1 := by
    rw [← hnd, map_mul, (valuation_eq_one_iff_notMem v).2 hd, mul_one]
    exact hvy
  have hn : n ∈ v.asIdeal := (valuation_lt_one_iff_mem v n).1 hvn
  have hnq : ι R n ∈ q := (mem_comap_iff hq n).2 hn
  have hdn : ι R d = r * ι R n := by
    apply Subtype.ext
    simp only [coe_ι, Subalgebra.coe_mul]
    rw [← hnd]
    field_simp
  exact hd ((mem_comap_iff hq d).1 (by rw [hdn]; exact Ideal.mul_mem_left _ _ hnq))

theorem mem_iff_val_lt_one {q : Ideal R} [q.IsPrime] {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) (r : R) : r ∈ q ↔ v.valuation K (r : K) < 1 := by
  obtain ⟨n, d, hnd⟩ := exists_primeCompl_mul_eq_of_integer v (r : K) (val_le_one hq r)
  have hd : (d : 𝓞 K) ∉ v.asIdeal := d.2
  have hdq : ι R d ∉ q := fun h => hd ((mem_comap_iff hq d).1 h)
  have hrn : ι R n = r * ι R d := by
    apply Subtype.ext
    simp only [coe_ι, Subalgebra.coe_mul]
    rw [← hnd]
  have hvn : v.valuation K (algebraMap (𝓞 K) K n) = v.valuation K (r : K) := by
    rw [← hnd, map_mul, (valuation_eq_one_iff_notMem v).2 hd, mul_one]
  rw [← hvn, valuation_lt_one_iff_mem v n, ← mem_comap_iff hq n, hrn]
  constructor
  · intro h
    exact Ideal.mul_mem_right _ _ h
  · intro h
    exact ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_right hdq)

end KLOS.MordellWeil.Weak.Cl2

end
