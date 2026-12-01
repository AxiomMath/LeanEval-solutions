module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Cl2.Basic

set_option maxSynthPendingDepth 3

/-!
# Primes of an overring of `𝓞 K`

Dimension, height, evenness at kept primes, and the characterisation of `R` by valuations.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Cl2

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open KLOS.MordellWeil.Weak

variable {K : Type*} [Field K] [NumberField K] {R : Subalgebra ℤ K} [IsIntegrallyClosed R]
  [IsFractionRing R K]

theorem mem_localRing_iff (q : Ideal R) [q.IsPrime] (x : K) :
    x ∈ localRing R q ↔ ∃ (a s : R), s ∈ q.primeCompl ∧
      x = algebraMap R K a * (algebraMap R K s)⁻¹ := by
  unfold localRing Localization.subalgebra.ofField
  rw [← SetLike.mem_coe, Subalgebra.coe_copy]
  simp only [Set.mem_setOf_eq, exists_prop]

theorem val_eq_one_of_notMem {q : Ideal R} [q.IsPrime] {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) {s : R} (hs : s ∉ q) : v.valuation K (s : K) = 1 := by
  refine le_antisymm (val_le_one hq s) ?_
  by_contra h
  push Not at h
  exact hs ((mem_iff_val_lt_one hq s).2 h)

theorem val_le_one_of_mem_localRing {q : Ideal R} [q.IsPrime] {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) {x : K} (hx : x ∈ localRing R q) :
    v.valuation K x ≤ 1 := by
  obtain ⟨a, s, hs, rfl⟩ := (mem_localRing_iff q x).1 hx
  have hs' : v.valuation K (s : K) = 1 := val_eq_one_of_notMem hq hs
  have : algebraMap R K s = (s : K) := rfl
  rw [map_mul, map_inv₀, this, hs', inv_one, mul_one]
  exact val_le_one hq a

theorem val_unit_eq_one {q : Ideal R} [q.IsPrime] {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) (u : (localRing R q)ˣ) :
    v.valuation K ((u : localRing R q) : K) = 1 := by
  have h1 := val_le_one_of_mem_localRing hq (u : localRing R q).2
  have h2 := val_le_one_of_mem_localRing hq (↑u⁻¹ : localRing R q).2
  have hm : v.valuation K ((u : localRing R q) : K) * v.valuation K ((↑u⁻¹ : localRing R q) : K)
      = 1 := by
    rw [← map_mul]
    have : ((u : localRing R q) : K) * ((↑u⁻¹ : localRing R q) : K) = 1 := by
      rw [← Subalgebra.coe_mul]; simp
    rw [this, map_one]
  refine le_antisymm h1 ?_
  calc (1 : ℤᵐ⁰) = _ := hm.symm
    _ ≤ v.valuation K ((u : localRing R q) : K) * 1 := mul_le_mul_right h2 _
    _ = _ := mul_one _

/-- A nonzero prime of `R` contracts to a nonzero prime of `𝓞 K`. -/
theorem exists_v_of_ne_bot {q : Ideal R} [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ v : HeightOneSpectrum (𝓞 K), q.comap (ι R) = v.asIdeal := by
  obtain ⟨r, hrq, hr0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hq
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (r : K)
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hrK : (r : K) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hdK : algebraMap (𝓞 K) K d ≠ 0 := by simpa using hd0
  have hrn : ι R n = r * ι R d := by
    apply Subtype.ext
    simp only [coe_ι, Subalgebra.coe_mul]
    rw [← hnd]
    field_simp
  have hnq : n ∈ q.comap (ι R) := by
    rw [Ideal.mem_comap, hrn]; exact Ideal.mul_mem_right _ _ hrq
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hnd
    exact hrK hnd.symm
  refine ⟨⟨q.comap (ι R), inferInstance, ?_⟩, rfl⟩
  intro h
  rw [h] at hnq
  exact hn0 (by simpa using hnq)

theorem isMaximal_of_ne_bot {q : Ideal R} [q.IsPrime] (hq : q ≠ ⊥) : q.IsMaximal := by
  obtain ⟨v, hv⟩ := exists_v_of_ne_bot hq
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q (Ideal.IsPrime.ne_top inferInstance)
  have hle : v.asIdeal ≤ m.comap (ι R) := hv ▸ Ideal.comap_mono hqm
  have hm' : m.comap (ι R) = v.asIdeal :=
    ((v.isMaximal.eq_of_le (Ideal.comap_isPrime (ι R) m).ne_top hle)).symm
  have : q = m := by
    ext r
    rw [mem_iff_val_lt_one hv r, mem_iff_val_lt_one hm' r]
  rw [this]
  exact hm

instance dimensionLEOne : Ring.DimensionLEOne R :=
  ⟨fun hq hp => haveI := hp; isMaximal_of_ne_bot hq⟩

theorem height_eq_one_of_ne_bot {q : Ideal R} [q.IsPrime] (hq : q ≠ ⊥) : q.height = 1 := by
  have h1 : q.height ≠ 0 := fun h => hq (Ideal.height_eq_zero_iff_eq_bot.1 h)
  have h2 : (q.height : WithBot ℕ∞) ≤ 1 := by
    have := q.height_le_ringKrullDim_of_isPrime
    have h3 : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.1 inferInstance
    exact this.trans h3
  have h4 : q.height ≤ 1 := by exact_mod_cast h2
  exact le_antisymm h4 (ENat.one_le_iff_ne_zero.2 h1)

end KLOS.MordellWeil.Weak.Cl2

end
