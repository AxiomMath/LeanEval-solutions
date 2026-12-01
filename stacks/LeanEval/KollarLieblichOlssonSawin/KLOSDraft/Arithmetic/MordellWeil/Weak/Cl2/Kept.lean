module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.MordellWeil.Weak.Cl2.Local

set_option maxSynthPendingDepth 3

/-!
# Kept primes

A prime `v` of `𝓞 K` is *kept* if it is the contraction of a prime of `R` (i.e. `v` is not
inverted in `R`).  Elements of `Gsq R` have even order at kept primes, and an element of `K`
of `v`-adic valuation `≤ 1` at all kept primes lies in `R`.
-/

@[expose] public noncomputable section

namespace KLOS.MordellWeil.Weak.Cl2

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField WithZero
open KLOS.MordellWeil.Weak

variable {K : Type*} [Field K] [NumberField K] (R : Subalgebra ℤ K) [IsIntegrallyClosed R]
  [IsFractionRing R K]

/-- `v` is a prime of `𝓞 K` that is not inverted in `R`. -/
def Kept (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ q : Ideal R, q.IsPrime ∧ q.comap (ι R) = v.asIdeal

variable {R}

theorem ι_injective : Function.Injective (ι R) := by
  intro x y h
  have := congrArg (fun r : R => (r : K)) h
  simpa using this

theorem ne_bot_of_comap_eq {q : Ideal R} {v : HeightOneSpectrum (𝓞 K)}
    (hq : q.comap (ι R) = v.asIdeal) : q ≠ ⊥ := by
  obtain ⟨n, hn, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  intro hqb
  rw [hqb] at hq
  have : n ∈ (⊥ : Ideal R).comap (ι R) := by rw [hq]; exact hn
  rw [Ideal.mem_comap, Ideal.mem_bot] at this
  exact hn0 (ι_injective (by rw [this, map_zero]))

theorem ord_dvd_two_of_mem_Gsq {a : Kˣ} (ha : a ∈ Gsq R) {v : HeightOneSpectrum (𝓞 K)}
    (hv : Kept R v) : 2 ∣ ord v (a : K) := by
  obtain ⟨q, hqp, hq⟩ := hv
  have h1 : q.height = 1 := height_eq_one_of_ne_bot (ne_bot_of_comap_eq hq)
  obtain ⟨u, b, hab⟩ := ha q hqp h1
  have hu := val_unit_eq_one hq u
  have haK : (a : K) = ((u : localRing R q) : K) * (b : K) ^ 2 := by
    rw [hab]; simp
  have hu0 : ((u : localRing R q) : K) ≠ 0 := by
    intro h; rw [h, map_zero] at hu; simp at hu
  have hou : ord v ((u : localRing R q) : K) = 0 := by
    have := valuation_eq_exp_neg_ord v hu0
    rw [hu] at this
    have h2 : (exp (-ord v ((u : localRing R q) : K)) : ℤᵐ⁰) = exp 0 := by
      rw [← this]; simp
    have := exp_injective h2
    omega
  refine ⟨ord v (b : K), ?_⟩
  rw [haK, ord_mul v hu0 (pow_ne_zero 2 b.ne_zero), hou, ord_pow v b.ne_zero]
  push_cast; ring

theorem mem_of_val_le_one {x : K} (hx : ∀ v : HeightOneSpectrum (𝓞 K), Kept R v →
    v.valuation K x ≤ 1) : x ∈ R := by
  by_contra hxR
  let J : Ideal R :=
    { carrier := {r | (r : K) * x ∈ R}
      add_mem' := fun {a b} ha hb => by
        have := R.add_mem ha hb
        simpa [add_mul] using this
      zero_mem' := by simp
      smul_mem' := fun c r hr => by
        have := R.mul_mem c.2 hr
        simpa [mul_assoc] using this }
  have hJ : J ≠ ⊤ := by
    intro h
    have : (1 : R) ∈ J := by rw [h]; trivial
    exact hxR (by simpa [J] using this)
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  obtain ⟨n, d, hd, hnd⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdK : algebraMap (𝓞 K) K d ≠ 0 := by simpa using hd0
  have hdJ : ι R d ∈ J := by
    show ((ι R d : R) : K) * x ∈ R
    rw [coe_ι, ← hnd, mul_div_cancel₀ _ hdK]
    exact algebraMap_mem R n
  have hmb : m ≠ ⊥ := by
    intro h
    have := hJm hdJ
    rw [h, Ideal.mem_bot] at this
    exact hd0 (ι_injective (by rw [this, map_zero]))
  obtain ⟨v, hv⟩ := exists_v_of_ne_bot (q := m) hmb
  have hvx := hx v ⟨m, hm.isPrime, hv⟩
  obtain ⟨n', d', hnd'⟩ := exists_primeCompl_mul_eq_of_integer v x hvx
  have hd'J : ι R d' ∈ J := by
    show ((ι R d' : R) : K) * x ∈ R
    rw [coe_ι, mul_comm, hnd']
    exact algebraMap_mem R n'
  exact d'.2 ((mem_comap_iff hv d').1 (hJm hd'J))

end KLOS.MordellWeil.Weak.Cl2

end
