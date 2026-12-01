module

public import StacksFrontier.RingTheory.Depth.PrincipalDivisorDepthDimension
public import StacksFrontier.RingTheory.Depth.RingEquiv
public import StacksFrontier.RingTheory.Depth.Criteria
public import StacksFrontier.RingTheory.Depth.Nakayama
public import StacksFrontier.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Support

set_option maxSynthPendingDepth 3

/-!
# Local depth lemmas for `finite_notDepthOK`

Pure commutative algebra: if `A_p` has positive depth then `A_q` has depth `≥ 2` for all primes
`q ⊋ p` in a neighbourhood of `p` (inside `Spec A`). Used (together with the openness of the
regular locus) to prove `KLOS.Lsim.finite_notDepthOK`.
-/

@[expose] public noncomputable section

open IsLocalRing Module

universe u

namespace KLOS.Lsim.DepthAlg

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

/-- Over a Noetherian ring, finitely many ideals in a set `S` can be avoided simultaneously: there
is an element outside the prime `p` lying in every member of `S` that strictly contains `p`. -/
theorem exists_notMem_forall_mem (p : Ideal A) [p.IsPrime] (S : Set (Ideal A)) (hS : S.Finite) :
    ∃ s ∉ p, ∀ P ∈ S, p < P → s ∈ P := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, fun h => (Ideal.IsPrime.ne_top ‹_›) ((Ideal.eq_top_iff_one _).2 h), by simp⟩
  | @insert P S _ _ ih =>
    obtain ⟨s, hs, hsS⟩ := ih
    by_cases hP : p < P
    · obtain ⟨t, htP, htp⟩ := SetLike.exists_of_lt hP
      refine ⟨s * t, fun h => ?_, ?_⟩
      · rcases Ideal.IsPrime.mem_or_mem ‹p.IsPrime› h with h | h
        · exact hs h
        · exact htp h
      · intro Q hQ hpQ
        rcases Set.mem_insert_iff.1 hQ with rfl | hQ
        · exact Ideal.mul_mem_left _ _ htP
        · exact Ideal.mul_mem_right _ _ (hsS Q hQ hpQ)
    · refine ⟨s, hs, fun Q hQ hpQ => ?_⟩
      rcases Set.mem_insert_iff.1 hQ with rfl | hQ
      · exact absurd hpQ hP
      · exact hsS Q hQ hpQ

/-- A finite module whose associated primes do not contain `q` has depth `≥ 1` after localizing
at `q`. -/
theorem one_le_depth_localizedModule (M : Type u) [AddCommGroup M] [Module A M]
    [Module.Finite A M] (q : Ideal A) [q.IsPrime] (hq : q ∉ associatedPrimes A M) :
    1 ≤ Module.depth (Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q))
      (LocalizedModule.AtPrime q M) := by
  rw [Module.one_le_depth_iff_exists_isSMulRegular,
    Ideal.exists_mem_isSMulRegular_iff_forall_associatedPrimes_not_le _ _
      (associatedPrimes.finite _ _)]
  intro P hP hle
  have hPmax : P = maximalIdeal (Localization.AtPrime q) :=
    le_antisymm (le_maximalIdeal hP.isPrime.ne_top) hle
  have key := associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
    q.primeCompl (Localization.AtPrime q) (LocalizedModule.mkLinearMap q.primeCompl M)
  rw [← key] at hP
  apply hq
  have : Ideal.comap (algebraMap A (Localization.AtPrime q)) P = q := by
    rw [hPmax]; exact Localization.AtPrime.comap_maximalIdeal
  simpa [this] using hP

/-- **Local depth propagation.** If `A_p` has positive depth, there is `s ∉ p` such that `A_q` has
depth `≥ 2` for every prime `q ⊋ p` with `s ∉ q`. -/
theorem exists_notMem_two_le_depth (p : Ideal A) [p.IsPrime]
    (h : 1 ≤ Module.depth (Localization.AtPrime p) (maximalIdeal (Localization.AtPrime p))
      (Localization.AtPrime p)) :
    ∃ s ∉ p, ∀ (q : Ideal A) [q.IsPrime], p < q → s ∉ q →
      2 ≤ Module.depth (Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q))
        (Localization.AtPrime q) := by
  classical
  obtain ⟨x, hxm, hx⟩ := (Module.one_le_depth_iff_exists_isSMulRegular _).1 h
  obtain ⟨a, u, hau⟩ := IsLocalization.exists_mk'_eq p.primeCompl x
  have hxa : algebraMap A (Localization.AtPrime p) a =
      x * algebraMap A (Localization.AtPrime p) u := by
    rw [← hau, IsLocalization.mk'_spec]
  have hap : a ∈ p :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime p) p a).1
      (by rw [hxa]; exact Ideal.mul_mem_right _ _ hxm)
  have hreg_p : IsSMulRegular (Localization.AtPrime p) (algebraMap A (Localization.AtPrime p) a) := by
    rw [hxa]
    exact hx.mul (IsUnit.isSMulRegular _ (IsLocalization.map_units _ u))
  -- the kernel of multiplication by `a` is killed by a power of some `f ∉ p`
  let K : Submodule A A := LinearMap.ker (LinearMap.mulLeft A a)
  have hKsub : Subsingleton (LocalizedModule p.primeCompl K) := by
    rw [LocalizedModule.subsingleton_iff]
    rintro ⟨k, hk⟩
    have hk0 : a * k = 0 := hk
    have h1 : algebraMap A (Localization.AtPrime p) a * algebraMap A (Localization.AtPrime p) k
        = 0 := by rw [← map_mul, hk0, map_zero]
    have h2 : algebraMap A (Localization.AtPrime p) k = 0 :=
      hreg_p (by simpa using h1)
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl _ k).1 h2
    exact ⟨m, m.2, Subtype.ext (by simpa using hm)⟩
  obtain ⟨f, hfp, hfK⟩ := LocalizedModule.exists_subsingleton_away (M := K) p
  have hf : ∀ y : A, a * y = 0 → ∃ n : ℕ, f ^ n * y = 0 := by
    intro y hy
    rw [LocalizedModule.subsingleton_iff] at hfK
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hfK ⟨y, hy⟩
    exact ⟨n, by simpa using congrArg Subtype.val hn⟩
  -- avoid the associated primes of `A / a`
  obtain ⟨s', hs'p, hs'⟩ := exists_notMem_forall_mem p
    (associatedPrimes A (A ⧸ Ideal.span {a})) (associatedPrimes.finite _ _)
  refine ⟨f * s', fun hmem => ?_, ?_⟩
  · rcases Ideal.IsPrime.mem_or_mem ‹p.IsPrime› hmem with h | h
    · exact hfp h
    · exact hs'p h
  intro q hq hpq hsq
  have hfq : f ∉ q := fun h => hsq (Ideal.mul_mem_right _ _ h)
  have hs'q : s' ∉ q := fun h => hsq (Ideal.mul_mem_left _ _ h)
  have hqAss : q ∉ associatedPrimes A (A ⧸ Ideal.span {a}) := fun hass => hs'q (hs' q hass hpq)
  -- `a` is regular on `A_q`
  have key : ∀ z : Localization.AtPrime q,
      algebraMap A (Localization.AtPrime q) a * z = 0 → z = 0 := by
    intro z hz
    obtain ⟨y, t, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
    have h1 : algebraMap A (Localization.AtPrime q) (a * y) = 0 := by
      rw [map_mul, ← IsLocalization.mk'_spec (Localization.AtPrime q) y t, ← mul_assoc, hz,
        zero_mul]
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff q.primeCompl _ _).1 h1
    obtain ⟨n, hn⟩ := hf (m * y) (by rw [← hm]; ring)
    rw [IsLocalization.mk'_eq_zero_iff]
    refine ⟨⟨f ^ n * m, fun hmem => ?_⟩, by simpa [mul_assoc] using hn⟩
    rcases Ideal.IsPrime.mem_or_mem hq hmem with h | h
    · exact hfq (hq.mem_of_pow_mem n h)
    · exact m.2 h
  have hreg_q : IsSMulRegular (Localization.AtPrime q) (algebraMap A (Localization.AtPrime q) a) := by
    intro z1 z2 hz
    rw [← sub_eq_zero]
    exact key _ (by simpa [mul_sub, sub_eq_zero] using hz)
  have haq : algebraMap A (Localization.AtPrime q) a ∈ maximalIdeal (Localization.AtPrime q) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff _ q a).2 (hpq.le hap)
  have hdrop := (Module.depth_quotSMulTop_succ_eq_depth_and_exists_isRegular_append
    (maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)).1 _ haq hreg_q
  have h1 : 1 ≤ Module.depth (Localization.AtPrime q) (maximalIdeal (Localization.AtPrime q))
      (QuotSMulTop (algebraMap A (Localization.AtPrime q) a) (Localization.AtPrime q)) := by
    rw [← Stacks.RingTheory.PrincipalDivisorDepth.depth_localizedModule_quotient_eq a ⟨q, hq⟩]
    exact one_le_depth_localizedModule (A ⧸ Ideal.span {a}) q hqAss
  rw [← hdrop, one_add_one_eq_two.symm]
  exact add_le_add h1 le_rfl

end KLOS.Lsim.DepthAlg

end
