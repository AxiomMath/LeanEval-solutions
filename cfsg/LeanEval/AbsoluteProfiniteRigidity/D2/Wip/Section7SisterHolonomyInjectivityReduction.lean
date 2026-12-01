module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7SisterConcreteGenerators

@[expose] public section

/-!
# Reducing sister holonomy faithfulness to the free fibre

The difficult part of faithfulness is only the rank-two free fibre.  For
the explicit hyperbolic monodromy, a homomorphism out of the mapping-torus
group is injective as soon as its restriction to the fibre is injective.

Indeed, a kernel element centralizes the fibre after applying fibre
injectivity.  Its base exponent would therefore make a power of the
monodromy act trivially on fibre homology.  The previously computed trace
of every positive power of the monodromy rules this out unless the exponent
is zero, after which fibre injectivity finishes the argument.
-/

namespace Submission.Section7SisterHolonomyInjectivityReduction

open Submission.Section7SisterConcreteGenerators
open Submission.SisterBundleCyclicCovers
open Submission.SisterBundleMappingTorus

noncomputable section

/-- No positive power of the sister monodromy matrix is the identity. -/
theorem sisterMonodromy_pow_ne_one {n : ℕ} (hn : n ≠ 0) :
    sisterMonodromy ^ n ≠ 1 := by
  intro hpow
  have htrace : (sisterMonodromy ^ n).trace = (2 : ℤ) := by
    rw [hpow]
    norm_num [Matrix.trace_fin_two]
  rw [sisterMonodromy_trace] at htrace
  have habs := congrArg Int.natAbs htrace
  have hmag : traceMagnitude n = 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hlt : traceMagnitude 0 < traceMagnitude n :=
    traceMagnitude_strictMono (Nat.pos_of_ne_zero hn)
  simp [hmag] at hlt

/-- A power of the free-group monodromy which acts trivially on exponent
sums has exponent zero. -/
theorem sisterMonodromyAut_zpow_eq_zero_of_fibreExponent_fixed
    (k : ℤ)
    (hfixed : ∀ x : FibreGroup,
      fibreExponent ((sisterMonodromyAut ^ k) x) = fibreExponent x) :
    k = 0 := by
  have positive_case (n : ℕ)
      (hpos : ∀ x : FibreGroup,
        fibreExponent ((sisterMonodromyAut ^ n) x) = fibreExponent x) :
      n = 0 := by
    by_contra hn
    apply sisterMonodromy_pow_ne_one hn
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have hformula :=
      fibreExponent_sisterMonodromyAut_pow_apply n (fibreWord v)
    have hinvariant := congrArg Multiplicative.toAdd (hpos (fibreWord v))
    have hfix : Matrix.toLin' (sisterMonodromy ^ n) v = v := by
      calc
        Matrix.toLin' (sisterMonodromy ^ n) v =
            (fibreExponent
              ((sisterMonodromyAut ^ n) (fibreWord v))).toAdd := by
              rw [fibreExponent_fibreWord] at hformula
              exact hformula.symm
        _ = (fibreExponent (fibreWord v)).toAdd := hinvariant
        _ = v := fibreExponent_fibreWord v
    rw [Matrix.toLin'_apply] at hfix
    simpa only [Matrix.one_mulVec] using hfix
  cases k with
  | ofNat n =>
      have hpos : ∀ x : FibreGroup,
          fibreExponent ((sisterMonodromyAut ^ n) x) = fibreExponent x := by
        intro x
        simpa using hfixed x
      have hn : n = 0 := positive_case n hpos
      simp [hn]
  | negSucc n =>
      let m : ℕ := n + 1
      have hm : m ≠ 0 := by simp [m]
      have hpos : ∀ x : FibreGroup,
          fibreExponent ((sisterMonodromyAut ^ m) x) = fibreExponent x := by
        intro x
        have h := hfixed ((sisterMonodromyAut ^ m) x)
        rw [zpow_negSucc] at h
        simpa [m] using h.symm
      exact (hm (positive_case m hpos)).elim

/-- If a homomorphism from the sister mapping-torus group is injective on
the free fibre, every element of its kernel commutes with that fibre. -/
theorem kernel_element_commutes_fibre
    {H : Type*} [Group H] (f : CyclicCoverGroup 1 →* H)
    (hfibre : Function.Injective (f.comp SemidirectProduct.inl))
    {x : CyclicCoverGroup 1} (hx : f x = 1)
    (y : FibreGroup) :
    x * SemidirectProduct.inl y = SemidirectProduct.inl y * x := by
  let c : CyclicCoverGroup 1 :=
    x * SemidirectProduct.inl y * x⁻¹ *
      (SemidirectProduct.inl y)⁻¹
  have hfc : f c = 1 := by
    simp [c, hx]
  have hcright : c.right = 1 := by
    simp [c]
  have hc : SemidirectProduct.inl c.left = c := by
    apply SemidirectProduct.ext
    · simp
    · simpa using hcright.symm
  have hleft : c.left = 1 := by
    apply hfibre
    change f (SemidirectProduct.inl c.left) =
      f (SemidirectProduct.inl 1)
    rw [hc, hfc]
    simp
  have hc_one : c = 1 := by
    apply SemidirectProduct.ext
    · simpa using hleft
    · simpa using hcright
  apply eq_of_mul_inv_eq_one
  simpa only [c, mul_inv_rev, mul_assoc] using hc_one

/-- Consequently, a homomorphism out of the explicit sister
free-by-cyclic group is injective whenever its restriction to the free
fibre is injective. -/
theorem cyclicCoverHom_injective_of_fibre_injective
    {H : Type*} [Group H] (f : CyclicCoverGroup 1 →* H)
    (hfibre : Function.Injective (f.comp SemidirectProduct.inl)) :
    Function.Injective f := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply le_antisymm
  · intro x hx
    rw [Subgroup.mem_bot]
    have hxmap : f x = 1 := hx
    have hcomm (y : FibreGroup) :
        x * SemidirectProduct.inl y = SemidirectProduct.inl y * x :=
      kernel_element_commutes_fibre f hfibre hxmap y
    have hfixed : ∀ y : FibreGroup,
        fibreExponent ((sisterMonodromyAut ^ x.right.toAdd) y) =
          fibreExponent y := by
      intro y
      have hleft := congrArg SemidirectProduct.left (hcomm y)
      change x.left *
          ((sisterMonodromyAut ^ x.right.toAdd) y) =
        y * x.left at hleft
      have hexp := congrArg fibreExponent hleft
      have hexp' :
          fibreExponent x.left *
              fibreExponent ((sisterMonodromyAut ^ x.right.toAdd) y) =
            fibreExponent x.left * fibreExponent y := by
        simpa only [map_mul, mul_comm] using hexp
      exact mul_left_cancel hexp'
    have hk : x.right.toAdd = 0 :=
      sisterMonodromyAut_zpow_eq_zero_of_fibreExponent_fixed
        x.right.toAdd hfixed
    have hxright : x.right = 1 := by
      apply Multiplicative.toAdd.injective
      simpa using hk
    have hx_inl : SemidirectProduct.inl x.left = x := by
      apply SemidirectProduct.ext
      · simp
      · simpa using hxright.symm
    have hleft_one : x.left = 1 := by
      apply hfibre
      change f (SemidirectProduct.inl x.left) =
        f (SemidirectProduct.inl 1)
      rw [hx_inl, hxmap]
      simp
    apply SemidirectProduct.ext
    · simpa using hleft_one
    · simpa using hxright
  · exact bot_le

/-- Faithfulness of the concrete holonomy is reduced to the single
rank-two free-group injectivity problem. -/
theorem cyclicCoverToHolonomy_injective_of_fibre_injective
    (hfibre : Function.Injective
      (cyclicCoverToHolonomy.comp SemidirectProduct.inl)) :
    Function.Injective cyclicCoverToHolonomy :=
  cyclicCoverHom_injective_of_fibre_injective cyclicCoverToHolonomy hfibre

end

end Submission.Section7SisterHolonomyInjectivityReduction
