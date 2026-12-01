module

public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.NormalWeilDivisorInvertible
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.IntegralDivisorGeneration
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.Stalkwise
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.IdealSheafStalk
public import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

set_option maxSynthPendingDepth 3

/-!
# The ideal sheaf `𝒪_X(-m Z)` of a multiple of a prime divisor

For a prime divisor `Z` and `m : ℕ`, the ideal sheaf `positiveWeilIdeal (m • [Z])` is `𝓘_Z ^ m`;
it is principal at every point whose local ring is factorial, and `-(m • [Z])` has trivial
positive part.

The local computation `stalk_idealSheaf_isPrincipal_of_uniqueFactorizationMonoid` follows the
proof of the private lemma `affine_prime_height_one_gives_stalk_regular` of
`StacksDraft.AlgebraicGeometry.Divisors.EffectiveCartier.CodimensionOne` (AxiomMath/stacks-project).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order TopologicalSpace

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

open scoped Classical in
theorem smul_toWeilDivisor_val (Z : PrimeDivisor X) (m : ℤ) (Y : PrimeDivisor X) :
    (m • Z.toWeilDivisor).val Y = if Y = Z then m else 0 := by
  change m * Z.toWeilDivisor.val Y = _
  by_cases h : Y = Z
  · subst h; simp
  · rw [PrimeDivisor.toWeilDivisor_val_of_ne h, if_neg h, mul_zero]

/-- **`𝒪_X(-m Z) = 𝓘_Z ^ m`.** -/
theorem positiveWeilIdeal_smul (Z : PrimeDivisor X) (m : ℕ) :
    positiveWeilIdeal ((m : ℤ) • Z.toWeilDivisor) = Z.idealSheaf ^ m := by
  classical
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [positiveWeilIdeal_ideal, Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
  rw [Finset.prod_eq_single Z]
  · rw [smul_toWeilDivisor_val, if_pos rfl, Int.toNat_natCast]
  · intro Y _ hY
    rw [smul_toWeilDivisor_val, if_neg hY]
    simp
  · intro hZ
    rw [smul_toWeilDivisor_val, if_pos rfl, Int.toNat_natCast]
    by_cases hm : m = 0
    · subst hm; simp
    · refine ideal_pow_eq_one_of_supportSet_inter_not_nonempty _ U (fun hne => hZ ?_) m
      rw [Set.Finite.mem_toFinset]
      refine ⟨?_, hne⟩
      rw [smul_toWeilDivisor_val, if_pos rfl]
      exact_mod_cast hm

/-- The ideal sheaf of `m • [Z]` is the unit ideal outside `Z`. -/
theorem stalk_positiveWeilIdeal_smul_eq_top (Z : PrimeDivisor X) (m : ℕ) {x : X}
    (hx : x ∉ Z.support) :
    IdealSheafData.stalk (positiveWeilIdeal ((m : ℤ) • Z.toWeilDivisor)) x = ⊤ := by
  rw [positiveWeilIdeal_smul, IdealSheafData.stalk_pow,
    IdealSheafData.stalk_eq_top_of_notMem_support _ hx, Ideal.top_pow]

/-- The stalk of the ideal sheaf of `m • [Z]` is the `m`-th power of the stalk of `𝓘_Z`. -/
theorem stalk_positiveWeilIdeal_smul (Z : PrimeDivisor X) (m : ℕ) (z : X) :
    IdealSheafData.stalk (positiveWeilIdeal ((m : ℤ) • Z.toWeilDivisor)) z =
      IdealSheafData.stalk Z.idealSheaf z ^ m := by
  rw [positiveWeilIdeal_smul, IdealSheafData.stalk_pow]

/-- The ideal sheaf of the positive part of `-(m • [Z])` is the unit ideal. -/
theorem positiveWeilIdeal_neg_smul (Z : PrimeDivisor X) (m : ℕ) :
    positiveWeilIdeal (-((m : ℤ) • Z.toWeilDivisor)) = ⊤ := by
  classical
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [positiveWeilIdeal_ideal, Scheme.IdealSheafData.ideal_top]
  change _ = (⊤ : _root_.Ideal _)
  rw [← Ideal.one_eq_top]
  refine Finset.prod_eq_one fun Y _ => ?_
  have : (-((m : ℤ) • Z.toWeilDivisor)).val Y = -((m : ℤ) • Z.toWeilDivisor).val Y := rfl
  rw [this, smul_toWeilDivisor_val]
  split_ifs <;> simp

/-- **A prime divisor is principal at a factorial point.** -/
theorem stalk_idealSheaf_isPrincipal_of_uniqueFactorizationMonoid (Z : PrimeDivisor X) (z : X)
    (hz : z ∈ Z.support) (hUFD : UniqueFactorizationMonoid (X.presheaf.stalk z)) :
    (IdealSheafData.stalk Z.idealSheaf z).IsPrincipal := by
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := z) trivial
  set ξ := Z.genericPoint with hξ
  have hξz : ξ ⤳ z := specializes_iff_mem_closure.mpr (Z.support_eq_closure ▸ hz)
  have hξW : ξ ∈ W := hξz.mem_open W.isOpen hzW
  let U : X.affineOpens := ⟨W, hW⟩
  have hcomp : Stacks.Chow.integralComponentAt ξ = Z.idealSheaf :=
    Stacks.Chow.integralComponentAt_genericPointOf Z.idealSheaf Z.integral
  set p := hW.primeIdealOf ⟨ξ, hξW⟩ with hp
  set q := hW.primeIdealOf ⟨z, hzW⟩ with hq
  have hI : Z.idealSheaf.ideal U = p.asIdeal := by
    calc Z.idealSheaf.ideal U = (Stacks.Chow.integralComponentAt ξ).ideal U :=
          congrArg (fun I => Scheme.IdealSheafData.ideal I U) hcomp.symm
      _ = p.asIdeal := Stacks.Divisors.ideal_vanishingIdeal_closure_singleton ξ U hW hξW
  have hpq : p.asIdeal ≤ q.asIdeal := by
    have hzero := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := U) hzW).1 hz
    intro s hs
    have hex : z ∉ X.basicOpen s :=
      (X.mem_zeroLocus_iff _ _).1 hzero s (by rw [hI]; exact hs)
    by_contra hnot
    apply hex
    have hqz : hW.fromSpec q = z := hW.fromSpec_primeIdealOf ⟨z, hzW⟩
    rw [← hqz]
    change (q : Spec Γ(X, W)) ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [hW.fromSpec_preimage_basicOpen]
    exact hnot
  have hheight : p.asIdeal.height = 1 := by
    let := X.presheaf.algebra_section_stalk ⟨ξ, hξW⟩
    have h := (hW.isLocalization_stalk ⟨ξ, hξW⟩).ringKrullDim_eq_height
    rw [ringKrullDim_stalk_eq_coheight, Z.coheight_genericPoint] at h
    exact_mod_cast h.symm
  -- localize at `q`
  let R := Γ(X, W)
  let S := X.presheaf.stalk z
  let _ : Algebra R S := X.presheaf.algebra_section_stalk ⟨z, hzW⟩
  have hloc : IsLocalization.AtPrime S q.asIdeal := hW.isLocalization_stalk ⟨z, hzW⟩
  let _ : IsLocalization q.asIdeal.primeCompl S := hloc
  have hdisj : Disjoint (q.asIdeal.primeCompl : Set R) (p.asIdeal : Set R) := by
    refine Set.disjoint_left.mpr ?_
    intro r hrq hrp
    exact hrq (hpq hrp)
  let J : _root_.Ideal S := _root_.Ideal.map (algebraMap R S) p.asIdeal
  have hJprime : J.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.asIdeal.primeCompl S p.asIdeal p.2 hdisj
  have hheightJ : J.height = 1 := by
    rw [IsLocalization.height_map_of_disjoint q.asIdeal.primeCompl p.asIdeal hdisj, hheight]
  let _ : UniqueFactorizationMonoid S := hUFD
  let _ : IsDomain S := (isDomain_iff_cancelMulZero_and_nontrivial S).2
    ⟨inferInstance, inferInstance⟩
  have hstalk : IdealSheafData.stalk Z.idealSheaf z = J := by
    rw [AlgebraicGeometry.IdealSheafData.stalk_eq_map_germ Z.idealSheaf z U hzW, hI]
    rfl
  rw [hstalk]
  exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hheightJ

variable [IsIntegral X] [IsNormal X]

/-- `𝓞_X(-m Z)` is invertible at every point whose local ring is factorial. -/
theorem mem_weilDivisorInvertibleOpen_of_uniqueFactorizationMonoid (Z : PrimeDivisor X) (m : ℕ)
    (z : X) (hz : UniqueFactorizationMonoid (X.presheaf.stalk z)) :
    z ∈ weilDivisorInvertibleOpen ((m : ℤ) • Z.toWeilDivisor) ⊓
      weilDivisorInvertibleOpen (-((m : ℤ) • Z.toWeilDivisor)) := by
  refine ⟨IdealSheafData.mem_principalOpen_of_stalk_isPrincipal _ ?_,
    IdealSheafData.mem_principalOpen_of_stalk_isPrincipal _ ?_⟩
  · rw [stalk_positiveWeilIdeal_smul]
    by_cases hzZ : z ∈ Z.support
    · obtain ⟨a, ha⟩ := stalk_idealSheaf_isPrincipal_of_uniqueFactorizationMonoid Z z hzZ hz
      refine ⟨⟨a ^ m, ?_⟩⟩
      rw [ha]
      exact Ideal.span_singleton_pow a m
    · rw [IdealSheafData.stalk_eq_top_of_notMem_support _ hzZ, Ideal.top_pow]
      exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
  · rw [positiveWeilIdeal_neg_smul, (IdealSheafData.stalk_eq_top_iff_notMem_support _ z).2]
    · exact ⟨⟨1, Ideal.span_singleton_one.symm⟩⟩
    · rw [Scheme.IdealSheafData.support_top]
      intro h
      simpa using (SetLike.mem_coe.mpr h : z ∈ ((⊥ : Closeds X) : Set X))

end KLOS

end
