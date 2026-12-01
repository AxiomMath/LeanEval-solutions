module

public import Mathlib.Algebra.Algebra.IsSimpleRing
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Invariant.Galois
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Primes over a prime: bound by the degree

Part of leaf 6 of the splitting argument. For an integral extension of domains `A → B` with `A`
integrally closed and fraction fields `K ⊆ L`, the number of primes of `B` over a prime `p` of `A`
is at most `[L : K]`. The proof embeds `L` into a finite normal extension `M`, shows the
Galois group acts transitively on primes up to purely inseparable fixed points, and counts.

## Main results
* `KLOS.Split.L6.exists_pow_mem_of_fixed` : Galois-fixed points of a normal extension are purely inseparable
  over the base.
* `KLOS.Split.L6.exists_smul_of_under_eq_of_pow` : weak transitivity of a finite group on primes over `p`.
* `KLOS.Split.L6.ncard_le_of_action` : abstract counting bound for primes under a group action.
* `KLOS.Split.L6.exists_normal_cover` : a finite extension embeds in a finite normal one.
* `KLOS.Split.L6.ncard_primesOver_le_finrank` : the number of primes of `B` over `p` is at most
  `Module.finrank K L`.
-/

@[expose] public noncomputable section

open scoped Pointwise nonZeroDivisors

namespace KLOS.Split.L6

universe u

/-- Fixed points of the automorphism group of a normal extension are purely inseparable. -/
theorem exists_pow_mem_of_fixed {K M : Type*} [Field K] [Field M] [Algebra K M] [Normal K M]
    (q : ℕ) [ExpChar K q] (x : M) (hx : ∀ σ : M ≃ₐ[K] M, σ x = x) :
    ∃ n : ℕ, x ^ q ^ n ∈ (algebraMap K M).range := by
  classical
  rw [← minpoly.natSepDegree_eq_one_iff_pow_mem q,
    Polynomial.natSepDegree_eq_of_splits (minpoly K x) (Normal.splits ‹_› x)]
  rw [Finset.card_eq_one]
  refine ⟨x, ?_⟩
  ext y
  simp only [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
  constructor
  · rintro ⟨-, hy⟩
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root (K := K) (L := M) (x := y) (y := x)
      (Algebra.IsAlgebraic.isAlgebraic x) hy
    exact σ.injective (hσ.trans (hx σ).symm)
  · rintro rfl
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval K y⟩

/-- Transitivity of a finite group on primes over a given prime, assuming fixed points have a
power in the base. -/
theorem exists_smul_of_under_eq_of_pow {A B G : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    (hfix : ∀ b : B, (∀ g : G, g • b = b) →
      ∃ (n : ℕ) (a : A), 0 < n ∧ algebraMap A B a = b ^ n)
    (P Q : Ideal B) [hP : P.IsPrime] [hQ : Q.IsPrime] (hPQ : P.under A = Q.under A) :
    ∃ g : G, Q = g • P := by
  cases nonempty_fintype G
  have : ∀ (P Q : Ideal B) [P.IsPrime] [Q.IsPrime], P.under A = Q.under A →
      ∃ g ∈ (⊤ : Finset G), Q ≤ g • P := by
    intro P Q hP hQ hPQ
    rw [← Ideal.subset_union_prime 1 1 (fun _ _ _ _ ↦ hP.smul _)]
    intro b hb
    suffices h : ∃ g ∈ Finset.univ, g • b ∈ P by
      obtain ⟨g, -, hg⟩ := h
      apply Set.mem_biUnion (Finset.mem_univ g⁻¹) (Ideal.mem_inv_pointwise_smul_iff.mpr hg)
    obtain ⟨n, a, hn, ha⟩ := hfix (∏ g : G, g • b) (Finset.smul_prod_perm b)
    have key : ∀ R : Ideal B, R.IsPrime → ((∏ g : G, g • b) ∈ R ↔ a ∈ R.under A) := by
      intro R hR
      rw [Ideal.under_def, Ideal.mem_comap, ha]
      exact (hR.pow_mem_iff_mem n hn).symm
    rw [← hP.prod_mem_iff, key P hP, hPQ, ← key Q hQ, hQ.prod_mem_iff]
    exact ⟨1, Finset.mem_univ 1, (one_smul G b).symm ▸ hb⟩
  obtain ⟨g, -, hg⟩ := this P Q hPQ
  obtain ⟨g', -, hg'⟩ := this Q (g • P) ((P.under_smul A g).trans hPQ).symm
  exact ⟨g, le_antisymm hg (smul_eq_of_le_smul (hg.trans hg') ▸ hg')⟩

/-- Abstract counting: if `G` acts transitively (in the weak sense) on primes of `C` over `p`,
then the number of primes of `B` over `p` is bounded by the cardinality of any finite type `X`
through which the contraction `g ↦ (g • Q₀) ∩ B` factors. -/
theorem ncard_le_of_action {A B C X G : Type*} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C] [Algebra.IsIntegral B C]
    (hinj : Function.Injective (algebraMap B C))
    [Group G] [Finite G] [MulSemiringAction G C] [SMulCommClass G A C]
    (hfix : ∀ c : C, (∀ g : G, g • c = c) →
      ∃ (n : ℕ) (a : A), 0 < n ∧ algebraMap A C a = c ^ n)
    (p : Ideal A) (Q0 : Ideal C) [Q0.IsPrime] (hQ0 : Q0.under A = p)
    [Finite X] (κ : G → X)
    (hκ : ∀ g g', κ g = κ g' → ∀ b, g⁻¹ • algebraMap B C b = g'⁻¹ • algebraMap B C b) :
    {q : Ideal B | q.IsPrime ∧ q.comap (algebraMap A B) = p}.ncard ≤ Nat.card X := by
  classical
  let F : G → Ideal B := fun g => (g • Q0).comap (algebraMap B C)
  have hF : ∀ g g', κ g = κ g' → F g = F g' := by
    intro g g' h
    ext b
    simp only [F, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hκ g g' h b]
  have hsub : {q : Ideal B | q.IsPrime ∧ q.comap (algebraMap A B) = p} ⊆ Set.range F := by
    rintro P ⟨hP, hPp⟩
    obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P (⊥ : Ideal C)
      (by
        rw [Ideal.under_def, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot _).1 hinj]
        exact bot_le)
    have hQp : Q.under A = p := by
      show Ideal.comap (algebraMap A C) Q = p
      rw [IsScalarTower.algebraMap_eq A B C, ← Ideal.comap_comap]
      exact (congrArg (Ideal.comap (algebraMap A B)) hQP).trans hPp
    obtain ⟨g, hg⟩ := exists_smul_of_under_eq_of_pow (A := A) (G := G) hfix Q0 Q
      (hQ0.trans hQp.symm)
    exact ⟨g, by simp only [F, ← hg]; exact hQP⟩
  let R : Set X := Set.range κ
  let F' : X → Ideal B := fun x => if h : ∃ g, κ g = x then F h.choose else ⊥
  have hF' : F = F' ∘ κ := by
    funext g
    have h : ∃ g', κ g' = κ g := ⟨g, rfl⟩
    simp only [Function.comp, F', dif_pos h]
    exact (hF _ _ h.choose_spec).symm
  have hrange : Set.range F = F' '' R := by
    rw [hF', Set.range_comp]
  have hRfin : R.Finite := Set.toFinite _
  calc _ ≤ (Set.range F).ncard := Set.ncard_le_ncard hsub (by rw [hrange]; exact hRfin.image _)
    _ ≤ R.ncard := by rw [hrange]; exact Set.ncard_image_le hRfin
    _ ≤ Nat.card X := by
        rw [← Set.ncard_univ]; exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)

/-- The main estimate, once a finite normal extension `M/K` containing `L` is given. -/
theorem ncard_primesOver_le_aux {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [FaithfulSMul A B]
    (p : Ideal A) [p.IsPrime] {K L M : Type*} [Field K] [Field L] [Field M]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [Algebra K M] [Normal K M] [FiniteDimensional K M] [FiniteDimensional K L]
    (ι : L →ₐ[K] M) :
    {q : Ideal B | q.IsPrime ∧ q.comap (algebraMap A B) = p}.ncard ≤ Module.finrank K L := by
  letI : Algebra A M := ((algebraMap K M).comp (algebraMap A K)).toAlgebra
  haveI : IsScalarTower A K M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hAM : ∀ a, ι (algebraMap A L a) = algebraMap A M a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A K L, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
  haveI : Algebra.IsAlgebraic K M := inferInstance
  haveI : IsFractionRing (integralClosure A M) M :=
    integralClosure.isFractionRing_of_finite_extension K M
  set C := integralClosure A M with hC
  letI : MulSemiringAction Gal(M/K) C := IsIntegralClosure.MulSemiringAction A K M C
  have hsmul : ∀ (g : Gal(M/K)) (c : C), ((g • c : C) : M) = g (c : M) := fun g c => by
    exact algebraMap_galRestrictHom_apply A K M C g c
  haveI : SMulCommClass Gal(M/K) A C := ⟨fun g a c => by
    apply Subtype.ext
    simp only [hsmul, Subalgebra.coe_smul]
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    congr 1
    exact g.commutes (algebraMap A K a)⟩
  have hfix : ∀ c : C, (∀ g : Gal(M/K), g • c = c) →
      ∃ (n : ℕ) (a : A), 0 < n ∧ algebraMap A C a = c ^ n := by
    intro c hc
    obtain ⟨q, hq⟩ := ExpChar.exists K
    obtain ⟨n, k, hk⟩ := exists_pow_mem_of_fixed (K := K) q (c : M)
      (fun σ => by rw [← hsmul, hc])
    have hint : IsIntegral A (algebraMap K M k) := by
      rw [hk]; exact c.2.pow _
    rw [isIntegral_algebraMap_iff] at hint
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hint
    refine ⟨q ^ n, a, pow_pos (expChar_pos K q) n, Subtype.ext ?_⟩
    change algebraMap A M a = (c : M) ^ q ^ n
    rw [← hk, ← ha]
    rfl
  have hint : ∀ b : B, algebraMap B L b ∈ integralClosure A L := fun b =>
    (Algebra.IsIntegral.isIntegral (R := A) b).map (IsScalarTower.toAlgHom A B L)
  let φ : B →+* C := RingHom.codRestrict (ι.toRingHom.comp (algebraMap B L)) C (fun b => by
    have := (hint b).map (ι.restrictScalars A)
    exact this)
  have hφ : ∀ b, ((φ b : C) : M) = ι (algebraMap B L b) := fun b => rfl
  letI : Algebra B C := φ.toAlgebra
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun a => by
    apply Subtype.ext
    change algebraMap A M a = ι (algebraMap B L (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B L, hAM])
  haveI : Algebra.IsIntegral B C := Algebra.IsIntegral.tower_top A
  have hinj : Function.Injective (algebraMap B C) := by
    intro x y hxy
    have : ι (algebraMap B L x) = ι (algebraMap B L y) := congrArg Subtype.val hxy
    exact IsFractionRing.injective B L (ι.injective this)
  haveI : FaithfulSMul A C := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y hxy
    have : algebraMap A M x = algebraMap A M y := congrArg Subtype.val hxy
    rw [← hAM, ← hAM] at this
    have hAL : Function.Injective (algebraMap A L) := by
      rw [IsScalarTower.algebraMap_eq A K L]
      exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
    exact hAL (ι.injective this)
  obtain ⟨Q0, hQ0⟩ := (Ideal.nonempty_primesOver (R := A) (S := C) p)
  haveI : Q0.IsPrime := hQ0.1
  have hQ0p : Q0.under A = p := hQ0.2.over.symm
  let κ : Gal(M/K) → (L →ₐ[K] M) := fun g => ((g⁻¹ : Gal(M/K)) : M →ₐ[K] M).comp ι
  refine (ncard_le_of_action (A := A) (B := B) (C := C) (X := L →ₐ[K] M) (G := Gal(M/K))
    hinj hfix p Q0 hQ0p κ ?_).trans (card_algHom_le_finrank K L M)
  intro g g' h b
  apply Subtype.ext
  rw [hsmul, hsmul]
  change g⁻¹ ((φ b : C) : M) = g'⁻¹ ((φ b : C) : M)
  rw [hφ]
  exact congrArg (fun f : L →ₐ[K] M => f (algebraMap B L b)) h

/-- A finite extension embeds into a finite normal extension. -/
theorem exists_normal_cover (K : Type u) (L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] :
    ∃ (M : Type u) (_ : Field M) (_ : Algebra K M),
      Normal K M ∧ FiniteDimensional K M ∧ Nonempty (L →ₐ[K] M) := by
  let Ω := AlgebraicClosure K
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  refine ⟨IntermediateField.normalClosure K L Ω, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨(normalClosure.algHomEquiv K L Ω).symm φ⟩⟩

theorem ncard_primesOver_le_finrank {A B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B] [FaithfulSMul A B]
    (p : Ideal A) [p.IsPrime] {K L : Type*} [Field K] [Field L] [Algebra A K] [IsFractionRing A K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [IsScalarTower A B L] :
    {q : Ideal B | q.IsPrime ∧ q.comap (algebraMap A B) = p}.ncard ≤ Module.finrank K L := by
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  haveI : Module.Finite K L := Module.Finite.of_isLocalization A B A⁰ (Rₚ := K) (Sₚ := L)
  obtain ⟨M, _, _, _, _, ⟨ι⟩⟩ := exists_normal_cover K L
  exact ncard_primesOver_le_aux p ι

end KLOS.Split.L6

end
