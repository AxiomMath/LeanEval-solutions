module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.RingTheory.Finiteness.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# Alternating sums of lengths (CS-E L1 / L3-algebra)

Length analogue of `EulerCharReduction.lean` / `EulerCharExact.lean`, over an arbitrary ring `R`.
A bounded cochain complex is encoded by `C : ℕ → Type*` and `d n : C n →ₗ[R] C (n+1)` with
`d (n+1) ∘ₗ d n = 0`.  With `flen R M = (Module.length R M).toNat`:

* `altSum_flen_cohom_eq`: `∑ (-1)ⁿ ℓ(Hⁿ) = ∑ (-1)ⁿ ℓ(Cⁿ)` for a bounded complex of finite length
  modules;
* `altSum_length_eq_zero_of_exact`: the alternating sum of lengths of a bounded exact sequence
  vanishes;
* `eulerChar_flen_additive_of_longExact`: additivity of `χ_ℓ` along a long exact sequence;
* `length_zmod_prime_pow`: `Module.length (ZMod (q^(k+1))) (ZMod (q^(k+1))) = k+1`;
* `altSum_length_homology_eq`: for a bounded complex of finite free `ZMod (q^(k+1))`-modules,
  `∑ (-1)ⁿ ℓ(Hⁿ) = (k+1) ∑ (-1)ⁿ rank Cⁿ`.
-/

@[expose] public section

open Module

namespace DirichletWeylBound.CharSum

section Generic

variable {R : Type*} [Ring R]

/-- Length as a natural number (junk value `0` for infinite length). -/
noncomputable def flen (R : Type*) [Ring R] (M : Type*) [AddCommGroup M] [Module R M] : ℕ :=
  (Module.length R M).toNat

variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]

/-- Additivity of `flen` along an exact sequence `0 → N → M → P → 0` with `M` of finite length. -/
theorem flen_eq_add_of_exact (f : N →ₗ[R] M) (g : M →ₗ[R] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (H : Function.Exact f g) (hM : IsFiniteLength R M) :
    flen R M = flen R N + flen R P := by
  have hN : IsFiniteLength R N := hM.of_injective (f := f) hf
  have hP : IsFiniteLength R P := hM.of_surjective (f := g) hg
  have h := Module.length_eq_add_of_exact f g hf hg H
  have h1 := Module.length_ne_top_iff.mpr hN
  have h2 := Module.length_ne_top_iff.mpr hP
  unfold flen
  rw [h, ENat.toNat_add h1 h2]

theorem flen_eq_add_quotient (Q : Submodule R M) (hM : IsFiniteLength R M) :
    flen R M = flen R Q + flen R (M ⧸ Q) :=
  flen_eq_add_of_exact Q.subtype Q.mkQ Q.injective_subtype Q.mkQ_surjective
    (LinearMap.exact_subtype_mkQ Q) hM

theorem flen_eq_add_ker_range (f : M →ₗ[R] N) (hM : IsFiniteLength R M) :
    flen R M = flen R (LinearMap.ker f) + flen R (LinearMap.range f) := by
  refine flen_eq_add_of_exact (LinearMap.ker f).subtype f.rangeRestrict
    (LinearMap.ker f).injective_subtype f.surjective_rangeRestrict ?_ hM
  rw [LinearMap.exact_iff]
  ext x
  simp

theorem flen_submodule_le (Q : Submodule R M) (hM : IsFiniteLength R M) :
    flen R Q ≤ flen R M := by
  have := flen_eq_add_quotient Q hM
  omega

theorem flen_eq_zero_of_subsingleton [Subsingleton M] : flen R M = 0 := by
  simp [flen]

@[simp] theorem flen_bot : flen R (⊥ : Submodule R M) = 0 := flen_eq_zero_of_subsingleton

variable (C : ℕ → Type*) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]

/-- Coboundaries in degree `n`: `0` in degree `0`, `im d_{n-1}` otherwise. -/
def cobdry (d : ∀ n, C n →ₗ[R] C (n + 1)) : ∀ n, Submodule R (C n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (d n)

/-- Cohomology `Hⁿ = ker dₙ / im dₙ₋₁` over a ring `R`. -/
abbrev cohom (d : ∀ n, C n →ₗ[R] C (n + 1)) (n : ℕ) : Type _ :=
  LinearMap.ker (d n) ⧸ (cobdry C d n).submoduleOf (LinearMap.ker (d n))

variable {C}

lemma cobdry_le_ker {d : ∀ n, C n →ₗ[R] C (n + 1)} (hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (n : ℕ) :
    cobdry C d n ≤ LinearMap.ker (d n) := by
  cases n with
  | zero => simp [cobdry]
  | succ n =>
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun (hd n) x

/-- The telescoping identity used for all alternating sums. -/
lemma altSum_tel (T : ℕ → ℤ) (h0 : T 0 = 0) (M : ℕ) :
    ∑ n ∈ Finset.range M, (-1 : ℤ) ^ n * (T n + T (n + 1)) = -(-1) ^ M * T M := by
  induction M with
  | zero => simp [h0]
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

section
variable {d : ∀ n, C n →ₗ[R] C (n + 1)} (hfin : ∀ n, IsFiniteLength R (C n))
include hfin

lemma flen_cohom (hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (n : ℕ) :
    (flen R (cohom C d n) : ℤ) =
      flen R (C n) - flen R (LinearMap.range (d n)) - flen R (cobdry C d n) := by
  have hk : IsFiniteLength R (LinearMap.ker (d n)) :=
    (hfin n).of_injective (f := (LinearMap.ker (d n)).subtype)
      (LinearMap.ker (d n)).injective_subtype
  have h1 := flen_eq_add_ker_range (d n) (hfin n)
  have h2 : flen R (LinearMap.ker (d n)) =
      flen R ((cobdry C d n).submoduleOf (LinearMap.ker (d n))) + flen R (cohom C d n) :=
    flen_eq_add_quotient ((cobdry C d n).submoduleOf (LinearMap.ker (d n))) hk
  have h3 : flen R ((cobdry C d n).submoduleOf (LinearMap.ker (d n))) = flen R (cobdry C d n) := by
    unfold flen
    rw [(Submodule.submoduleOfEquivOfLe (cobdry_le_ker hd n)).length_eq]
  omega

lemma flen_cobdry_eq_zero (_hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (N : ℕ) (hN : flen R (C N) = 0) :
    flen R (cobdry C d N) = 0 := by
  have := flen_submodule_le (cobdry C d N) (hfin N)
  omega

/-- `∑ (-1)ⁿ ℓ(Hⁿ) = ∑ (-1)ⁿ ℓ(Cⁿ)` for a bounded complex of finite length modules
(vanishing from degree `N` on). -/
theorem altSum_flen_cohom_eq (hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (N : ℕ)
    (hN : flen R (C N) = 0) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (cohom C d n) =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (C n) := by
  have tel := altSum_tel (fun n => (flen R (cobdry C d n) : ℤ))
    (by simp only [cobdry]; exact_mod_cast flen_bot) N
  have hT := flen_cobdry_eq_zero hfin hd N hN
  simp only [hT, Nat.cast_zero, mul_zero] at tel
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have key : ∀ n, (-1 : ℤ) ^ n * flen R (cohom C d n) - (-1 : ℤ) ^ n * flen R (C n) =
      -((-1 : ℤ) ^ n * ((flen R (cobdry C d n) : ℤ) + flen R (cobdry C d (n + 1)))) := by
    intro n
    have h := flen_cohom hfin hd n
    have h4 : cobdry C d (n + 1) = LinearMap.range (d n) := rfl
    rw [h4]
    rw [h]; ring
  simp only [key, Finset.sum_neg_distrib]
  rw [tel]; simp

/-- A bounded exact sequence `0 → C⁰ → C¹ → ⋯` of finite length modules (starting with an
injection, with `flen (C N) = 0`) has vanishing alternating sum of lengths. -/
theorem altSum_length_eq_zero_of_exact (hex : ∀ n, Function.Exact (d n) (d (n + 1)))
    (h0 : Function.Injective (d 0)) (N : ℕ) (hN : flen R (C N) = 0) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (C n) = 0 := by
  have hd : ∀ n, d (n + 1) ∘ₗ d n = 0 := fun n => (hex n).linearMap_comp_eq_zero
  have hc : ∀ n, flen R (cohom C d n) = 0 := by
    intro n
    have : Subsingleton (cohom C d n) := by
      rw [Submodule.Quotient.subsingleton_iff]
      cases n with
      | zero =>
        have hk : LinearMap.ker (d 0) = ⊥ := LinearMap.ker_eq_bot.mpr h0
        rw [hk]; exact Subsingleton.elim _ _
      | succ n =>
        have e : LinearMap.ker (d (n + 1)) = LinearMap.range (d n) := (hex n).linearMap_ker_eq
        rw [Submodule.submoduleOf_eq_top.mpr (by rw [e]; exact le_rfl)] 
    exact flen_eq_zero_of_subsingleton
  have := altSum_flen_cohom_eq hfin hd N hN
  simp only [hc, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at this
  exact this.symm

end

section LongExact

variable {A B C : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]
  [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]
  [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]

/-- Additivity of the length Euler characteristic along a bounded long exact sequence
`0 → A⁰ → B⁰ → C⁰ → A¹ → B¹ → ⋯`: `χ(B) = χ(A) + χ(C)`, where `χ(X) = ∑_{n<N} (-1)ⁿ ℓ(Xⁿ)`. -/
theorem eulerChar_flen_additive_of_longExact
    (hA' : ∀ n, IsFiniteLength R (A n)) (hB' : ∀ n, IsFiniteLength R (B n))
    (hC' : ∀ n, IsFiniteLength R (C n))
    (f : ∀ n, A n →ₗ[R] B n) (g : ∀ n, B n →ₗ[R] C n) (δ : ∀ n, C n →ₗ[R] A (n + 1))
    (hf0 : Function.Injective (f 0))
    (hAB : ∀ n, Function.Exact (f n) (g n)) (hBC : ∀ n, Function.Exact (g n) (δ n))
    (hCA : ∀ n, Function.Exact (δ n) (f (n + 1))) (N : ℕ)
    (hA : flen R (A N) = 0) (hB : flen R (B N) = 0) (hC : flen R (C N) = 0) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (B n) =
      ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (A n) +
        ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen R (C n) := by
  let T : ℕ → ℕ := fun
    | 0 => 0
    | n + 1 => flen R (LinearMap.range (δ n))
  have hT : ∀ n, (flen R (A n) : ℤ) = flen R (LinearMap.range (f n)) + T n := by
    intro n
    have := flen_eq_add_ker_range (f n) (hA' n)
    cases n with
    | zero =>
      have hk : LinearMap.ker (f 0) = ⊥ := LinearMap.ker_eq_bot.mpr hf0
      rw [hk, flen_bot] at this
      simp only [T]; omega
    | succ n =>
      have e : LinearMap.ker (f (n + 1)) = LinearMap.range (δ n) := (hCA n).linearMap_ker_eq
      rw [e] at this
      simp only [T]; omega
  have hBn : ∀ n, flen R (B n) =
      flen R (LinearMap.range (f n)) + flen R (LinearMap.range (g n)) := by
    intro n
    have := flen_eq_add_ker_range (g n) (hB' n)
    rw [(hAB n).linearMap_ker_eq] at this
    omega
  have hCn : ∀ n, flen R (C n) =
      flen R (LinearMap.range (g n)) + flen R (LinearMap.range (δ n)) := by
    intro n
    have := flen_eq_add_ker_range (δ n) (hC' n)
    rw [(hBC n).linearMap_ker_eq] at this
    omega
  have hTN : T N = 0 := by
    cases N with
    | zero => rfl
    | succ m =>
      have h := flen_submodule_le (LinearMap.range (δ m)) (hA' (m + 1))
      simp only [T]; omega
  have := altSum_tel (fun n => (T n : ℤ)) (by simp [T]) N
  simp only [hTN, Nat.cast_zero, mul_zero] at this
  rw [← sub_eq_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have key : ∀ n, (-1 : ℤ) ^ n * flen R (B n) -
      ((-1 : ℤ) ^ n * flen R (A n) + (-1 : ℤ) ^ n * flen R (C n)) =
      -((-1 : ℤ) ^ n * ((T n : ℤ) + T (n + 1))) := by
    intro n
    have h1 := hT n
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (hBn n)
    have h3 := congrArg (Nat.cast : ℕ → ℤ) (hCn n)
    push_cast at h2 h3
    have h4 : T (n + 1) = flen R (LinearMap.range (δ n)) := rfl
    rw [h4]
    linear_combination (-1 : ℤ) ^ n * (h2 - h1 - h3)
  simp only [key, Finset.sum_neg_distrib, this, neg_zero]

end LongExact

end Generic

section ZMod

open Module

/-- The length of `ℤ ⧸ (q^k)` over `ℤ` is `k` for `q` prime. -/
theorem length_int_quotient_pow (q k : ℕ) [hq : Fact q.Prime] :
    Module.length ℤ (ℤ ⧸ Ideal.span {((q : ℤ) ^ k)}) = k := by
  have hirr : Irreducible (q : ℤ) := (Nat.prime_iff_prime_int.mp hq.out).irreducible
  have hord : Ring.ord ℤ ((q : ℤ) ^ k) = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Ring.ord_mul ℤ (b := (q : ℤ)) (mem_nonZeroDivisors_of_ne_zero
        (by exact_mod_cast hq.out.ne_zero)), ih, Ring.ord_of_irreducible hirr]
      simp
  exact hord

/-- `ZMod (q^k)` has length `k` as a module over itself. -/
theorem length_zmod_prime_pow (q k : ℕ) [Fact q.Prime] :
    Module.length (ZMod (q ^ k)) (ZMod (q ^ k)) = k := by
  rw [← Module.length_eq_of_surjective (S := ℤ) (R := ZMod (q ^ k)) (M := ZMod (q ^ k))
    (fun x => by simpa using ZMod.intCast_surjective x)]
  have e : (ℤ ⧸ Ideal.span {(((q ^ k : ℕ)) : ℤ)}) ≃ₗ[ℤ] ZMod (q ^ k) :=
    (Int.quotientSpanNatEquivZMod (q ^ k)).toAddEquiv.toIntLinearEquiv
  rw [← e.length_eq]
  push_cast at *
  exact length_int_quotient_pow q k

section Homology

variable (q k : ℕ) [hq : Fact q.Prime]

private lemma fact_one_lt_pow : Fact (1 < q ^ (k + 1)) :=
  ⟨Nat.one_lt_pow (Nat.succ_ne_zero k) hq.out.one_lt⟩

/-- A finite free module over `ZMod (q^(k+1))` has length `(k+1) · rank`. -/
theorem length_free_zmod_prime_pow (M : Type*) [AddCommGroup M] [Module (ZMod (q ^ (k + 1))) M]
    [Module.Free (ZMod (q ^ (k + 1))) M] [Module.Finite (ZMod (q ^ (k + 1))) M] :
    Module.length (ZMod (q ^ (k + 1))) M =
      ((finrank (ZMod (q ^ (k + 1))) M * (k + 1) : ℕ) : ℕ∞) := by
  have := fact_one_lt_pow q k
  rw [Module.length_of_free_of_finite, length_zmod_prime_pow]
  push_cast; rfl

/-- **L1.** For a bounded complex `C⁰ → C¹ → ⋯` of finite free modules over `Λ = ZMod (q^(k+1))`
(`q` prime), `∑ (-1)ⁱ ℓ(Hⁱ C) = (k+1) · ∑ (-1)ⁱ rank Cⁱ`, the sums running over `i < N` where
`C N` has rank `0`. -/
theorem altSum_length_homology_eq {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module (ZMod (q ^ (k + 1))) (C n)] [∀ n, Module.Free (ZMod (q ^ (k + 1))) (C n)]
    [∀ n, Module.Finite (ZMod (q ^ (k + 1))) (C n)]
    (d : ∀ n, C n →ₗ[ZMod (q ^ (k + 1))] C (n + 1)) (hd : ∀ n, d (n + 1) ∘ₗ d n = 0) (N : ℕ)
    (hN : finrank (ZMod (q ^ (k + 1))) (C N) = 0) :
    ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * flen (ZMod (q ^ (k + 1))) (cohom C d n) =
      (k + 1) * ∑ n ∈ Finset.range N, (-1 : ℤ) ^ n * finrank (ZMod (q ^ (k + 1))) (C n) := by
  have hl : ∀ n, Module.length (ZMod (q ^ (k + 1))) (C n) ≠ ⊤ := fun n => by
    rw [length_free_zmod_prime_pow]; exact ENat.natCast_ne_top _
  have hfin : ∀ n, IsFiniteLength (ZMod (q ^ (k + 1))) (C n) := fun n =>
    Module.length_ne_top_iff.mp (hl n)
  have hf : ∀ n, flen (ZMod (q ^ (k + 1))) (C n) = finrank (ZMod (q ^ (k + 1))) (C n) * (k + 1) :=
    fun n => by unfold flen; rw [length_free_zmod_prime_pow]; rfl
  rw [altSum_flen_cohom_eq hfin hd N (by rw [hf, hN]; simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hf]; push_cast; ring

end Homology

end ZMod

end DirichletWeylBound.CharSum
