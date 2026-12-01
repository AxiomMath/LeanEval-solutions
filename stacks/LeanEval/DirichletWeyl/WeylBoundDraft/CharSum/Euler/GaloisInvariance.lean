module

public import LeanEval.DirichletWeyl.WeylBoundDraft.CharSum.ExpPoly
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E S-G: Galois invariance of the total multiplicity (notes/CS-E3.md §2.3)

A sequence `S : ℕ → ℂ` is an *exponential polynomial with total multiplicity `c`*
(`IsExpPolyMult S c`) if `S n = ∑ j, m j * α j ^ n` for `n ≥ 1`, with `α j ≠ 0`, `m j ∈ ℤ`,
`∑ m j = c`.

* `IsExpPolyMult.unique`: the total multiplicity is well defined (from `expPoly_coeff_eq`);
* `IsAlgExpPolyMult` : the same with all `α j` algebraic over `ℚ` (e.g. Frobenius eigenvalues);
* `IsAlgExpPolyMult.map_hom`: if `S` takes values in a subfield `K ⊆ ℂ` algebraic over `ℚ`
  and `σ : K →+* ℂ`, then `σ ∘ S` is again an exponential polynomial with the same total
  multiplicity (`σ` is extended to the algebraic closure of `ℚ` in `ℂ` by `IsAlgClosed.lift`;
  extending to all of `ℂ` is not needed, and is false in general for `K` of large
  transcendence codimension).
* `IsAlgExpPolyMult.totalMult_eq_of_galois`: the application form (`S_n(u·a) = σ_u (S_n(a))`).
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

/-- `S` is an exponential polynomial with total multiplicity `c`. -/
def IsExpPolyMult (S : ℕ → ℂ) (c : ℤ) : Prop :=
  ∃ (d : ℕ) (m : Fin d → ℤ) (α : Fin d → ℂ), (∀ j, α j ≠ 0) ∧
    (∀ n : ℕ, 1 ≤ n → S n = ∑ j, (m j : ℂ) * α j ^ n) ∧ ∑ j, m j = c

/-- Same as `IsExpPolyMult`, with all the bases `α j` algebraic over `ℚ`. -/
def IsAlgExpPolyMult (S : ℕ → ℂ) (c : ℤ) : Prop :=
  ∃ (d : ℕ) (m : Fin d → ℤ) (α : Fin d → ℂ), (∀ j, α j ≠ 0) ∧ (∀ j, IsAlgebraic ℚ (α j)) ∧
    (∀ n : ℕ, 1 ≤ n → S n = ∑ j, (m j : ℂ) * α j ^ n) ∧ ∑ j, m j = c

theorem IsAlgExpPolyMult.isExpPolyMult {S : ℕ → ℂ} {c : ℤ} (h : IsAlgExpPolyMult S c) :
    IsExpPolyMult S c := by
  obtain ⟨d, m, α, h0, -, h1, h2⟩ := h
  exact ⟨d, m, α, h0, h1, h2⟩

/-- The sum of the integer multiplicities equals the sum over distinct values of the fibre sums. -/
private theorem sum_eq_sum_fiber {d : ℕ} (m : Fin d → ℤ) (α : Fin d → ℂ) (T : Finset ℂ)
    (hT : ∀ j, α j ∈ T) :
    ∑ j, m j = ∑ v ∈ T, ∑ j ∈ Finset.univ.filter (fun j => α j = v), m j := by
  classical
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := T) (g := α)
    (fun j _ => hT j) m).symm

/-- **Well-definedness of the total multiplicity.** -/
theorem IsExpPolyMult.unique {S : ℕ → ℂ} {c c' : ℤ} (h : IsExpPolyMult S c)
    (h' : IsExpPolyMult S c') : c = c' := by
  classical
  obtain ⟨d, m, α, hα, hS, rfl⟩ := h
  obtain ⟨e, b, β, hβ, hS', rfl⟩ := h'
  set T : Finset ℂ := Finset.univ.image α ∪ Finset.univ.image β with hT
  rw [sum_eq_sum_fiber m α T (fun j => by simp [hT]),
    sum_eq_sum_fiber b β T (fun j => by simp [hT])]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv0 : v ≠ 0 := by
    rcases Finset.mem_union.1 hv with h | h
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact hα j
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h; exact hβ j
  have := expPoly_coeff_eq (fun j => (m j : ℂ)) α (fun j => (b j : ℂ)) β
    (fun n hn => (hS n hn).symm.trans (hS' n hn)) v hv0
  exact_mod_cast this

/-- Extension of an embedding `σ : K →+* ℂ` of a subfield `K ⊆ ℂ` algebraic over `ℚ` to the
algebraic closure of `ℚ` in `ℂ`. -/
theorem exists_extend_algebraicClosure (K : Subfield ℂ) (hK : ∀ x ∈ K, IsAlgebraic ℚ x)
    (σ : K →+* ℂ) :
    ∃ τ : algebraicClosure ℚ ℂ →+* ℂ, ∀ (x : ℂ) (hx : x ∈ K),
      τ ⟨x, (mem_algebraicClosure_iff).2 (hK x hx)⟩ = σ ⟨x, hx⟩ := by
  let : Algebra K (algebraicClosure ℚ ℂ) :=
    RingHom.toAlgebra
      { toFun := fun x => ⟨x.1, (mem_algebraicClosure_iff).2 (hK x.1 x.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  let : Algebra K ℂ := σ.toAlgebra
  have : Algebra.IsAlgebraic K (algebraicClosure ℚ ℂ) := by
    have : IsScalarTower ℚ K (algebraicClosure ℚ ℂ) :=
      IsScalarTower.of_algebraMap_eq fun q => by
        apply Subtype.ext; simp [RingHom.algebraMap_toAlgebra]
    have hq : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
    exact Algebra.IsAlgebraic.tower_top (K := ℚ) K
  refine ⟨(IsAlgClosed.lift : algebraicClosure ℚ ℂ →ₐ[K] ℂ).toRingHom, fun x hx => ?_⟩
  have := (IsAlgClosed.lift : algebraicClosure ℚ ℂ →ₐ[K] ℂ).commutes ⟨x, hx⟩
  exact this

/-- **Galois invariance of the total multiplicity.** Let `K ⊆ ℂ` be a subfield algebraic over `ℚ`
(e.g. `ℚ(ζ_N)`), `σ : K →+* ℂ` a field homomorphism (e.g. an automorphism of `K`), `S` a sequence
with values in `K` which is an exponential polynomial with algebraic bases (Frobenius
eigenvalues) and integer multiplicities, of total multiplicity `c`. Then `n ↦ σ (S n)` is again
such an exponential polynomial, with the same total multiplicity `c`. -/
theorem IsAlgExpPolyMult.map_hom {S T : ℕ → ℂ} {c : ℤ} (K : Subfield ℂ)
    (hK : ∀ x ∈ K, IsAlgebraic ℚ x) (σ : K →+* ℂ) (hS : ∀ n, S n ∈ K)
    (hT : ∀ n, T n = σ ⟨S n, hS n⟩) (h : IsAlgExpPolyMult S c) :
    IsAlgExpPolyMult T c := by
  obtain ⟨τ, hτ⟩ := exists_extend_algebraicClosure K hK σ
  obtain ⟨d, m, α, h0, h1, h2, h3⟩ := h
  have hmem : ∀ j, α j ∈ algebraicClosure ℚ ℂ := fun j => (mem_algebraicClosure_iff).2 (h1 j)
  refine ⟨d, m, fun j => τ ⟨α j, hmem j⟩, fun j => ?_, fun j => ?_, fun n hn => ?_, h3⟩
  · intro h
    have := (map_eq_zero_iff τ τ.injective).1 h
    exact h0 j (congrArg Subtype.val this)
  · have hq : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
    exact IsAlgebraic.algHom (τ : _ →+* _).toRatAlgHom (hq.isAlgebraic
      (⟨α j, hmem j⟩ : algebraicClosure ℚ ℂ))
  · rw [hT n, ← hτ (S n) (hS n)]
    have : (⟨S n, (mem_algebraicClosure_iff).2 (hK _ (hS n))⟩ : algebraicClosure ℚ ℂ) =
        ∑ j, (m j : algebraicClosure ℚ ℂ) * ⟨α j, hmem j⟩ ^ n := by
      apply Subtype.ext
      simpa using h2 n hn
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    simp

/-- **Application form.** For `a` and `u` coprime to `N`: if `S_u n = σ_u (S_a n)` for the
Galois action `σ_u` on `K = ℚ(ζ_N)`, then `S_u` and `S_a` have the same total multiplicity.
(Here the hypotheses are phrased for an arbitrary `σ : K →+* ℂ`.) -/
theorem IsAlgExpPolyMult.totalMult_eq_of_galois {Sa Su : ℕ → ℂ} {c c' : ℤ} (K : Subfield ℂ)
    (hK : ∀ x ∈ K, IsAlgebraic ℚ x) (σ : K →+* ℂ) (hS : ∀ n, Sa n ∈ K)
    (hT : ∀ n, Su n = σ ⟨Sa n, hS n⟩) (ha : IsAlgExpPolyMult Sa c)
    (hu : IsExpPolyMult Su c') : c = c' :=
  (ha.map_hom K hK σ hS hT).isExpPolyMult.unique hu

/-- **Algebraicity of the bases.** If a sequence with values in a subfield `K ⊆ ℂ` algebraic over
`ℚ` has a reduced exponential-polynomial representation (distinct nonzero bases, nonzero
coefficients), then all bases are algebraic over `ℚ`.  (Hankel determinant of `S(i+j+1)` vanishes,
giving a nonzero recurrence over `K` satisfied by all the bases.) -/
theorem isAlgebraic_of_reduced_rep (K : Subfield ℂ) (hK : ∀ x ∈ K, IsAlgebraic ℚ x) {S : ℕ → ℂ}
    (hS : ∀ n, S n ∈ K) {d : ℕ} (c a : Fin d → ℂ) (hc : ∀ k, c k ≠ 0)
    (ha : Function.Injective a) (ha0 : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → S n = ∑ k, c k * a k ^ n) (k : Fin d) : IsAlgebraic ℚ (a k) := by
  classical
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := Matrix.of fun j n => S ((j : ℕ) + n + 1)
  let A : Matrix (Fin (d + 1)) (Fin d) ℂ := Matrix.of fun j k => a k ^ (j : ℕ)
  let B : Matrix (Fin d) (Fin (d + 1)) ℂ := Matrix.of fun k n => c k * a k ^ ((n : ℕ) + 1)
  have hHAB : H = A * B := by
    ext j n
    simp only [H, A, B, Matrix.of_apply, Matrix.mul_apply]
    rw [h _ (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hdet : H.det = 0 := by
    by_contra hne
    have h1 := Matrix.rank_of_det_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hne)
    have h2 : H.rank ≤ d := (hHAB ▸ (Matrix.rank_mul_le_left A B)).trans (Matrix.rank_le_width A)
    simp at h1; omega
  let HK : Matrix (Fin (d + 1)) (Fin (d + 1)) K :=
    Matrix.of fun j n => ⟨S ((j : ℕ) + n + 1), hS _⟩
  have hHK : K.subtype.mapMatrix HK = H := by ext j n; simp [HK, H]
  have hdetK : HK.det = 0 := by
    apply K.subtype_injective
    rw [RingHom.map_det, hHK, hdet]; simp
  obtain ⟨e, he0, he⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetK
  let P : Polynomial K := ∑ j : Fin (d + 1), Polynomial.monomial (j : ℕ) (e j)
  have hP0 : P ≠ 0 := by
    intro hP
    apply he0
    funext j
    have := congrArg (fun q => Polynomial.coeff q (j : ℕ)) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro b _ hb; rw [ite_eq_right]; intro hh; exact hb (Fin.ext hh)
    · simp
  have hPeval : ∀ x : ℂ, Polynomial.aeval x P = ∑ j : Fin (d + 1), (e j : ℂ) * x ^ (j : ℕ) := by
    intro x
    simp only [P, map_sum, Polynomial.aeval_monomial]
    exact Finset.sum_congr rfl fun j _ => rfl
  have hrel : ∀ n : Fin (d + 1), ∑ j : Fin (d + 1), (e j : ℂ) * S ((j : ℕ) + n + 1) = 0 := by
    intro n
    have := congrFun he n
    have := congrArg (fun x : K => (x : ℂ)) this
    simpa [Matrix.vecMul, dotProduct, HK] using this
  have hw : (fun k => c k * a k * Polynomial.aeval (a k) P) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha
    intro i
    have hS' : ∀ j : Fin (d + 1), S ((j : ℕ) + (i : ℕ) + 1) =
        ∑ k, c k * a k ^ ((j : ℕ) + (i : ℕ) + 1) := fun j => h _ (by omega)
    have := hrel ⟨(i : ℕ), by omega⟩
    simp only [hS', Finset.mul_sum] at this
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hPeval, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hPk : Polynomial.aeval (a k) P = 0 := by
    have := congrFun hw k
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with (hh | hh) | hh
    · exact absurd hh (hc k)
    · exact absurd hh (ha0 k)
    · exact hh
  have : Algebra.IsAlgebraic ℚ K := ⟨fun x => (isAlgebraic_algebraMap_iff (A := ℂ)
    (algebraMap K ℂ).injective).1 (hK x.1 x.2)⟩
  exact (show IsAlgebraic K (a k) from ⟨P, hP0, hPk⟩).restrictScalars ℚ

/-- **Reduction to a reduced representation.** If `S` takes values in a subfield `K ⊆ ℂ` algebraic
over `ℚ` and `S n = ∑ m k * a k ^ n` (`n ≥ 1`) with integer `m` and nonzero `a`, then `S` is an
`IsAlgExpPolyMult` of total multiplicity `∑ m` (bases algebraic by `isAlgebraic_of_reduced_rep`). -/
theorem IsAlgExpPolyMult.of_intRep (K : Subfield ℂ) (hK : ∀ x ∈ K, IsAlgebraic ℚ x) {S : ℕ → ℂ}
    (hS : ∀ n, S n ∈ K) {κ : Type*} [Fintype κ] (m : κ → ℤ) (a : κ → ℂ) (ha0 : ∀ k, a k ≠ 0)
    (h : ∀ n : ℕ, 1 ≤ n → S n = ∑ k, (m k : ℂ) * a k ^ n) :
    IsAlgExpPolyMult S (∑ k, m k) := by
  classical
  set T : Finset ℂ := Finset.univ.image a with hT
  set M : ℂ → ℤ := fun x => ∑ k ∈ Finset.univ.filter (fun k => a k = x), m k with hM
  set T' : Finset ℂ := T.filter (fun x => M x ≠ 0) with hT'
  have hmaps : ∀ k ∈ (Finset.univ : Finset κ), a k ∈ T := fun k _ => by simp [hT]
  have hfib : ∀ n : ℕ, ∑ k, (m k : ℂ) * a k ^ n = ∑ x ∈ T, (M x : ℂ) * x ^ n := by
    intro n
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hM, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.1 hk).2]
  have hT'sum : ∀ f : ℂ → ℂ, ∑ x ∈ T, (M x : ℂ) * f x = ∑ x ∈ T', (M x : ℂ) * f x := by
    intro f
    rw [hT', Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : M x = 0 <;> simp [hx]
  have hsumM : ∑ k, m k = ∑ x ∈ T', M x := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps m, hT', Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : M x = 0
    · rw [ite_eq_right (not_not.2 hx)]; exact hx
    · rw [ite_eq_left hx]
  let e : Fin T'.card ≃ T' := T'.equivFin.symm
  have hsumFin : ∀ f : ℂ → ℂ, ∑ j : Fin T'.card, f (e j) = ∑ x ∈ T', f x := by
    intro f
    rw [Equiv.sum_comp e (fun x : T' => f x)]
    exact Finset.sum_coe_sort T' f
  have hrep : ∀ n : ℕ, 1 ≤ n → S n = ∑ j : Fin T'.card, (M (e j) : ℂ) * (e j : ℂ) ^ n := by
    intro n hn
    rw [h n hn, hfib n, hT'sum (fun x => x ^ n),
      hsumFin (fun x => (M x : ℂ) * x ^ n)]
  have hmem : ∀ j, (e j : ℂ) ∈ T' := fun j => (e j).2
  have ha0' : ∀ j, (e j : ℂ) ≠ 0 := fun j => by
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (Finset.mem_filter.1 (hmem j)).1
    exact hk ▸ ha0 k
  have hc0 : ∀ j, (M (e j) : ℂ) ≠ 0 := fun j => by
    exact_mod_cast (Finset.mem_filter.1 (hmem j)).2
  have hinj : Function.Injective fun j => (e j : ℂ) := fun i j hij =>
    e.injective (Subtype.ext hij)
  refine ⟨T'.card, fun j => M (e j), fun j => (e j : ℂ), ha0', fun j => ?_, hrep, ?_⟩
  · exact isAlgebraic_of_reduced_rep K hK hS (fun j => (M (e j) : ℂ)) (fun j => (e j : ℂ))
      hc0 hinj ha0' hrep j
  · rw [hsumM]
    have := hsumFin (fun x => (M x : ℂ))
    exact_mod_cast this

/-- **The Galois automorphism `ζ ↦ ζ^u` of `ℚ(μ_N) ⊆ ℂ`.**  For `u` coprime to `N` there is a
subfield `K ⊆ ℂ`, algebraic over `ℚ`, containing all `N`-th roots of unity, and a ring homomorphism
`σ : K →+* ℂ` with `σ x = x ^ u` for every `x` with `x ^ N = 1`. -/
theorem exists_subfield_pow_hom (N u : ℕ) [NeZero N] (hu : Nat.Coprime u N) :
    ∃ K : Subfield ℂ, (∀ x ∈ K, IsAlgebraic ℚ x) ∧ ∃ hmem : ∀ x : ℂ, x ^ N = 1 → x ∈ K,
      ∃ σ : K →+* ℂ, ∀ (x : ℂ) (hx : x ^ N = 1), σ ⟨x, hmem x hx⟩ = x ^ u := by
  have hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / N)) N :=
    Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {ζ}
  have hint : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos N)).tower_top
  have : IsCyclotomicExtension {N} ℚ L := by
    change IsCyclotomicExtension {N} ℚ (IntermediateField.adjoin ℚ {ζ}).toSubalgebra
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact hζ.adjoin_isCyclotomicExtension ℚ
  have hirr := Polynomial.cyclotomic.irreducible_rat (NeZero.pos N)
  have hz := IsCyclotomicExtension.zeta_spec N ℚ L
  have hzu : IsPrimitiveRoot (IsCyclotomicExtension.zeta N ℚ L ^ u) N := hz.pow_of_coprime u hu
  let f : L ≃ₐ[ℚ] L := IsCyclotomicExtension.fromZetaAut hzu hirr
  have hfz : f (IsCyclotomicExtension.zeta N ℚ L) = IsCyclotomicExtension.zeta N ℚ L ^ u :=
    IsCyclotomicExtension.fromZetaAut_spec hzu hirr
  have hf : ∀ y : L, y ^ N = 1 → f y = y ^ u := by
    intro y hy
    obtain ⟨j, -, rfl⟩ := hz.eq_pow_of_pow_eq_one hy
    rw [map_pow, hfz, ← pow_mul, ← pow_mul, mul_comm]
  have hmem : ∀ x : ℂ, x ^ N = 1 → x ∈ L.toSubfield := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) j
  refine ⟨L.toSubfield, fun x hx => ?_, hmem, (L.val : L →ₐ[ℚ] ℂ).toRingHom.comp (f : L →+* L),
    fun x hx => ?_⟩
  · have : Algebra.IsAlgebraic ℚ L :=
      IntermediateField.isAlgebraic_adjoin (fun x hx => by
        rw [Set.mem_singleton_iff] at hx; subst hx; exact hint)
    exact (isAlgebraic_algebraMap_iff (A := ℂ) (algebraMap L ℂ).injective).2
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : L)) |> fun h => by simpa using h
  · have hy : (⟨x, hmem x hx⟩ : L) ^ N = 1 := Subtype.ext (by simpa using hx)
    have := hf _ hy
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    change (f ⟨x, hmem x hx⟩ : ℂ) = x ^ u
    rw [this]; rfl

end DirichletWeylBound.CharSum
