module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionPoly
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Leaf.PositionVertical
public import StacksCore.FieldTheory.AlgebraicClosure

set_option maxSynthPendingDepth 3

/-!
# A field-theoretic core for `gen_position_nonmember`

Let `ρ : V →ₗ[k] K` be a `k`-linear map from a finite-dimensional space to a field extension of
`k`, and suppose some ratio `ρ v₁ / ρ v₀` is transcendental over `k`.  Then for a general pair
`(s,t) ∈ V²` no nonzero binary form `P` kills `(ρ t, ρ s)`.

Proof: a form `P` of degree `d` killing `(B,A) = (ρ t, ρ s)` forces `B/A` (or `A`) to be
algebraic; algebraic elements of the finitely generated field `k(ρ V)` have degree `≤ D`
(finiteness of the relative algebraic closure, Stacks 037J), so the `D+1` monomials
`B^i A^{D-i}` are `k`-linearly dependent; linear independence is a nonvanishing `(D+1)`-minor
condition, which is polynomial in `(s,t)` and holds at `(v₀,v₁)`.
-/

@[expose] public noncomputable section

namespace KLOS.HP647.Leaf

open KLOS.Bertini KLOS.Bertini.Tuple

variable {k : Type*} [Field k]

/-- A homogeneous polynomial in two variables is the homogenisation of a one-variable polynomial. -/
theorem exists_poly_of_homog {d : ℕ} {P : MvPolynomial (Fin 2) k} (hP : P.IsHomogeneous d) :
    ∃ q : Polynomial k, q.natDegree ≤ d ∧ P = homog d q ∧ (P ≠ 0 → q ≠ 0) := by
  classical
  set e : ℕ → (Fin 2 →₀ ℕ) := fun i => Finsupp.single 0 i + Finsupp.single 1 (d - i) with he
  set q : Polynomial k := ∑ i ∈ Finset.range (d + 1),
    Polynomial.monomial i (P.coeff (e i)) with hq
  have hqc : ∀ i, q.coeff i = if i ≤ d then P.coeff (e i) else 0 := by
    intro i
    simp only [hq, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    by_cases hi : i ≤ d
    · rw [if_pos hi, Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) h
    · rw [if_neg hi]
      exact Finset.sum_eq_zero fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.1 hj))
        simp [this]
  have hdeg : q.natDegree ≤ d := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
    rw [hqc, if_neg (by omega)]
  have hPq : P = homog d q := by
    ext m
    simp only [homog, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hm : m 0 + m 1 = d
    · have hme : m = e (m 0) := by
        ext j; fin_cases j <;> simp [he] <;> omega
      rw [Finset.sum_eq_single (m 0)]
      · rw [if_pos hme.symm, hqc, if_pos (by omega)]
        rw [← hme]
      · intro j _ hj
        rw [if_neg]
        intro hjm
        apply hj
        have := congrArg (fun f => f 0) hjm
        simpa [he] using this
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [Finset.sum_eq_zero]
      · by_contra h
        have := hP h
        simp [Finsupp.weight, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at this
        omega
      · intro x hx
        rw [if_neg]
        intro h
        apply hm
        have h0 := DFunLike.congr_fun h 0
        have h1 := DFunLike.congr_fun h 1
        simp at h0 h1
        have := Finset.mem_range.1 hx
        omega
  refine ⟨q, hdeg, hPq, fun hP0 hq0 => hP0 ?_⟩
  rw [hPq, hq0]
  simp [homog]

section Mono

variable {K : Type*} [Field K] [Algebra k K]

theorem aeval_homog {A B : K} (hA : A ≠ 0) {d : ℕ} {q : Polynomial k} (hq : q.natDegree ≤ d) :
    MvPolynomial.aeval ![B, A] (homog d q) = A ^ d * Polynomial.aeval (B / A) q := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hq), Finset.mul_sum]
  unfold homog
  rw [map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [MvPolynomial.aeval_monomial]
  rw [Finsupp.prod_add_index' (by simp) (by intros; simp [pow_add])]
  simp only [Finsupp.prod_single_index, pow_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  have : A ^ d = A ^ (d - i) * A ^ i := by rw [← pow_add]; congr 1; omega
  rw [this, div_pow, Algebra.smul_def]
  field_simp

/-- The `D+1` monomials `B^i A^{D-i}`. -/
def mono (D : ℕ) (A B : K) (i : Fin (D + 1)) : K := B ^ (i : ℕ) * A ^ (D - i)

theorem sum_mono (D : ℕ) {A B : K} (hA : A ≠ 0) (g : Fin (D + 1) → k) :
    ∑ i, g i • mono D A B i =
      A ^ D * Polynomial.aeval (B / A) (∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (g i)) := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.aeval_monomial, mono, Algebra.smul_def, div_pow]
  have : A ^ D = A ^ (D - i) * A ^ (i : ℕ) := by rw [← pow_add]; congr 1; omega
  rw [this]
  field_simp

theorem li_of_transcendental (D : ℕ) {A B : K} (hA : A ≠ 0) (hB : Transcendental k (B / A)) :
    LinearIndependent k (mono D A B) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [sum_mono D hA] at hg
  have h1 : Polynomial.aeval (B / A) (∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (g i)) = 0 :=
    (mul_eq_zero.1 hg).resolve_left (pow_ne_zero _ hA)
  have h2 := (transcendental_iff_injective.1 hB) (h1.trans (map_zero _).symm)
  intro i
  have := congrArg (fun p => p.coeff i) h2
  simpa [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this

theorem not_li_of_bad (D : ℕ) (hD1 : 1 ≤ D) {A B : K}
    (hdeg : A ≠ 0 → IsAlgebraic k (B / A) →
      ∃ q : Polynomial k, q ≠ 0 ∧ q.natDegree ≤ D ∧ Polynomial.aeval (B / A) q = 0)
    (hbad : ∃ (d : ℕ) (P : MvPolynomial (Fin 2) k), P.IsHomogeneous d ∧ P ≠ 0 ∧
      MvPolynomial.aeval ![B, A] P = 0) :
    ¬ LinearIndependent k (mono D A B) := by
  obtain ⟨d, P, hP, hP0, hPe⟩ := hbad
  by_cases hA : A = 0
  · intro hli
    have := hli.ne_zero 0
    apply this
    simp [mono, hA, zero_pow (by omega : D ≠ 0)]
  · obtain ⟨q, hqd, hPq, hq0⟩ := exists_poly_of_homog hP
    have hq : q ≠ 0 := hq0 hP0
    have h1 : Polynomial.aeval (B / A) q = 0 := by
      rw [hPq, aeval_homog hA hqd] at hPe
      exact (mul_eq_zero.1 hPe).resolve_left (pow_ne_zero _ hA)
    obtain ⟨q', hq'0, hq'd, hq'e⟩ := hdeg hA ⟨q, hq, h1⟩
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have := hli (fun i => q'.coeff i) (by
      rw [sum_mono D hA]
      have : (∑ i : Fin (D + 1), Polynomial.monomial (i : ℕ) (q'.coeff i)) = q' := by
        ext n
        simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
        by_cases hn : n ≤ D
        · rw [Finset.sum_eq_single ⟨n, by omega⟩]
          · simp
          · intro b _ hb; simp [Fin.ext_iff] at hb ⊢; omega
          · simp
        · rw [Finset.sum_eq_zero]
          · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
          · intro b _; have := b.2; simp; omega
      rw [this, hq'e, mul_zero])
    apply hq'0
    ext n
    by_cases hn : n ≤ D
    · simpa using this ⟨n, by omega⟩
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Mono

section Det

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {K : Type*} [Field K] [Algebra k K]

/-- Linear independence of a family of polynomial maps is a nonvanishing-polynomial condition,
as soon as it holds at one point. -/
theorem exists_polyFn_li {n : ℕ} (ψ : Fin n → V → K) (hψ : ∀ i, IsPolyMap k (ψ i)) {p0 : V}
    (h0 : LinearIndependent k (fun i => ψ i p0)) :
    ∃ φ : V → k, IsPolyFn φ ∧ φ p0 ≠ 0 ∧
      ∀ p, φ p ≠ 0 → LinearIndependent k (fun i => ψ i p) := by
  classical
  have hinj : LinearMap.ker (Fintype.linearCombination k (fun i => ψ i p0)) = ⊥ :=
    LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 h0)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  let ℓ : Fin n → K →ₗ[k] k := fun l => (LinearMap.proj l).comp g
  let M : V → Matrix (Fin n) (Fin n) k := fun p => Matrix.of fun l i => ℓ l (ψ i p)
  have hM0 : M p0 = 1 := by
    ext l i
    have := congrArg (fun F => F (Pi.single i (1 : k)) l) hg
    simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.id_apply] at this
    simp only [M, ℓ, Matrix.of_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Matrix.one_apply]
    simp only [Pi.single_apply] at this
    simpa [ite_smul] using this
  refine ⟨fun p => (M p).det, ?_, by simp [hM0], fun p hp => ?_⟩
  · simp only [Matrix.det_apply']
    refine IsPolyFn.sum' _ fun σ _ => (isPolyFn_const _).mul ?_
    exact IsPolyFn.prod' _ fun i _ => (hψ i).isPolyFn_comp (ℓ (σ i))
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    have : (M p).mulVec a = 0 := by
      ext l
      have := congrArg (ℓ l) ha
      simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
      simpa [M, Matrix.mulVec, dotProduct, mul_comm] using this
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hp this) i

end Det

section Core

variable {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {K : Type*} [Field K] [Algebra k K]

/-- The finitely generated field `k(ρ V)`. -/
def imField (ρ : V →ₗ[k] K) : IntermediateField k K :=
  IntermediateField.adjoin k (Set.range fun j => ρ ((Module.finBasis k V) j))

instance (ρ : V →ₗ[k] K) : Algebra.EssFiniteType k (imField ρ) := by
  unfold imField
  exact IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))

/-- Algebraic elements of the finitely generated field `k(ρ V)` have bounded degree. -/
theorem exists_degree_bound (ρ : V →ₗ[k] K) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ A B : K, (∃ v, ρ v = A) → (∃ v, ρ v = B) → A ≠ 0 →
      IsAlgebraic k (B / A) →
      ∃ q : Polynomial k, q ≠ 0 ∧ q.natDegree ≤ D ∧ Polynomial.aeval (B / A) q = 0 := by
  classical
  let K0 : IntermediateField k K := imField ρ
  let L := algebraicClosure k K0
  haveI : FiniteDimensional k L := inferInstance
  have hmem : ∀ v, ρ v ∈ K0 := by
    intro v
    have h : ρ v = ∑ j, (Module.finBasis k V).repr v j • ρ ((Module.finBasis k V) j) := by
      have h' : ρ v = ρ (∑ j, (Module.finBasis k V).repr v j • (Module.finBasis k V) j) := by
        rw [(Module.finBasis k V).sum_repr]
      rw [h', map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
    rw [h]
    refine sum_mem fun j _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (algebraMap_mem K0 _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
  refine ⟨Module.finrank k L + 1, by omega, ?_⟩
  rintro A B ⟨a, rfl⟩ ⟨b, rfl⟩ hA halg
  have hc : ρ b / ρ a ∈ K0 := div_mem (hmem b) (hmem a)
  let c' : K0 := ⟨ρ b / ρ a, hc⟩
  have hc'alg : IsAlgebraic k c' := by
    have : IsAlgebraic k ((algebraMap K0 K) c') := halg
    exact (isAlgebraic_algebraMap_iff (algebraMap K0 K).injective).1 this
  let x : L := ⟨c', mem_algebraicClosure_iff.2 hc'alg⟩
  let φ : L →ₐ[k] K := K0.val.comp (IntermediateField.val L)
  have hφx : φ x = ρ b / ρ a := rfl
  have hint : IsIntegral k x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨minpoly k x, minpoly.ne_zero hint, ?_, ?_⟩
  · exact (minpoly.natDegree_le x).trans (Nat.le_succ _)
  · rw [← hφx, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- **Core.** If some ratio `ρ v₁ / ρ v₀` is transcendental, a general pair `(s,t)` has
`P(ρ t, ρ s) ≠ 0` for every nonzero binary form `P`. -/
theorem core_general [Infinite k] (ρ : V →ₗ[k] K) {v0 v1 : V} (h0 : ρ v0 ≠ 0)
    (h1 : Transcendental k (ρ v1 / ρ v0)) :
    Bertini.IsGeneral (k := k) (V := V × V) (fun p =>
      ∀ (d : ℕ) (P : MvPolynomial (Fin 2) k), P.IsHomogeneous d → P ≠ 0 →
        MvPolynomial.aeval ![ρ p.2, ρ p.1] P ≠ 0) := by
  obtain ⟨D, hD1, hD⟩ := exists_degree_bound ρ
  let ψ : Fin (D + 1) → V × V → K := fun i p => mono D (ρ p.1) (ρ p.2) i
  have hψ : ∀ i, IsPolyMap k (ψ i) := by
    intro i
    have h1' : IsPolyMap k (fun p : V × V => ρ p.1) :=
      isPolyMap_linear (ρ.comp (LinearMap.fst k V V))
    have h2' : IsPolyMap k (fun p : V × V => ρ p.2) :=
      isPolyMap_linear (ρ.comp (LinearMap.snd k V V))
    exact (h2'.pow i).mul (h1'.pow (D - i))
  have hli : LinearIndependent k (fun i => ψ i (v0, v1)) :=
    li_of_transcendental D h0 h1
  obtain ⟨φ, hφ, hφ0, hφli⟩ := exists_polyFn_li ψ hψ hli
  refine ((hφ.isGeneral_ne_zero ⟨(v0, v1), hφ0⟩)).mono fun p hp d P hP hP0 hz => ?_
  exact not_li_of_bad D hD1 (fun hA hal => hD _ _ ⟨p.1, rfl⟩ ⟨p.2, rfl⟩ hA hal)
    ⟨d, P, hP, hP0, hz⟩ (hφli p hp)

end Core

end KLOS.HP647.Leaf

end
