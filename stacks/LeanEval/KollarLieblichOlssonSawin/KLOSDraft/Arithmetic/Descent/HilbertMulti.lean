module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.HilbertianDef
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertMultiAux3

set_option maxSynthPendingDepth 3

/-!
# Hilbertian fields: finitely many polynomials simultaneously (Fried–Jarden Lemma 12.1.2)

If `K` is Hilbertian of characteristic `0` and `f₁, …, f_m ∈ K[T][X]` are irreducible of positive
degree in `X` (and separable over `K(T)`), then there are infinitely many `c ∈ K` outside the
zero set of a given nonzero `g ∈ K[T]` such that all specializations `f_i(c, X)` are irreducible.
The proof takes a primitive element `ζ` of the compositum of the splitting data of the `f_i`,
applies Hilbertianity to its minimal polynomial and transfers irreducibility by a degree count
(`KLOS.Descent.exists_good_s`).
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace KLOS.Descent

theorem exists_hilbert_datum {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (f : Fin m → (Polynomial K)[X])
    (hf : ∀ i, Irreducible (f i) ∧ 0 < (f i).natDegree ∧
      ((f i).map (algebraMap (Polynomial K) (RatFunc K))).Separable)
    (g : Polynomial K) (hg : g ≠ 0) :
    ∃ (p : (Polynomial K)[X]) (b : Polynomial K), b ≠ 0 ∧ Irreducible p ∧ 0 < p.natDegree ∧
      (p.map (algebraMap (Polynomial K) (RatFunc K))).Separable ∧
      ∀ c : K, b.eval c ≠ 0 → Irreducible (p.map (Polynomial.evalRingHom c)) →
        g.eval c ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom c)) := by
  classical
  -- irreducibility over `K(T)` and roots in an algebraic closure
  have hirrF : ∀ i, Irreducible ((f i).map (algebraMap (Polynomial K) (RatFunc K))) := fun i =>
    ((_root_.Irreducible.isPrimitive (hf i).1 (hf i).2.1.ne').irreducible_iff_irreducible_map_fraction_map
      (K := RatFunc K)).1 (hf i).1
  have hdegF : ∀ i, 0 < ((f i).map (algebraMap (Polynomial K) (RatFunc K))).natDegree := fun i => by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]; exact (hf i).2.1
  have hroot : ∀ i, ∃ θ : AlgebraicClosure (RatFunc K),
      aeval θ ((f i).map (algebraMap (Polynomial K) (RatFunc K))) = 0 := fun i => by
    exact IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc K)) _
      (natDegree_pos_iff_degree_pos.1 (hdegF i)).ne'
  choose θ hθ using hroot
  have hint : ∀ i, IsIntegral (RatFunc K) (θ i) := fun i =>
    IsAlgebraic.isIntegral ⟨_, (hirrF i).ne_zero, hθ i⟩
  set E : IntermediateField (RatFunc K) (AlgebraicClosure (RatFunc K)) := IntermediateField.adjoin (RatFunc K) (Set.range θ)
    with hE
  haveI : FiniteDimensional (RatFunc K) E :=
    IntermediateField.finiteDimensional_adjoin (fun x ⟨i, hi⟩ => hi ▸ hint i)
  haveI : Algebra.IsSeparable (RatFunc K) E := inferInstance
  letI : Algebra (Polynomial K) E :=
    ((algebraMap (RatFunc K) E).comp (algebraMap (Polynomial K) (RatFunc K))).toAlgebra
  haveI : IsScalarTower (Polynomial K) (RatFunc K) E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ζ, hζint, hζ⟩ := KLOS.HilbertRatFunc.exists_integral_generator (Polynomial K)
    (RatFunc K) E
  have hAE : Function.Injective (algebraMap (Polynomial K) E) := by
    rw [IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) E]
    exact (algebraMap (RatFunc K) E).injective.comp (IsFractionRing.injective _ _)
  have hminF : minpoly (RatFunc K) ζ = (minpoly (Polynomial K) ζ).map
      (algebraMap (Polynomial K) (RatFunc K)) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc K) hζint
  have hsep : ((minpoly (Polynomial K) ζ).map (algebraMap (Polynomial K) (RatFunc K))).Separable := by
    rw [← hminF]; exact Algebra.IsSeparable.isSeparable (RatFunc K) ζ
  -- the elements `θ i` in `E`
  let θ' : Fin m → E := fun i => ⟨θ i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have hgood : ∀ i, ∃ s : Polynomial K, s ≠ 0 ∧ ∀ c : K, s.eval c ≠ 0 →
      Irreducible ((minpoly (Polynomial K) ζ).map (evalRingHom c)) →
      Irreducible ((f i).map (evalRingHom c)) := by
    intro i
    have hθ'root : aeval (θ' i) ((f i).map (algebraMap (Polynomial K) (RatFunc K))) = 0 := by
      have h := Polynomial.aeval_algHom_apply E.val (θ' i)
        ((f i).map (algebraMap (Polynomial K) (RatFunc K)))
      have h' : E.val (aeval (θ' i) ((f i).map (algebraMap (Polynomial K) (RatFunc K)))) = 0 := by
        rw [← h]; exact hθ i
      exact E.val.injective (h'.trans (map_zero _).symm)
    have hθ'int : IsIntegral (RatFunc K) (θ' i) := Algebra.IsIntegral.isIntegral _
    refine exists_good_s ζ (θ' i) hζint hζ (f i) (hf i).1.ne_zero ?_ ?_
    · rw [← aeval_map_algebraMap (RatFunc K)]; exact hθ'root
    · rw [adjoin.finrank hθ'int]
      have := minpoly.eq_of_irreducible (hirrF i) hθ'root
      rw [← this, natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.2 (hirrF i).ne_zero)),
        natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  choose s hs0 hs using hgood
  have hS0 : g * ∏ i, s i ≠ 0 :=
    mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun i _ => hs0 i)
  refine ⟨minpoly (Polynomial K) ζ, g * ∏ i, s i, hS0, minpoly.irreducible hζint,
    minpoly.natDegree_pos hζint, hsep, fun c hc hirr => ?_⟩
  simp only [eval_mul, eval_prod] at hc
  have hc2' : g.eval c ≠ 0 ∧ ∀ i, (s i).eval c ≠ 0 := by
    refine ⟨left_ne_zero_of_mul hc, fun i => ?_⟩
    exact (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hc)) i (Finset.mem_univ i)
  exact ⟨hc2'.1, fun i => hs i c (hc2'.2 i) hirr⟩

theorem exists_infinite_irreducible_multi {K : Type*} [Field K] [CharZero K]
    (hK : KLOS.IsHilbertian K) {m : ℕ} (f : Fin m → (Polynomial K)[X])
    (hf : ∀ i, Irreducible (f i) ∧ 0 < (f i).natDegree ∧
      ((f i).map (algebraMap (Polynomial K) (RatFunc K))).Separable)
    (g : Polynomial K) (hg : g ≠ 0) :
    {c : K | g.eval c ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom c))}.Infinite := by
  obtain ⟨p, b, hb, hp, hpd, hps, H⟩ := exists_hilbert_datum f hf g hg
  have hfin : {c : K | b.eval c = 0}.Finite := finite_setOf_isRoot hb
  refine ((hK p hp hpd hps).diff hfin).mono fun c hc => ?_
  exact H c hc.2 hc.1

end KLOS.Descent

end
