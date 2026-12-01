module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Hilbertian

set_option maxSynthPendingDepth 3

/-!
# Auxiliary: simultaneous Hilbert irreducibility for polynomials irreducible over `K(T)`

Version of `exists_infinite_irreducible_multi` whose hypotheses are irreducibility over `K(T)`
(not necessarily primitive polynomials).
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

/-- Simultaneous Hilbert irreducibility for primitive irreducible `f_i` (proved in
`HilbertMulti.lean` as `exists_infinite_irreducible_multi`). -/
def MultiHilbert (K : Type*) [Field K] : Prop :=
  ∀ {m : ℕ} (f : Fin m → (Polynomial K)[X]),
    (∀ i, Irreducible (f i) ∧ 0 < (f i).natDegree ∧
      ((f i).map (algebraMap (Polynomial K) (RatFunc K))).Separable) →
    ∀ g : Polynomial K, g ≠ 0 →
    {c : K | g.eval c ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom c))}.Infinite

theorem exists_infinite_irreducible_multi' {K : Type*} [Field K] [CharZero K]
    (hM : MultiHilbert K) {m : ℕ} (f : Fin m → (Polynomial K)[X])
    (hf : ∀ i, Irreducible ((f i).map (algebraMap (Polynomial K) (RatFunc K))) ∧
      0 < (f i).natDegree)
    (g : Polynomial K) (hg : g ≠ 0) :
    {c : K | g.eval c ≠ 0 ∧ ∀ i, Irreducible ((f i).map (Polynomial.evalRingHom c))}.Infinite := by
  classical
  have hf0 : ∀ i, f i ≠ 0 := fun i h => by
    have := (hf i).2; rw [h] at this; simp at this
  have hcont : ∀ i, (f i).content ≠ 0 := fun i => by
    rw [Ne, Polynomial.content_eq_zero_iff]; exact hf0 i
  have hdecomp : ∀ i, f i = C (f i).content * (f i).primPart := fun i =>
    (f i).eq_C_content_mul_primPart
  have hprim : ∀ i, (f i).primPart.IsPrimitive := fun i => (f i).isPrimitive_primPart
  have hdeg : ∀ i, (f i).primPart.natDegree = (f i).natDegree := fun i =>
    Polynomial.natDegree_primPart _
  have hirrF : ∀ i, Irreducible ((f i).primPart.map (algebraMap (Polynomial K) (RatFunc K))) := by
    intro i
    have hu : IsUnit (algebraMap (Polynomial K) (RatFunc K) (f i).content) :=
      IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hcont i))
    have h := (hf i).1
    rw [hdecomp i, Polynomial.map_mul, Polynomial.map_C] at h
    exact (irreducible_isUnit_mul (isUnit_C.mpr hu)).mp h
  have hirr : ∀ i, Irreducible (f i).primPart := fun i =>
    ((hprim i).irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).2 (hirrF i)
  have hset := hM (fun i => (f i).primPart)
    (fun i => ⟨hirr i, (hdeg i).symm ▸ (hf i).2,
      (hirrF i).separable⟩)
    (g * ∏ i, (f i).content)
    (mul_ne_zero hg (Finset.prod_ne_zero_iff.2 fun i _ => hcont i))
  refine hset.mono ?_
  rintro c ⟨hc, hci⟩
  rw [Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at hc
  refine ⟨hc.1, fun i => ?_⟩
  have hu : IsUnit ((f i).content.eval c) := IsUnit.mk0 _ (hc.2 i (Finset.mem_univ _))
  have := hci i
  have e : (f i).map (Polynomial.evalRingHom c) =
      C ((f i).content.eval c) * (f i).primPart.map (Polynomial.evalRingHom c) := by
    conv_lhs => rw [hdecomp i]
    simp [Polynomial.map_mul]
  rw [e]
  exact (irreducible_isUnit_mul (isUnit_C.mpr hu)).mpr this

end KLOS.Descent

end
