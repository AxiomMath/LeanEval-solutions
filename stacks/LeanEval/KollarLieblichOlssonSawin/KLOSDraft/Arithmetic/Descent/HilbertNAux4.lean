module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNAux2
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.HilbertNAux3

set_option maxSynthPendingDepth 3

/-!
# Nonemptiness of Hilbert sets in `kⁿ`: the inductive step
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.Descent

variable (k : Type*) [Field k] (n : ℕ)

theorem map_homogPoly_eval (f : (MvPolynomial (Fin (n + 1)) k)[X]) (p q : PolyN k n) (N : ℕ)
    (hN : ∀ j, ((toPoly2 k n f).coeff j).natDegree ≤ N) (a : Fin n → k)
    (hq : MvPolynomial.eval a q ≠ 0) :
    (homogPoly (toPoly2 k n f) p q N).map (MvPolynomial.eval a) =
      C (MvPolynomial.eval a q ^ N) *
        f.map (MvPolynomial.eval (Fin.cons (MvPolynomial.eval a p / MvPolynomial.eval a q) a :
          Fin (n + 1) → k)) := by
  ext j
  rw [coeff_map, coeff_homogPoly, coeff_C_mul, coeff_map,
    map_homog (MvPolynomial.eval a) _ p q N (hN j) hq, MvPolynomial.eval_eq_eval_mv_eval']
  simp [toPoly2, coeff_map]

theorem map_homogPoly_frac (f : (MvPolynomial (Fin (n + 1)) k)[X]) (p q : PolyN k n) (N : ℕ)
    (hN : ∀ j, ((toPoly2 k n f).coeff j).natDegree ≤ N) (hq : algebraMap (PolyN k n) (FracN k n) q ≠ 0) :
    (homogPoly (toPoly2 k n f) p q N).map (algebraMap (PolyN k n) (FracN k n)) =
      C (algebraMap (PolyN k n) (FracN k n) q ^ N) *
        (toFrac2 k n f).map (Polynomial.evalRingHom (algebraMap (PolyN k n) (FracN k n) p /
          algebraMap (PolyN k n) (FracN k n) q)) := by
  ext j
  rw [coeff_map, coeff_homogPoly, coeff_C_mul, coeff_map,
    map_homog (algebraMap (PolyN k n) (FracN k n)) _ p q N (hN j) hq]
  simp [toFrac2, toPoly2, coeff_map]

/-- Nonemptiness of `n`-variable Hilbert sets (data form), by induction on `n`. -/
theorem exists_point (hM : ∀ n, MultiHilbert (FracN k n)) [CharZero k] :
    ∀ (n m : ℕ) (f : Fin m → (PolyN k n)[X]) (g : PolyN k n), g ≠ 0 →
      (∀ i, Irreducible ((f i).map (algebraMap (PolyN k n) (FracN k n))) ∧ 0 < (f i).natDegree) →
      ∃ a : Fin n → k, MvPolynomial.eval a g ≠ 0 ∧
        ∀ i, Irreducible ((f i).map (MvPolynomial.eval a)) := by
  intro n
  induction n with
  | zero =>
    intro m f g hg hf
    let a : Fin 0 → k := fun i => i.elim0
    have hinj : Function.Injective (MvPolynomial.eval a : MvPolynomial (Fin 0) k →+* k) := by
      intro x y hxy
      obtain ⟨x, rfl⟩ := MvPolynomial.C_surjective (Fin 0) x
      obtain ⟨y, rfl⟩ := MvPolynomial.C_surjective (Fin 0) y
      simpa using hxy
    have hsurj : Function.Surjective (MvPolynomial.eval a : MvPolynomial (Fin 0) k →+* k) :=
      fun c => ⟨MvPolynomial.C c, by simp⟩
    refine ⟨a, ?_, fun i => ?_⟩
    · intro h0
      exact hg (hinj (by simpa using h0))
    · let ε : MvPolynomial (Fin 0) k ≃+* k := RingEquiv.ofBijective _ ⟨hinj, hsurj⟩
      have hF : IsField (MvPolynomial (Fin 0) k) :=
        (MvPolynomial.isEmptyAlgEquiv k (Fin 0)).toMulEquiv.isField (Field.toIsField k)
      let ρ : MvPolynomial (Fin 0) k ≃+* FractionRing (MvPolynomial (Fin 0) k) :=
        RingEquiv.ofBijective (algebraMap _ _)
          ⟨IsFractionRing.injective _ _, IsFractionRing.surjective_iff_isField.mpr hF⟩
      let τ : FractionRing (MvPolynomial (Fin 0) k) ≃+* k := ρ.symm.trans ε
      have h1 := (hf i).1.map (Polynomial.mapEquiv τ)
      rw [Polynomial.mapEquiv_apply, Polynomial.map_map] at h1
      have hc : (τ : _ →+* _).comp (algebraMap (MvPolynomial (Fin 0) k)
          (FractionRing (MvPolynomial (Fin 0) k))) = MvPolynomial.eval a := by
        refine RingHom.ext fun x => ?_
        simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, τ, RingEquiv.trans_apply]
        have : algebraMap (MvPolynomial (Fin 0) k) (FractionRing (MvPolynomial (Fin 0) k)) x = ρ x := rfl
        rw [this, RingEquiv.symm_apply_apply]
        rfl
      rwa [hc] at h1
  | succ n ih =>
    intro m f g hg hf
    haveI : CharZero (FracN k n) :=
      charZero_of_injective_algebraMap (R := k) (algebraMap k (FracN k n)).injective
    set K := FracN k n
    set e : MvPolynomial (Fin (n + 1)) k →+* (PolyN k n)[X] :=
      (MvPolynomial.finSuccEquiv k n : MvPolynomial (Fin (n + 1)) k →+* (PolyN k n)[X]) with he_def
    have he : Function.Injective e := (MvPolynomial.finSuccEquiv k n).injective
    have hinjA : Function.Injective (algebraMap (PolyN k n) K) := IsFractionRing.injective _ _
    have hf1 : ∀ i, Irreducible ((toFrac2 k n (f i)).map (algebraMap (Polynomial K) (RatFunc K))) ∧
        0 < (toFrac2 k n (f i)).natDegree := by
      intro i
      refine ⟨irreducible_toFrac2 k n (hf i).1, ?_⟩
      have hinj : Function.Injective ((mapRingHom (algebraMap (PolyN k n) K)).comp e) :=
        (Polynomial.map_injective _ hinjA).comp he
      have : toFrac2 k n (f i) = (f i).map ((mapRingHom (algebraMap (PolyN k n) K)).comp e) := by
        rw [toFrac2, ← Polynomial.map_map]
      rw [this, natDegree_map_eq_of_injective hinj]
      exact (hf i).2
    have hg1 : ((e g).map (algebraMap (PolyN k n) K)) ≠ 0 := by
      intro h
      apply hg
      have h1 := Polynomial.map_injective _ hinjA (h.trans (Polynomial.map_zero _).symm)
      exact he (h1.trans (map_zero e).symm)
    obtain ⟨c, hc0, hcirr⟩ := (exists_infinite_irreducible_multi' (hM n)
      (fun i => toFrac2 k n (f i)) hf1 _ hg1).nonempty
    obtain ⟨p, q, hq, hpq⟩ := IsFractionRing.div_surjective (A := PolyN k n) c
    have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
    have hq' : algebraMap (PolyN k n) K q ≠ 0 := (map_ne_zero_iff _ hinjA).mpr hq0
    obtain ⟨N, hN, hNg⟩ : ∃ N, (∀ i j, ((toPoly2 k n (f i)).coeff j).natDegree ≤ N) ∧
        (e g).natDegree ≤ N := by
      choose Ni hNi using fun i => exists_natDegree_coeff_le (toPoly2 k n (f i))
      refine ⟨∑ i, Ni i + (e g).natDegree, fun i j => ?_, Nat.le_add_left _ _⟩
      exact (hNi i j).trans ((Finset.single_le_sum (f := Ni) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)).trans (Nat.le_add_right _ _))
    have hFirr : ∀ i, Irreducible
        ((homogPoly (toPoly2 k n (f i)) p q N).map (algebraMap (PolyN k n) K)) ∧
        0 < (homogPoly (toPoly2 k n (f i)) p q N).natDegree := by
      intro i
      have hirr : Irreducible
          ((homogPoly (toPoly2 k n (f i)) p q N).map (algebraMap (PolyN k n) K)) := by
        rw [map_homogPoly_frac k n (f i) p q N (hN i) hq', hpq]
        exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.pow _ (IsUnit.mk0 _ hq')))).mpr
          (hcirr i)
      refine ⟨hirr, ?_⟩
      rw [← natDegree_map_eq_of_injective hinjA]
      exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
    have hGmap : algebraMap (PolyN k n) K (homog (e g) p q N) =
        algebraMap (PolyN k n) K q ^ N * ((e g).map (algebraMap (PolyN k n) K)).eval c := by
      rw [map_homog (algebraMap (PolyN k n) K) _ p q N hNg hq', hpq]
    have hG0 : homog (e g) p q N ≠ 0 := by
      intro h
      rw [h, map_zero] at hGmap
      exact mul_ne_zero (pow_ne_zero _ hq') hc0 hGmap.symm
    obtain ⟨a, ha0, ha⟩ := ih m (fun i => homogPoly (toPoly2 k n (f i)) p q N) (q * homog (e g) p q N)
      (mul_ne_zero hq0 hG0) hFirr
    rw [map_mul, mul_ne_zero_iff] at ha0
    refine ⟨Fin.cons (MvPolynomial.eval a p / MvPolynomial.eval a q) a, ?_, fun i => ?_⟩
    · have h1 := map_homog (MvPolynomial.eval a) (e g) p q N hNg ha0.1
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      intro h0
      apply ha0.2
      rw [h1]
      have h0' : Polynomial.eval (MvPolynomial.eval a p / MvPolynomial.eval a q)
          (Polynomial.map (MvPolynomial.eval a) (e g)) = 0 := h0
      rw [h0', mul_zero]
    · have h1 := map_homogPoly_eval k n (f i) p q N (hN i) a ha0.1
      have h2 := ha i
      rw [h1] at h2
      exact (irreducible_isUnit_mul (isUnit_C.mpr (IsUnit.pow _ (IsUnit.mk0 _ ha0.1)))).mp h2

end KLOS.Descent

end
