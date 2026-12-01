module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.AbhyankarProof.GeometricInj

set_option maxSynthPendingDepth 3

/-!
# Spreading out: embedding a transcendence-degree-one field

Level 3 of the spreading-out argument. If `F / k` has transcendence degree `1` and
`x' : s → RatFunc K` satisfies the polynomial relations of a finite generating family `s` of `F`
and one transcendental generator maps to a non-constant, then `x'` extends to a `k`-algebra
embedding `F → RatFunc K`. The key step is an algebraic relation `R` with nonzero constant term
between a transcendental `t` and any nonzero `a ∈ F`.

## Main results
* `KLOS.Conic.SpreadL3.exists_relation` : relation `R ∈ k[T][Y]` with `R.coeff 0 ≠ 0` between `t` and `a`.
* `KLOS.Conic.SpreadL3.key_eval` : evaluation compatibility of the relation under `k`-algebra maps.
* `KLOS.Conic.SpreadL3.ne_zero_of_ne_zero` : nonzero polynomial values stay nonzero after specialisation.
* `KLOS.Conic.SpreadL3.exists_embedding` : extension of `x'` to `F →ₐ[k] RatFunc K`.
-/

@[expose] public noncomputable section

open Polynomial

universe u v w

namespace KLOS.Conic.SpreadL3

variable {k : Type u} [Field k] {F : Type v} [Field F] [Algebra k F]

/-- Relation with nonzero constant term over `k[t]`. -/
lemma exists_relation (h1 : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t)
    {a : F} (ha : a ≠ 0) :
    ∃ R : Polynomial (Polynomial k), R.coeff 0 ≠ 0 ∧
      Polynomial.aeval a (R.map (Polynomial.aeval t : Polynomial k →ₐ[k] F).toRingHom) = 0 := by
  obtain ⟨P, hP0, hP⟩ := KLOS.Abh.C4.isAlgebraic_adjoin_singleton h1 ht a
  let f : Polynomial k →ₐ[k] Algebra.adjoin k {t} :=
    Polynomial.aeval (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {t})
  have hf : Function.Surjective f := by
    intro y
    have hy : (y : F) ∈ Algebra.adjoin k {t} := y.2
    have hr := Algebra.adjoin_singleton_eq_range_aeval k t
    obtain ⟨q, hq⟩ := (SetLike.ext_iff.mp hr _).1 hy
    refine ⟨q, Subtype.ext ?_⟩
    have := Polynomial.aeval_algHom_apply (Algebra.adjoin k {t}).val
      (⟨t, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin k {t}) q
    exact this.symm.trans hq
  obtain ⟨Q0, hQ0⟩ := Polynomial.map_surjective f.toRingHom hf P
  have hQ0ne : Q0 ≠ 0 := by rintro rfl; simp at hQ0; exact hP0 hQ0.symm
  obtain ⟨R, hQR, hR⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q0 hQ0ne 0
  have hcomp : (algebraMap (Algebra.adjoin k {t}) F).comp f.toRingHom =
      (Polynomial.aeval t : Polynomial k →ₐ[k] F).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [f]
  refine ⟨R, ?_, ?_⟩
  · intro h0
    apply hR
    simp only [map_zero, sub_zero]
    exact Polynomial.X_dvd_iff.2 h0
  · have h2 : Polynomial.aeval a P = Polynomial.aeval a (Q0.map
        (Polynomial.aeval t : Polynomial k →ₐ[k] F).toRingHom) := by
      rw [← hQ0, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map,
        Polynomial.eval₂_map, ← hcomp]
      rfl
    rw [h2] at hP
    rw [hQR] at hP
    simp only [map_zero, sub_zero, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_mul, map_pow, Polynomial.aeval_X] at hP
    rcases mul_eq_zero.1 hP with h | h
    · exact absurd (pow_eq_zero_iff'.1 h).1 ha
    · exact h

lemma key_eval {σ : Type*} (t : σ) (R : Polynomial (Polynomial k)) (g : MvPolynomial σ k)
    {T : Type*} [CommRing T] [Algebra k T] (φ : MvPolynomial σ k →ₐ[k] T) (y : T)
    (hy : φ (MvPolynomial.X t) = y) :
    φ ((R.map (Polynomial.aeval (MvPolynomial.X t) :
        Polynomial k →ₐ[k] MvPolynomial σ k).toRingHom).eval g) =
      (R.map (Polynomial.aeval y : Polynomial k →ₐ[k] T).toRingHom).eval (φ g) := by
  have hc : φ.toRingHom.comp (Polynomial.aeval (MvPolynomial.X t) :
      Polynomial k →ₐ[k] MvPolynomial σ k).toRingHom =
      (Polynomial.aeval y : Polynomial k →ₐ[k] T).toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [hy]
  show φ.toRingHom _ = _
  rw [Polynomial.eval, Polynomial.eval, Polynomial.hom_eval₂, Polynomial.eval₂_map,
    Polynomial.eval₂_map, ← hc]
  rfl

/-- Injectivity of the specialised evaluation modulo the kernel of the evaluation. -/
lemma ne_zero_of_ne_zero (h1 : Algebra.trdeg k F = 1) {σ : Type*} (t : σ) (z : σ → F)
    (ht : Transcendental k (z t))
    {K : Type u} [Field K] [Algebra k K] (x' : σ → RatFunc K)
    (hx' : ∀ g : MvPolynomial σ k, MvPolynomial.aeval z g = 0 → MvPolynomial.aeval x' g = 0)
    (hnc : x' t ∉ Set.range (algebraMap K (RatFunc K)))
    (g : MvPolynomial σ k) (hg : MvPolynomial.aeval z g ≠ 0) :
    MvPolynomial.aeval x' g ≠ 0 := by
  intro hψ
  obtain ⟨R, hR0, hR⟩ := exists_relation h1 ht hg
  let τ : Polynomial k →ₐ[k] MvPolynomial σ k := Polynomial.aeval (MvPolynomial.X t)
  let G : MvPolynomial σ k := (R.map τ.toRingHom).eval g
  have e1 := key_eval t R g (MvPolynomial.aeval z) (z t) (by simp)
  have e2 := key_eval t R g (MvPolynomial.aeval x') (x' t) (by simp)
  have hG : MvPolynomial.aeval z G = 0 := by
    rw [e1]
    simpa using hR
  have := hx' G hG
  rw [e2, hψ, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at this
  have htr : Transcendental k (x' t) :=
    Transcendental.of_tower_top k (RatFunc.transcendental_of_ne_C _ (fun ⟨c, hc⟩ =>
      hnc ⟨c, by rw [RatFunc.algebraMap_eq_C]; exact hc.symm⟩))
  exact hR0 (by
    by_contra h
    exact htr ⟨R.coeff 0, h, this⟩)

theorem exists_embedding (h1 : Algebra.trdeg k F = 1) (s : Finset F)
    (hs : IntermediateField.adjoin k (s : Set F) = ⊤)
    {K : Type u} [Field K] [Algebra k K] (x' : s → RatFunc K)
    (hx' : ∀ g : MvPolynomial s k,
      MvPolynomial.aeval (fun i : s => (i : F)) g = 0 → MvPolynomial.aeval x' g = 0)
    (t : s) (ht : Transcendental k (t : F))
    (hnc : x' t ∉ Set.range (algebraMap K (RatFunc K))) :
    ∃ ι' : F →ₐ[k] RatFunc K, ∀ i : s, ι' i = x' i := by
  let ev : MvPolynomial s k →ₐ[k] F := MvPolynomial.aeval (fun i : s => (i : F))
  let ψ : MvPolynomial s k →ₐ[k] RatFunc K := MvPolynomial.aeval x'
  let I : Ideal (MvPolynomial s k) := RingHom.ker ev
  haveI : I.IsPrime := RingHom.ker_isPrime ev.toRingHom
  let ev' : (MvPolynomial s k ⧸ I) →ₐ[k] F := Ideal.kerLiftAlg ev
  have hev' : Function.Injective ev' := Ideal.kerLiftAlg_injective ev
  let ψ' : (MvPolynomial s k ⧸ I) →ₐ[k] RatFunc K :=
    Ideal.Quotient.liftₐ I ψ (fun g hg => hx' g hg)
  have hψ' : Function.Injective ψ' := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    have : ψ g = 0 := hq
    by_contra hne
    refine ne_zero_of_ne_zero h1 t (fun i : s => (i : F)) ht x' hx' hnc g ?_ this
    intro h
    exact hne (Ideal.Quotient.eq_zero_iff_mem.2 h)
  let L := FractionRing (MvPolynomial s k ⧸ I)
  let e : L →ₐ[k] F := IsFractionRing.liftAlgHom (K := L) hev'
  let e2 : L →ₐ[k] RatFunc K := IsFractionRing.liftAlgHom (K := L) hψ'
  have he : Function.Surjective e := by
    have hle : IntermediateField.adjoin k (s : Set F) ≤ e.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      intro y hy
      refine ⟨algebraMap _ L (Ideal.Quotient.mk I (MvPolynomial.X ⟨y, hy⟩)), ?_⟩
      have : e (algebraMap _ L (Ideal.Quotient.mk I (MvPolynomial.X ⟨y, hy⟩))) = y := by
        simp only [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
        exact (by simp [ev] : ev (MvPolynomial.X ⟨y, hy⟩) = y)
      exact this
    rw [hs] at hle
    intro y
    exact (AlgHom.mem_fieldRange.1 (hle (IntermediateField.mem_top (x := y))))
  let eq : L ≃ₐ[k] F := AlgEquiv.ofBijective e ⟨e.injective, he⟩
  refine ⟨e2.comp eq.symm.toAlgHom, fun i => ?_⟩
  have hi : eq (algebraMap _ L (Ideal.Quotient.mk I (MvPolynomial.X i))) = (i : F) := by
    show e _ = _
    simp only [e, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    exact (by simp [ev] : ev (MvPolynomial.X i) = i)
  show e2 (eq.symm (i : F)) = _
  rw [← hi, AlgEquiv.symm_apply_apply]
  simp only [e2, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (by simp [ψ] : ψ (MvPolynomial.X i) = x' i)

end KLOS.Conic.SpreadL3

end
