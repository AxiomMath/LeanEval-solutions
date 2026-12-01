module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadFormLocal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadAuxEqB
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.PencilModel.SpreadHyp

set_option maxSynthPendingDepth 3

/-!
# A one-point integral scheme is not smooth of relative dimension one
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite KLOS.Neron Stacks.SheafOfModules
  Stacks.Divisors Polynomial

open scoped Stacks.ModuleStalk

universe u

namespace KLOS.Lsim

open scoped KaehlerDifferential

section
variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- ring `Polynomial E/(Polynomial.X^(N+1))` -/
abbrev TruncPoly (E : Type*) [Field E] (N : ℕ) :=
  Polynomial E ⧸ Ideal.span {(Polynomial.X : Polynomial E) ^ (N + 1)}

theorem X_pow_ne_zero_trunc (N j : ℕ) (hj : j ≤ N) :
    Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial E) ^ (N + 1)}) (Polynomial.X ^ j) ≠ 0 := by
  intro h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  have := Polynomial.natDegree_le_of_dvd h (pow_ne_zero _ X_ne_zero)
  simp at this
  omega

theorem truncPoly_core (N : ℕ) (Q : Polynomial E) (hQ : Q.natDegree = N) (hQ0 : Q ≠ 0)
    (u v : TruncPoly E N) (hu : u = Ideal.Quotient.mk _ Polynomial.X * v) (hv : IsUnit v)
    (h : aeval u Q = 0) : False := by
  set x : TruncPoly E N := Ideal.Quotient.mk _ Polynomial.X with hx
  have hxn : IsNilpotent x := ⟨N + 1, by
    rw [hx, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩
  set j := Q.natTrailingDegree with hjdef
  have hj : j ≤ N := hQ ▸ natTrailingDegree_le_natDegree Q
  have hdvd : (Polynomial.X : Polynomial E) ^ j ∣ Q := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    exact coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨R, hR⟩ := hdvd
  have hR0 : R.coeff 0 ≠ 0 := by
    have : Q.coeff j ≠ 0 := by
      have := mt trailingCoeff_eq_zero.mp hQ0
      exact this
    intro h0
    apply this
    rw [hR, coeff_X_pow_mul', if_pos le_rfl]
    simpa using h0
  have hunit : IsUnit (aeval u R) := by
    have e := congrArg (aeval u) (divX_mul_X_add R)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    have e' : aeval u R = algebraMap E _ (R.coeff 0) + u * aeval u R.divX := by
      rw [← e]; ring
    rw [e']
    have key : ∀ w : TruncPoly E N, IsNilpotent (u * w) := fun w => by
      rw [hu, mul_assoc]
      exact Commute.isNilpotent_mul_right (Commute.all _ _) hxn
    have h5 := (key (aeval u R.divX)).isUnit_add_left_of_commute
      ((isUnit_iff_ne_zero.mpr hR0).map (algebraMap E (TruncPoly E N))) (Commute.all _ _)
    exact h5
  have h2 : u ^ j * aeval u R = 0 := by
    rw [← h, hR]; simp
  have h3 : u ^ j = 0 := (hunit.mul_left_eq_zero).mp h2
  rw [hu, mul_pow] at h3
  have h4 : x ^ j = 0 := (hv.pow j).mul_left_eq_zero.mp h3
  apply X_pow_ne_zero_trunc (E := E) N j hj
  rw [map_pow]; exact h4


/-- the `K`-algebra map `E → C`, `e ↦ e + x · D e`, for `x² = 0`. -/
def dualHom (D : Derivation K E E) {C : Type*} [CommRing C] [Algebra K C] [Algebra E C]
    [IsScalarTower K E C] (x : C) (hx : x ^ 2 = 0) : E →ₐ[K] C where
  toFun e := algebraMap E C e + x * algebraMap E C (D e)
  map_one' := by simp
  map_mul' a b := by
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul]
    have : x * x = 0 := by rw [← pow_two]; exact hx
    linear_combination (-(algebraMap E C (D a) * algebraMap E C (D b))) * this
  map_zero' := by simp
  map_add' a b := by simp only [map_add]; ring
  commutes' k := by
    simp [IsScalarTower.algebraMap_apply K E C]

theorem false_of_formallySmooth_finite [Module.Finite K E] [Algebra.FormallySmooth K E]
    (D : Derivation K E E) (a : E) (ha : D a ≠ 0) : False := by
  classical
  set g := minpoly K a with hg
  have hint : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  set gE : Polynomial E := g.map (algebraMap K E) with hgE
  have hgEm : gE.Monic := (minpoly.monic hint).map _
  set N := gE.natDegree with hN
  set B := TruncPoly E N with hB
  set x : B := Ideal.Quotient.mk _ Polynomial.X with hx
  have hxN : x ^ (N + 1) = 0 := by
    rw [hx, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  set J : Ideal B := Ideal.span {x ^ 2} with hJ
  have hJn : IsNilpotent J := ⟨N + 1, by
    rw [hJ, Ideal.span_singleton_pow, ← pow_mul]
    have : x ^ (2 * (N + 1)) = 0 := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by ring, pow_add, hxN, zero_mul]
    rw [this]; simp⟩
  set xb : B ⧸ J := Ideal.Quotient.mk J x with hxb
  have hxb2 : xb ^ 2 = 0 := by
    rw [hxb, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _
  let f : E →ₐ[K] B ⧸ J := dualHom D xb hxb2
  let ψ : E →ₐ[K] B := Algebra.FormallySmooth.lift J hJn f
  have hψ : ∀ e, Ideal.Quotient.mk J (ψ e) = f e := Algebra.FormallySmooth.mk_lift J hJn f
  -- the first order term
  obtain ⟨w, hw⟩ : ∃ w : B, ψ a = algebraMap E B a + x * (algebraMap E B (D a) + x * w) := by
    have h1 : Ideal.Quotient.mk J (ψ a - (algebraMap E B a + x * algebraMap E B (D a))) = 0 := by
      rw [map_sub, hψ]
      simp [f, dualHom, hxb]
    rw [Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_span_singleton'] at h1
    obtain ⟨w, hw⟩ := h1
    refine ⟨w, ?_⟩
    linear_combination -hw
  set u : B := x * (algebraMap E B (D a) + x * w) with hu
  have hunit : IsUnit (algebraMap E B (D a) + x * w) := by
    have : IsNilpotent (x * w) := Commute.isNilpotent_mul_right (Commute.all _ _) ⟨N + 1, hxN⟩
    exact this.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr ha).map (algebraMap E B)) (Commute.all _ _)
  have hQ : aeval u (taylor a gE) = 0 := by
    rw [taylor_apply, aeval_comp]
    simp only [map_add, aeval_X, aeval_C]
    have : u + algebraMap E B a = ψ a := by rw [hw]; ring
    rw [this, hgE, aeval_map_algebraMap, hg, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  exact truncPoly_core N (taylor a gE) (by rw [natDegree_taylor]) 
    (by rw [Ne, taylor_eq_zero]; exact hgEm.ne_zero) u _ rfl hunit hQ


theorem false_of_isStandardSmoothOfRelativeDimension_one
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K E] : False := by
  haveI : Algebra.IsStandardSmooth K E :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  haveI : Algebra.FinitePresentation K E := inferInstance
  haveI : Algebra.FiniteType K E := inferInstance
  haveI : Module.Finite K E := finite_of_finite_type_of_isJacobsonRing K E
  haveI : Algebra.Smooth K E := by
    have h := RingHom.IsStandardSmooth.smooth (f := algebraMap K E)
      (RingHom.isStandardSmooth_algebraMap.mpr inferInstance)
    exact RingHom.smooth_algebraMap.mp h
  haveI : Algebra.FormallySmooth K E := inferInstance
  have hrank : Module.rank E Ω[E⁄K] = 1 := by
    simpa using Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := K)
      (S := E) 1
  haveI : Nontrivial Ω[E⁄K] := rank_pos_iff_nontrivial.mp (by rw [hrank]; exact one_pos)
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[E⁄K])
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual E Ω[E⁄K], φ ω ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hω ((Module.forall_dual_apply_eq_zero_iff E ω).mp hcon)
  obtain ⟨a, ha⟩ : ∃ a, φ (KaehlerDifferential.D K E a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hφ
    have : ω ∈ Submodule.span E (Set.range (KaehlerDifferential.D K E)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ this
    · rintro _ ⟨e, rfl⟩; exact hcon e
    · simp
    · intro _ _ _ _ h1 h2; simp [h1, h2]
    · intro c _ _ h; simp [h]
  exact false_of_formallySmooth_finite (φ.compDer (KaehlerDifferential.D K E)) a ha


theorem false_of_isField_standardSmooth {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]
    (hR : IsField R) (hE : IsField E) [Algebra.IsStandardSmoothOfRelativeDimension 1 R E] :
    False := by
  letI : Field R := hR.toField
  letI : Field E := hE.toField
  exact false_of_isStandardSmoothOfRelativeDimension_one (K := R) (E := E)

theorem isField_of_subsingleton_primeSpectrum {E : Type*} [CommRing E] [IsDomain E]
    (h : ∀ p q : PrimeSpectrum E, p = q) : IsField E := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ?_⟩
  by_contra hcon
  have hne : Ideal.span {a} ≠ ⊤ := by
    intro htop
    apply hcon
    rw [Ideal.span_singleton_eq_top] at htop
    obtain ⟨b, hb⟩ := htop.exists_right_inv
    exact ⟨b, hb⟩
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have := h ⟨⊥, inferInstance⟩ ⟨m, hm.isPrime⟩
  have hm0 : m = ⊥ := (congrArg PrimeSpectrum.asIdeal this).symm
  apply ha
  have : a ∈ m := hle (Ideal.mem_span_singleton_self a)
  rw [hm0] at this
  simpa using this


end


variable {S : Scheme.{u}} {K : Type u} [Field K] {gS : S ⟶ Spec (.of K)}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {r : ℕ} {p : Fin r → S} {V : S.Opens} {G : Set K}
  {J : Type} [Fintype J] {B : J → CodimOne S}

/-- A scheme with a single point, integral, cannot be smooth of relative dimension one over a field
(its residue field would be a finitely generated field extension, hence finite, so the morphism
would be étale). -/
theorem not_smoothOfRelativeDimension_one_of_subsingleton {M : Scheme.{u}} [IsIntegral M]
    (f : M ⟶ Spec (.of K)) (hM : ∀ a b : M, a = b) : ¬ SmoothOfRelativeDimension 1 f := by
  intro h
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ := h.exists_isStandardSmoothOfRelativeDimension x
  obtain rfl : V = ⊤ := top_unique fun y _ => by rw [hM y x]; exact hx
  have hsub : ∀ a b : (Spec (.of K) : Scheme.{u}), a = b := by
    intro a b
    exact Subsingleton.elim (α := PrimeSpectrum K) a b
  obtain rfl : U = ⊤ := top_unique fun y _ => by rw [hsub y (f x)]; exact e hx
  have hR : IsField Γ(Spec (.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  haveI : Nonempty (⊤ : M.Opens) := ⟨⟨x, trivial⟩⟩
  have hE : IsField Γ(M, ⊤) := by
    refine isField_of_subsingleton_primeSpectrum fun p q => ?_
    exact hV.fromSpec.isOpenEmbedding.injective (hM _ _)
  letI : Algebra Γ(Spec (.of K), ⊤) Γ(M, ⊤) := (f.appLE ⊤ ⊤ e).hom.toAlgebra
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(M, ⊤) :=
    hf.toAlgebra
  exact false_of_isField_standardSmooth hR hE

end KLOS.Lsim

end
