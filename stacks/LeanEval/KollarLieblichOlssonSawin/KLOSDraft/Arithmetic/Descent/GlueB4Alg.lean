module

public import Mathlib
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.Calc.TensorFields
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GlueB4

set_option maxSynthPendingDepth 3

/-!
# G3-glue-B4, algebra half of spreading out

`exists_spread_algebra`: a smooth finitely generated `K`-domain `R` (`K` algebraically closed) with two
`K`-points comes from a smooth geometrically integral algebra `Rr` over a finitely generated subfield
`k₁ ⊇ k₀` of `K`, with `R ≅ K ⊗_{k₁} Rr` and the two points defined over `k₁`.
-/

@[expose] public noncomputable section

open TensorProduct

universe u

namespace KLOS.Descent.Glue

namespace B4


theorem exists_lift_mvPoly {k1 K : Type*} [Field k1] [Field K] [Algebra k1 K] {σ : Type*}
    (p : MvPolynomial σ K) (hp : ∀ c ∈ p.coeffs, c ∈ Set.range (algebraMap k1 K)) :
    ∃ q : MvPolynomial σ k1, MvPolynomial.map (algebraMap k1 K) q = p := by
  classical
  let g : K → k1 := Function.invFun (algebraMap k1 K)
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (g (p.coeff m)), ?_⟩
  conv_rhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.map_monomial]
  congr 1
  exact Function.invFun_eq (hp _ (MvPolynomial.coeff_mem_coeffs m (MvPolynomial.mem_support_iff.mp hm)))


section Ring

variable {k1 K R : Type*} [Field k1] [Field K] [Algebra k1 K] [CommRing R] [Algebra K R] {n : ℕ}

/-- the descended ideal -/
def descIdeal (s : Finset (MvPolynomial (Fin n) K)) : Ideal (MvPolynomial (Fin n) k1) :=
  Ideal.span {q | MvPolynomial.map (algebraMap k1 K) q ∈ s}

theorem flat_of_field (k1 M : Type*) [Field k1] [CommRing M] [Algebra k1 M] : Module.Flat k1 M :=
  inferInstance

theorem faithfullyFlat_of_field (k1 K : Type*) [Field k1] [Field K] [Algebra k1 K] :
    Module.FaithfullyFlat k1 K := inferInstance

/-- the descended algebra -/
abbrev DescRing (k1 : Type*) [Field k1] {K : Type*} [Field K] [Algebra k1 K] {n : ℕ}
    (s : Finset (MvPolynomial (Fin n) K)) : Type _ :=
  MvPolynomial (Fin n) k1 ⧸ descIdeal (K := K) s

instance {k1 : Type*} [Field k1] {K : Type*} [Field K] [Algebra k1 K] {n : ℕ}
    (s : Finset (MvPolynomial (Fin n) K)) : CommRing (DescRing k1 s) := inferInstanceAs (CommRing (_ ⧸ _))

instance {k1 : Type*} [Field k1] {K : Type*} [Field K] [Algebra k1 K] {n : ℕ}
    (s : Finset (MvPolynomial (Fin n) K)) : Algebra k1 (DescRing k1 s) :=
  Ideal.Quotient.algebra k1

theorem exists_descent_ring (f : MvPolynomial (Fin n) K →ₐ[K] R) (hf : Function.Surjective f)
    (s : Finset (MvPolynomial (Fin n) K)) (hs : Ideal.span (s : Set _) = RingHom.ker f)
    (hlift : ∀ p ∈ s, ∃ q : MvPolynomial (Fin n) k1, MvPolynomial.map (algebraMap k1 K) q = p) :
    ∃ e : K ⊗[k1] (MvPolynomial (Fin n) k1 ⧸ descIdeal (K := K) s) ≃ₐ[K] R,
      ∀ q : MvPolynomial (Fin n) k1,
        e (1 ⊗ₜ[k1] Ideal.Quotient.mk _ q) = f (MvPolynomial.map (algebraMap k1 K) q) := by
  classical
  let I := descIdeal (k1 := k1) (K := K) s
  let P1 := MvPolynomial (Fin n) k1
  let π : P1 →ₐ[k1] (P1 ⧸ I) := Ideal.Quotient.mkₐ k1 I
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k1 I
  let T := MvPolynomial.algebraTensorAlgEquiv (σ := Fin n) k1 K
  let M : K ⊗[k1] P1 →ₐ[K] K ⊗[k1] (P1 ⧸ I) := Algebra.TensorProduct.map (AlgHom.id K K) π
  have hM : Function.Surjective M :=
    Algebra.TensorProduct.map_surjective (AlgHom.id K K) π Function.surjective_id hπ
  let Θ : K ⊗[k1] P1 →ₐ[K] R := f.comp T.toAlgHom
  have h1 : RingHom.ker M = Ideal.map Algebra.TensorProduct.includeRight (RingHom.ker π) :=
    Algebra.TensorProduct.lTensor_ker π hπ
  have h2 : RingHom.ker π = I := Ideal.Quotient.mkₐ_ker k1 I
  have hTinc : ∀ q : P1, T (Algebra.TensorProduct.includeRight q) =
      MvPolynomial.map (algebraMap k1 K) q := by
    intro q
    simp [T, MvPolynomial.algebraTensorAlgEquiv_tmul]
  have h3 : Ideal.map (T : K ⊗[k1] P1 →+* MvPolynomial (Fin n) K) (RingHom.ker M) =
      Ideal.span (s : Set _) := by
    rw [h1, h2]
    simp only [I, descIdeal, Ideal.map_span, Set.image_image]
    congr 1
    ext p
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have := hTinc q
      show T _ ∈ (s : Set _)
      rw [this]
      exact hq
    · intro hp
      obtain ⟨q, rfl⟩ := hlift p hp
      exact ⟨q, hp, by simpa using hTinc q⟩
  have hTbij : Function.Bijective (T : K ⊗[k1] P1 →+* MvPolynomial (Fin n) K) := T.bijective
  have hker : RingHom.ker M = RingHom.ker Θ := by
    ext x
    have hx : x ∈ RingHom.ker M ↔ (T : K ⊗[k1] P1 →+* MvPolynomial (Fin n) K) x ∈
        Ideal.map (T : K ⊗[k1] P1 →+* MvPolynomial (Fin n) K) (RingHom.ker M) := by
      rw [← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hTbij]
    rw [hx, h3, hs]
    rfl
  let E1 := Ideal.quotientKerAlgEquivOfSurjective hM
  let Φ : (K ⊗[k1] P1) ⧸ RingHom.ker M →ₐ[K] R :=
    Ideal.Quotient.liftₐ (RingHom.ker M) Θ (fun a ha => by rw [hker] at ha; exact ha)
  have hΦ : ∀ x, Φ (Ideal.Quotient.mk _ x) = Θ x := fun x => rfl
  have hΦinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [hΦ] at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, hker]
    exact hy
  have hΦsurj : Function.Surjective Φ := by
    intro r
    obtain ⟨x, hx⟩ := (hf.comp T.surjective) r
    exact ⟨Ideal.Quotient.mk _ x, by rw [hΦ]; exact hx⟩
  let e := AlgEquiv.ofBijective (Φ.comp E1.symm.toAlgHom)
    ⟨hΦinj.comp E1.symm.injective, hΦsurj.comp E1.symm.surjective⟩
  refine ⟨e, fun q => ?_⟩
  have h4 : (1 : K) ⊗ₜ[k1] Ideal.Quotient.mk I q = M (Algebra.TensorProduct.includeRight q) := by
    simp [M, π]
  have h5 : E1.symm (M (Algebra.TensorProduct.includeRight q)) =
      Ideal.Quotient.mk _ (Algebra.TensorProduct.includeRight q) := by
    rw [AlgEquiv.symm_apply_eq]; rfl
  show Φ (E1.symm _) = _
  rw [h4, h5, hΦ]
  show f (T _) = _
  rw [hTinc]



theorem exists_descent_point (f : MvPolynomial (Fin n) K →ₐ[K] R)
    (s : Finset (MvPolynomial (Fin n) K)) (hs : Ideal.span (s : Set _) = RingHom.ker f)
    (g : R →ₐ[K] K)
    (hg : ∀ i, g (f (MvPolynomial.X i)) ∈ Set.range (algebraMap k1 K)) :
    ∃ g0 : (MvPolynomial (Fin n) k1 ⧸ descIdeal (K := K) s) →ₐ[k1] K,
      ∀ q : MvPolynomial (Fin n) k1, g0 (Ideal.Quotient.mk _ q) =
        g (f (MvPolynomial.map (algebraMap k1 K) q)) := by
  classical
  choose c hc using hg
  let g1 : MvPolynomial (Fin n) k1 →ₐ[k1] K := MvPolynomial.aeval (fun i => algebraMap k1 K (c i))
  have key : ∀ q : MvPolynomial (Fin n) k1,
      g (f (MvPolynomial.map (algebraMap k1 K) q)) = g1 q := by
    intro q
    have : (g.toRingHom.comp (f.toRingHom.comp (MvPolynomial.map (algebraMap k1 K)))) =
        g1.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [g1, ← MvPolynomial.algebraMap_eq]
      · simp [g1, hc]
    exact RingHom.congr_fun this q
  have hI : ∀ a ∈ descIdeal (k1 := k1) (K := K) s, g1 a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      rw [← key]
      have : f (MvPolynomial.map (algebraMap k1 K) x) = 0 := by
        have h1 : MvPolynomial.map (algebraMap k1 K) x ∈ RingHom.ker f := by
          rw [← hs]; exact Ideal.subset_span hx
        exact h1
      rw [this, map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul x y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]
  refine ⟨Ideal.Quotient.liftₐ _ g1 hI, fun q => ?_⟩
  rw [key]; rfl

theorem exists_descent_point_rat (f : MvPolynomial (Fin n) K →ₐ[K] R)
    (s : Finset (MvPolynomial (Fin n) K)) (hs : Ideal.span (s : Set _) = RingHom.ker f)
    (g : R →ₐ[K] K)
    (hg : ∀ i, g (f (MvPolynomial.X i)) ∈ Set.range (algebraMap k1 K)) :
    ∃ g0 : (MvPolynomial (Fin n) k1 ⧸ descIdeal (K := K) s) →ₐ[k1] k1,
      ∀ q : MvPolynomial (Fin n) k1, algebraMap k1 K (g0 (Ideal.Quotient.mk _ q)) =
        g (f (MvPolynomial.map (algebraMap k1 K) q)) := by
  classical
  choose c hc using hg
  let g1 : MvPolynomial (Fin n) k1 →ₐ[k1] k1 := MvPolynomial.aeval c
  have key : ∀ q : MvPolynomial (Fin n) k1,
      g (f (MvPolynomial.map (algebraMap k1 K) q)) = algebraMap k1 K (g1 q) := by
    intro q
    have : (g.toRingHom.comp (f.toRingHom.comp (MvPolynomial.map (algebraMap k1 K)))) =
        (algebraMap k1 K).comp g1.toRingHom := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
      · simp [g1, ← MvPolynomial.algebraMap_eq]
      · simp [g1, hc]
    exact RingHom.congr_fun this q
  have hI : ∀ a ∈ descIdeal (k1 := k1) (K := K) s, g1 a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      apply (algebraMap k1 K).injective
      rw [← key, map_zero]
      have : f (MvPolynomial.map (algebraMap k1 K) x) = 0 := by
        have h1 : MvPolynomial.map (algebraMap k1 K) x ∈ RingHom.ker f := by
          rw [← hs]; exact Ideal.subset_span hx
        exact h1
      rw [this, map_zero]
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul x y _ hy => rw [smul_eq_mul, map_mul, hy, mul_zero]
  refine ⟨Ideal.Quotient.liftₐ _ g1 hI, fun q => ?_⟩
  rw [key]; rfl

end Ring


theorem isDomain_tensor_of_equiv {k1 K Rr R : Type u} [Field k1] [Field K] [IsAlgClosed K]
    [Algebra k1 K] [CommRing Rr] [Algebra k1 Rr] [CommRing R] [Algebra K R] [IsDomain R]
    (e : K ⊗[k1] Rr ≃ₐ[K] R) (k' : Type u) [Field k'] [Algebra k1 k'] :
    IsDomain (Rr ⊗[k1] k') := by
  classical
  let A := K ⊗[k1] k'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let Ω := A ⧸ m
  letI : Field Ω := Ideal.Quotient.field m
  let ι1 : k' →ₐ[k1] Ω := (Ideal.Quotient.mkₐ k1 m).comp Algebra.TensorProduct.includeRight
  have hι1 : Function.Injective ι1 := (ι1 : k' →+* Ω).injective
  have hinj : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k1 Rr) ι1) :=
    Module.Flat.lTensor_preserves_injective_linearMap (R := k1) (M := Rr) ι1.toLinearMap hι1
  have hΩ : IsDomain (Rr ⊗[k1] Ω) := by
    have e1 : Ω ⊗[K] (K ⊗[k1] Rr) ≃ₐ[K] Ω ⊗[k1] Rr :=
      Algebra.TensorProduct.cancelBaseChange k1 K K Ω Rr
    have e2 : Ω ⊗[K] (K ⊗[k1] Rr) ≃ₐ[K] Ω ⊗[K] R :=
      Algebra.TensorProduct.congr AlgEquiv.refl e
    have e3 : Ω ⊗[K] R ≃ₐ[K] R ⊗[K] Ω := Algebra.TensorProduct.comm K Ω R
    have e4 : Ω ⊗[k1] Rr ≃ₐ[k1] Rr ⊗[k1] Ω := Algebra.TensorProduct.comm k1 Ω Rr
    haveI : IsDomain (R ⊗[K] Ω) := KLOS.Chow.N1.Calc.BaseChange.isDomain_tensor_of_isDomain K R Ω
    have e5 : Rr ⊗[k1] Ω ≃+* R ⊗[K] Ω :=
      (e4.symm.toRingEquiv.trans e1.symm.toRingEquiv).trans (e2.toRingEquiv.trans e3.toRingEquiv)
    exact e5.toMulEquiv.isDomain _
  exact Function.Injective.isDomain
    (Algebra.TensorProduct.map (AlgHom.id k1 Rr) ι1).toRingHom hinj

end B4

theorem exists_spread_algebra {k K R : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [IsDomain R] [Algebra.Smooth K R] (w w' : R →ₐ[K] K)
    (k0 : IntermediateField k K) (hk0 : k0.FG) :
    ∃ (k1 : IntermediateField k K) (_ : k0 ≤ k1) (_ : k1.FG) (Rr : Type u) (_ : CommRing Rr)
      (_ : Algebra k1 Rr) (_ : IsDomain Rr) (_ : Algebra.Smooth k1 Rr)
      (_ : Algebra.IsGeometricallyIntegral k1 Rr) (e : K ⊗[k1] Rr ≃ₐ[K] R)
      (w₀ w₀' : Rr →ₐ[k1] K),
      (∀ r, w (e (1 ⊗ₜ[k1] r)) = w₀ r) ∧ (∀ r, w' (e (1 ⊗ₜ[k1] r)) = w₀' r) := by
  classical
  obtain ⟨n, f, hf, hker⟩ := (inferInstance : Algebra.FinitePresentation K R).out
  obtain ⟨s, hs⟩ := hker
  let C : Finset K := s.biUnion MvPolynomial.coeffs ∪
    (Finset.univ.image fun i : Fin n => w (f (MvPolynomial.X i))) ∪
    (Finset.univ.image fun i : Fin n => w' (f (MvPolynomial.X i)))
  let k1 : IntermediateField k K := k0 ⊔ IntermediateField.adjoin k (C : Set K)
  have hk1 : k1.FG := IntermediateField.fg_sup hk0 (IntermediateField.fg_adjoin_finset C)
  have hC : ∀ c ∈ C, c ∈ Set.range (algebraMap k1 K) := fun c hc =>
    ⟨⟨c, le_sup_right (a := k0) (IntermediateField.subset_adjoin k (C : Set K) hc)⟩, rfl⟩
  have hlift : ∀ p ∈ s, ∃ q : MvPolynomial (Fin n) k1,
      MvPolynomial.map (algebraMap k1 K) q = p := fun p hp =>
    B4.exists_lift_mvPoly p fun c hc => hC c (by
      simp only [C, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl (Or.inl ⟨p, hp, hc⟩))
  obtain ⟨e, he⟩ := B4.exists_descent_ring (k1 := k1) f hf s hs hlift
  obtain ⟨w₀, hw₀⟩ := B4.exists_descent_point (k1 := k1) f s hs w fun i => hC _ (by
    simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, rfl⟩))
  obtain ⟨w₀', hw₀'⟩ := B4.exists_descent_point (k1 := k1) f s hs w' fun i => hC _ (by
    simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨i, rfl⟩)
  refine ⟨k1, le_sup_left, hk1, _, inferInstance, inferInstance, ?_, ?_, ?_, e, w₀, w₀', ?_, ?_⟩
  · -- domain
    haveI := B4.flat_of_field k1 (B4.DescRing k1 s)
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeRight : _ →ₐ[k1] K ⊗[k1] (B4.DescRing k1 s)) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k1 K).injective
    exact Function.Injective.isDomain
      ((e.toRingEquiv.toRingHom).comp
        (Algebra.TensorProduct.includeRight : _ →ₐ[k1] K ⊗[k1] (B4.DescRing k1 s)).toRingHom) (e.injective.comp hinj)
  · -- smooth
    haveI : Algebra.Smooth K (K ⊗[k1] (B4.DescRing k1 s)) :=
      Algebra.Smooth.of_equiv e.symm
    haveI := B4.faithfullyFlat_of_field k1 K
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  · -- geometrically integral
    refine (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).2 ?_
    intro k' _ _
    exact B4.isDomain_tensor_of_equiv e k'
  · intro r
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [he, hw₀]
  · intro r
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [he, hw₀']

theorem exists_spread_algebra_pts {k K R : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    [CommRing R] [Algebra K R] [IsDomain R] [Algebra.Smooth K R] {m : ℕ}
    (ws : Fin m → (R →ₐ[K] K)) (k0 : IntermediateField k K) (hk0 : k0.FG) :
    ∃ (k1 : IntermediateField k K) (_ : k0 ≤ k1) (_ : k1.FG) (Rr : Type u) (_ : CommRing Rr)
      (_ : Algebra k1 Rr) (_ : IsDomain Rr) (_ : Algebra.Smooth k1 Rr)
      (_ : Algebra.IsGeometricallyIntegral k1 Rr) (e : K ⊗[k1] Rr ≃ₐ[K] R)
      (w₀ : Fin m → (Rr →ₐ[k1] k1)),
      ∀ i r, ws i (e (1 ⊗ₜ[k1] r)) = algebraMap k1 K (w₀ i r) := by
  classical
  obtain ⟨n, f, hf, hker⟩ := (inferInstance : Algebra.FinitePresentation K R).out
  obtain ⟨s, hs⟩ := hker
  let C : Finset K := s.biUnion MvPolynomial.coeffs ∪
    (Finset.univ.image fun p : Fin m × Fin n => ws p.1 (f (MvPolynomial.X p.2)))
  let k1 : IntermediateField k K := k0 ⊔ IntermediateField.adjoin k (C : Set K)
  have hk1 : k1.FG := IntermediateField.fg_sup hk0 (IntermediateField.fg_adjoin_finset C)
  have hC : ∀ c ∈ C, c ∈ Set.range (algebraMap k1 K) := fun c hc =>
    ⟨⟨c, le_sup_right (a := k0) (IntermediateField.subset_adjoin k (C : Set K) hc)⟩, rfl⟩
  have hlift : ∀ p ∈ s, ∃ q : MvPolynomial (Fin n) k1,
      MvPolynomial.map (algebraMap k1 K) q = p := fun p hp =>
    B4.exists_lift_mvPoly p fun c hc => hC c (by
      simp only [C, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inl ⟨p, hp, hc⟩)
  obtain ⟨e, he⟩ := B4.exists_descent_ring (k1 := k1) f hf s hs hlift
  have hpt : ∀ i, ∃ g0 : (MvPolynomial (Fin n) k1 ⧸ B4.descIdeal (K := K) s) →ₐ[k1] k1,
      ∀ q, algebraMap k1 K (g0 (Ideal.Quotient.mk _ q)) =
        ws i (f (MvPolynomial.map (algebraMap k1 K) q)) := fun i =>
    B4.exists_descent_point_rat (k1 := k1) f s hs (ws i) fun l => hC _ (by
      simp only [C, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨(i, l), rfl⟩)
  choose w₀ hw₀ using hpt
  refine ⟨k1, le_sup_left, hk1, _, inferInstance, inferInstance, ?_, ?_, ?_, e, w₀, ?_⟩
  · haveI := B4.flat_of_field k1 (B4.DescRing k1 s)
    have hinj : Function.Injective
        (Algebra.TensorProduct.includeRight : _ →ₐ[k1] K ⊗[k1] (B4.DescRing k1 s)) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap k1 K).injective
    exact Function.Injective.isDomain
      ((e.toRingEquiv.toRingHom).comp
        (Algebra.TensorProduct.includeRight : _ →ₐ[k1] K ⊗[k1] (B4.DescRing k1 s)).toRingHom)
      (e.injective.comp hinj)
  · haveI : Algebra.Smooth K (K ⊗[k1] (B4.DescRing k1 s)) := Algebra.Smooth.of_equiv e.symm
    haveI := B4.faithfullyFlat_of_field k1 K
    exact Algebra.Smooth.of_smooth_tensorProduct_of_faithfullyFlat K
  · refine (Algebra.isGeometricallyIntegral_iff_isDomain_tensorProduct _ _).2 ?_
    intro k' _ _
    exact B4.isDomain_tensor_of_equiv e k'
  · intro i r
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective r
    rw [he, hw₀]

end KLOS.Descent.Glue

end
