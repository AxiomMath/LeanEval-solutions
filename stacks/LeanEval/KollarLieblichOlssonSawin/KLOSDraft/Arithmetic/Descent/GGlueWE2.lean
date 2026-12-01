module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Neron.Specialization.GDefs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Arithmetic.Descent.GGlueWE2Dim

set_option maxSynthPendingDepth 3

/-!
# Relative Weil extension: sub-leaf `exists_sections_testRing`

The supply of `T`-sections for `X = T × V` over an algebraically closed field `K`; used (unprimed) in
`GlueWE.lean`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TensorProduct

open KLOS.Neron.Spec.G

universe u

namespace KLOS.Descent.G

variable {k : Type u} [Field k] {Ab : Type u} [CommRing Ab] [Algebra k Ab] [IsGBase k Ab]

/-- The supply of sections: for `X = Spec ((K ⊗ A') ⊗_K Rr)` over `T = Spec (K ⊗ A')`, `K`
algebraically closed. -/
theorem exists_sections_testRing' [WE2.DimLE1 k Ab] (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    (Rr : Type u) [CommRing Rr] [Algebra K Rr] [IsDomain Rr] [Algebra.Smooth K Rr]
    [Algebra.IsGeometricallyIntegral K Rr]
    (U : (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).Opens)
    (hU : Dense (U : Set (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))))) 
    (hZ : ∀ x : Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)), x ∉ U →
      2 ≤ ringKrullDim ((Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).presheaf.stalk x))
    (hne : U ≠ ⊤) :
    ∃ (sz : Spec (CommRingCat.of (K ⊗[k] Ab)) ⟶
        Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)))
      (t₀ : Spec (CommRingCat.of (K ⊗[k] Ab))),
      sz ≫ Spec.map (CommRingCat.ofHom (algebraMap (K ⊗[k] Ab)
        (testRing (k := k) (Ab := Ab) K Rr))) = 𝟙 _ ∧ sz t₀ ∉ U ∧
      ∀ W : (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))).Opens, sz t₀ ∈ W →
        ∃ u : Spec (CommRingCat.of (K ⊗[k] Ab)) ⟶
            Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)),
          u ≫ Spec.map (CommRingCat.ofHom (algebraMap (K ⊗[k] Ab)
            (testRing (k := k) (Ab := Ab) K Rr))) = 𝟙 _ ∧ (∀ t, u t ∈ U) ∧ u t₀ ∈ W := by
  classical
  -- the closed complement of `U` is `V(I)`
  have hcl := U.isOpen.isClosed_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := testRing (k := k) (Ab := Ab) K Rr)
    ((U : Set (Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr))))ᶜ)).mp hcl
  have hmemU : ∀ x : Spec (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)), x ∈ U ↔
      ¬ I ≤ (x : PrimeSpectrum (testRing (k := k) (Ab := Ab) K Rr)).asIdeal := by
    intro x
    have h := Set.ext_iff.mp hI x
    have h2 : x ∈ PrimeSpectrum.zeroLocus (I : Set (testRing (k := k) (Ab := Ab) K Rr)) ↔
        I ≤ (x : PrimeSpectrum (testRing (k := k) (Ab := Ab) K Rr)).asIdeal :=
      (PrimeSpectrum.mem_zeroLocus _ _).trans SetLike.coe_subset_coe
    have h3 : x ∉ U ↔ I ≤ (x : PrimeSpectrum (testRing (k := k) (Ab := Ab) K Rr)).asIdeal := h.trans h2
    rw [← h3]
    exact not_not.symm
  have hI2 : ∀ Q : Ideal (testRing (k := k) (Ab := Ab) K Rr), Q.IsPrime → I ≤ Q → 2 ≤ Q.height := by
    intro Q hQ hIQ
    let xQ : PrimeSpectrum (testRing (k := k) (Ab := Ab) K Rr) := ⟨Q, hQ⟩
    have hx := hZ xQ (fun h => (hmemU xQ).mp h hIQ)
    have hx2 := WE2.stalk_dim_eq_height (CommRingCat.of (testRing (k := k) (Ab := Ab) K Rr)) xQ
    rw [hx2] at hx
    have hx3 : ((2 : ℕ∞) : WithBot ℕ∞) ≤ (Q.height : WithBot ℕ∞) := hx
    exact WithBot.coe_le_coe.mp hx3
  obtain ⟨r, hr0, hrI⟩ := WE2.exists_mem_of_height K Rr I hI2
  have hIne : I ≠ ⊤ := by
    obtain ⟨x, hxU⟩ : ∃ x, x ∉ U := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun x _ => h x)
    intro hI'
    have := (not_not.mp (fun h => hxU ((hmemU x).mpr h)))
    rw [hI'] at this
    exact (x : PrimeSpectrum (testRing (k := k) (Ab := Ab) K Rr)).isPrime.ne_top (top_le_iff.mp this)
  haveI : Nontrivial (testRing (k := k) (Ab := Ab) K Rr ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  haveI : Algebra.FiniteType K Rr := inferInstance
  haveI : Algebra.FiniteType K (K ⊗[k] Ab) := inferInstance
  haveI : Algebra.FiniteType K (testRing (k := k) (Ab := Ab) K Rr) :=
    WE2.finiteType_tensor K (K ⊗[k] Ab) Rr
  haveI : Algebra.FiniteType K (testRing (k := k) (Ab := Ab) K Rr ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I)
      (Ideal.Quotient.mkₐ_surjective K I)
  obtain ⟨φ⟩ := exists_algHom_of_finiteType K (testRing (k := k) (Ab := Ab) K Rr ⧸ I)
  let χ : testRing (k := k) (Ab := Ab) K Rr →ₐ[K] K := φ.comp (Ideal.Quotient.mkₐ K I)
  have hχI : ∀ i ∈ I, χ i = 0 := fun i hi => by
    simp [χ, (Ideal.Quotient.eq_zero_iff_mem).mpr hi]
  let χB : (K ⊗[k] Ab) →ₐ[K] K :=
    χ.comp (IsScalarTower.toAlgHom K (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr))
  let ρ₀ : Rr →ₐ[K] K := χ.comp Algebra.TensorProduct.includeRight
  let ε : testRing (k := k) (Ab := Ab) K Rr →ₐ[K] Rr :=
    Algebra.TensorProduct.lift ((Algebra.ofId K Rr).comp χB) (AlgHom.id K Rr)
      (fun _ _ => Commute.all _ _)
  have hεa : ∀ b : K ⊗[k] Ab,
      ε (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) b) =
        algebraMap K Rr (χB b) := by
    intro b
    show ε (b ⊗ₜ[K] (1 : Rr)) = _
    simp [ε]
  have hεb : ∀ x : Rr, ε (Algebra.TensorProduct.includeRight x) = x := by
    intro x
    simp [ε]
  have hχB : ∀ b : K ⊗[k] Ab,
      χ (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) b) = χB b := fun b => rfl
  have hερ : ∀ ρ : Rr →ₐ[K] K, ∀ g, ρ (ε g) = χB (rhoS (k := k) (Ab := Ab) K Rr ρ g) := by
    intro ρ
    have : ρ.comp ε = χB.comp (rhoS (k := k) (Ab := Ab) K Rr ρ) := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun b => ?_) (AlgHom.ext fun x => ?_)
      · show ρ (ε (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) b)) =
          χB (rhoS (k := k) (Ab := Ab) K Rr ρ (algebraMap (K ⊗[k] Ab)
            (testRing (k := k) (Ab := Ab) K Rr) b))
        rw [hεa, rhoS_algebraMap]
        simp
      · show ρ (ε (Algebra.TensorProduct.includeRight x)) =
          χB (rhoS (k := k) (Ab := Ab) K Rr ρ (Algebra.TensorProduct.includeRight x))
        rw [hεb, rhoS_includeRight]
        simpa using (χB.commutes (ρ x)).symm
    exact fun g => congrArg (fun F => F g) this
  have hε0 : ∀ g, ρ₀ (ε g) = χ g := by
    intro g
    have : ρ₀.comp ε = χ := by
      refine Algebra.TensorProduct.ext (AlgHom.ext fun b => ?_) (AlgHom.ext fun x => ?_)
      · show ρ₀ (ε (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) b)) =
          χ (algebraMap (K ⊗[k] Ab) (testRing (k := k) (Ab := Ab) K Rr) b)
        rw [hεa, hχB]
        simp
      · show ρ₀ (ε (Algebra.TensorProduct.includeRight x)) =
          χ (Algebra.TensorProduct.includeRight x)
        rw [hεb]; rfl
    exact congrArg (fun F => F g) this
  -- points
  let B := K ⊗[k] Ab
  let S := testRing (k := k) (Ab := Ab) K Rr
  let t₀ : Spec (CommRingCat.of B) :=
    PrimeSpectrum.comap χB.toRingHom (⟨⊥, inferInstance⟩ : PrimeSpectrum K)
  have hsec : ∀ ρ : Rr →ₐ[K] K,
      Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap B S)) = 𝟙 _ := by
    intro ρ
    rw [← Spec.map_comp]
    have : CommRingCat.ofHom (algebraMap B S) ≫ CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom
        = 𝟙 (CommRingCat.of B) :=
      CommRingCat.hom_ext (RingHom.ext fun a => rhoS_algebraMap K Rr ρ a)
    rw [this, Spec.map_id]
  have hp : ∀ (ρ : Rr →ₐ[K] K) (g : S),
      g ∈ ((Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom) t₀ :
        Spec (CommRingCat.of S)) : PrimeSpectrum S).asIdeal ↔ ρ (ε g) = 0 := by
    intro ρ g
    rw [hερ]
    rfl
  refine ⟨Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ₀).toRingHom), t₀, hsec ρ₀, ?_, ?_⟩
  · intro hU'
    refine (hmemU _).mp hU' fun i hi => ?_
    rw [hp, hε0]
    exact hχI i hi
  · intro W hW
    obtain ⟨_, ⟨g, rfl⟩, hzg, hgW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ₀).toRingHom) t₀ ∈
          (show Set (PrimeSpectrum S) from (W : Set (Spec (CommRingCat.of S)))) from hW)
        (show IsOpen (show Set (PrimeSpectrum S) from (W : Set (Spec (CommRingCat.of S)))) from W.isOpen)
    have hg0 : ρ₀ (ε g) ≠ 0 := fun h => hzg ((hp ρ₀ g).mpr h)
    have hεg : ε g ≠ 0 := fun h => hg0 (by rw [h, map_zero])
    obtain ⟨ρ, hρ⟩ := WE2.exists_point_ne K Rr (r * ε g) (mul_ne_zero hr0 hεg)
    rw [map_mul] at hρ
    have hρr : ρ r ≠ 0 := left_ne_zero_of_mul hρ
    have hρg : ρ (ε g) ≠ 0 := right_ne_zero_of_mul hρ
    refine ⟨Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom), hsec ρ, ?_, ?_⟩
    · intro t
      rw [hmemU]
      intro hle
      have h1 : (Algebra.TensorProduct.includeRight r : S) ∈
          ((Spec.map (CommRingCat.ofHom (rhoS (k := k) (Ab := Ab) K Rr ρ).toRingHom) t :
            Spec (CommRingCat.of S)) : PrimeSpectrum S).asIdeal := hle hrI
      have h2 : rhoS (k := k) (Ab := Ab) K Rr ρ (Algebra.TensorProduct.includeRight r) ∈
          (t : PrimeSpectrum B).asIdeal := h1
      rw [rhoS_includeRight] at h2
      exact (t : PrimeSpectrum B).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h2 ((isUnit_iff_ne_zero.mpr hρr).map _))
    · exact hgW (show _ ∈ PrimeSpectrum.basicOpen g from fun h => hρg ((hp ρ g).mp h))

end KLOS.Descent.G

end
