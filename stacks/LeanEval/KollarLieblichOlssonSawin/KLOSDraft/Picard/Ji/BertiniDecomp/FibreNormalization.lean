module

public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import StacksFrontier.RingTheory.NoetherNormalization
public import StacksFrontier.RingTheory.KrullDimension.FiniteTypeOverField

set_option maxSynthPendingDepth 3

/-!
# Generic fibre normalization (algebraic core of the fibre dimension theorem)

For an injective map `D → C` of finitely generated domains over an algebraically closed field `k`,
Noether normalization over `D` (Stacks 07NA) shows that, over a dense open subset of `Spec D`,
the fibres of `Spec C → Spec D` surject (on `k`-points, off a hypersurface of `𝔸^d`) onto `𝔸^d`,
where `dim C ≤ dim D + d`.
-/

@[expose] public noncomputable section

open MvPolynomial Algebra

namespace KLOS.Ji

/-- Lying over for `k`-points: an integral `k`-algebra map `g : A → B` with `B` of finite type over
an algebraically closed field, and a `k`-point `θ` of `A` killing `ker g`, extends to a `k`-point
of `B`. -/
theorem exists_algHom_comp_eq {k : Type*} [Field k] [IsAlgClosed k]
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k B] (g : A →ₐ[k] B) (hg : g.toRingHom.IsIntegral) (θ : A →ₐ[k] k)
    (hker : RingHom.ker g.toRingHom ≤ RingHom.ker θ.toRingHom) :
    ∃ φ : B →ₐ[k] k, φ.comp g = θ := by
  letI : Algebra A B := g.toRingHom.toAlgebra
  haveI : Algebra.IsIntegral A B := ⟨hg⟩
  have hsurj : Function.Surjective θ.toRingHom := fun r => ⟨algebraMap k A r, by simp⟩
  haveI : (RingHom.ker θ.toRingHom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hsurj
  obtain ⟨Q, hQ, hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := B) (RingHom.ker θ.toRingHom) hker
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  haveI : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  haveI : Algebra.IsIntegral k (B ⧸ Q) := inferInstance
  have hbij : Function.Bijective (algebraMap k (B ⧸ Q)) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : k ≃ₐ[k] (B ⧸ Q) := AlgEquiv.ofBijective (Algebra.ofId k (B ⧸ Q)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k Q), ?_⟩
  ext a
  show e.symm (Ideal.Quotient.mk Q (g a)) = θ a
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  have h1 : a - algebraMap k A (θ a) ∈ RingHom.ker θ.toRingHom := by
    simp
  rw [← hQc] at h1
  have h2 : g (a - algebraMap k A (θ a)) ∈ Q := h1
  rw [map_sub, AlgHom.commutes] at h2
  have := (Ideal.Quotient.eq).mpr h2
  exact this


/-- Extension of a `k`-point of a subring `T ⊆ C` (with `f ∈ T`, `φ f ≠ 0`, and every `f^n x`
eventually in `T`) to a `k`-point of `C`. -/
theorem exists_ringHom_extend {k : Type*} [Field k] {C : Type*} [CommRing C]
    (T : Subring C) (f : C) (hf : f ∈ T) (hT : ∀ x : C, ∃ n : ℕ, f ^ n * x ∈ T)
    (φ : T →+* k) (hφ : φ ⟨f, hf⟩ ≠ 0) :
    ∃ ψ : C →+* k, ∀ s : T, ψ s = φ s := by
  set u : k := φ ⟨f, hf⟩ with hu
  have hpow : ∀ N : ℕ, φ (⟨f, hf⟩ ^ N) = u ^ N := fun N => by rw [map_pow]
  let val : ∀ (c : C) (N : ℕ), f ^ N * c ∈ T → k := fun c N h => φ ⟨f ^ N * c, h⟩ / u ^ N
  have hindep : ∀ c N M (h : f ^ N * c ∈ T) (h' : f ^ M * c ∈ T), val c N h = val c M h' := by
    intro c N M h h'
    have hu0 : ∀ n : ℕ, u ^ n ≠ 0 := fun n => pow_ne_zero n hφ
    simp only [val]
    rw [div_eq_div_iff (hu0 N) (hu0 M)]
    rw [← hpow, ← hpow, ← map_mul, ← map_mul]
    congr 1
    ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow]
    ring
  choose n hn using hT
  let ψ : C → k := fun c => val c (n c) (hn c)
  have hψ : ∀ c N (h : f ^ N * c ∈ T), ψ c = val c N h := fun c N h => hindep _ _ _ _ _
  have hu0 : ∀ n : ℕ, u ^ n ≠ 0 := fun n => pow_ne_zero n hφ
  refine ⟨{ toFun := ψ
            map_one' := ?_
            map_mul' := ?_
            map_zero' := ?_
            map_add' := ?_ }, ?_⟩
  · have h1 : f ^ 0 * (1 : C) ∈ T := by simpa using T.one_mem
    rw [hψ 1 0 h1]
    simp only [val]
    have : (⟨f ^ 0 * 1, h1⟩ : T) = 1 := Subtype.ext (by simp)
    rw [this, map_one]; simp
  · intro c d
    have hc := hn c
    have hd := hn d
    have hcd : f ^ (n c + n d) * (c * d) ∈ T := by
      have : f ^ (n c + n d) * (c * d) = (f ^ n c * c) * (f ^ n d * d) := by ring
      rw [this]; exact T.mul_mem hc hd
    show ψ (c * d) = ψ c * ψ d
    rw [hψ _ _ hcd, hψ c _ hc, hψ d _ hd]
    simp only [val]
    have : (⟨f ^ (n c + n d) * (c * d), hcd⟩ : T) = ⟨f ^ n c * c, hc⟩ * ⟨f ^ n d * d, hd⟩ :=
      Subtype.ext (by simp only [Subring.coe_mul]; ring)
    rw [this, map_mul, pow_add, div_mul_div_comm]
  · have h1 : f ^ 0 * (0 : C) ∈ T := by simpa using T.zero_mem
    show ψ 0 = 0
    rw [hψ 0 0 h1]
    simp only [val]
    have : (⟨f ^ 0 * 0, h1⟩ : T) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]; simp
  · intro c d
    have hc := hn c
    have hd := hn d
    have hc' : f ^ (n c + n d) * c ∈ T := by
      have : f ^ (n c + n d) * c = f ^ n d * (f ^ n c * c) := by ring
      rw [this]; exact T.mul_mem (Subring.pow_mem T hf _) hc
    have hd' : f ^ (n c + n d) * d ∈ T := by
      have : f ^ (n c + n d) * d = f ^ n c * (f ^ n d * d) := by ring
      rw [this]; exact T.mul_mem (Subring.pow_mem T hf _) hd
    have hcd : f ^ (n c + n d) * (c + d) ∈ T := by
      have : f ^ (n c + n d) * (c + d) = f ^ (n c + n d) * c + f ^ (n c + n d) * d := by ring
      rw [this]; exact T.add_mem hc' hd'
    show ψ (c + d) = ψ c + ψ d
    rw [hψ _ _ hcd, hψ c _ hc', hψ d _ hd']
    simp only [val]
    have : (⟨f ^ (n c + n d) * (c + d), hcd⟩ : T) = ⟨_, hc'⟩ + ⟨_, hd'⟩ :=
      Subtype.ext (by simp only [Subring.coe_add]; ring)
    rw [this, map_add, add_div]
  · intro s
    have h1 : f ^ 0 * (s : C) ∈ T := by simpa using s.2
    show ψ s = φ s
    rw [hψ _ 0 h1]
    simp only [val]
    have : (⟨f ^ 0 * (s : C), h1⟩ : T) = s := Subtype.ext (by simp)
    rw [this]; simp


/-- Krull dimension of an algebraic extension of finite type domains over a field. -/
theorem ringKrullDim_eq_of_isAlgebraic (k : Type*) [Field k] (R C : Type*)
    [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    [Algebra R C] [IsScalarTower k R C] [FaithfulSMul R C] [Algebra.IsAlgebraic R C] :
    ringKrullDim C = ringKrullDim R := by
  have hC := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{_, _, _, 0} k C
    (FractionRing C)).1
  have hR := (ringKrullDim_eq_trdeg_and_ringKrullDim_localization_eq_trdeg.{_, _, _, 0} k R
    (FractionRing R)).1
  haveI : FaithfulSMul C (FractionRing C) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective C _)
  haveI : FaithfulSMul R (FractionRing C) := FaithfulSMul.trans R C (FractionRing C)
  haveI : Algebra.IsAlgebraic C (FractionRing C) := IsLocalization.isAlgebraic _ (nonZeroDivisors C)
  haveI : Algebra.IsAlgebraic R (FractionRing C) := Algebra.IsAlgebraic.trans R C (FractionRing C)
  haveI : Algebra.IsAlgebraic R (FractionRing R) := IsLocalization.isAlgebraic _ (nonZeroDivisors R)
  haveI : FaithfulSMul R (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsFractionRing.injective R _)
  haveI : Nontrivial k := inferInstance
  have h1 := lift_trdeg_add_eq k R (FractionRing C)
  have h2 := lift_trdeg_add_eq k R (FractionRing R)
  rw [trdeg_eq_zero (R := R) (A := FractionRing C), Cardinal.lift_zero, add_zero] at h1
  rw [trdeg_eq_zero (R := R) (A := FractionRing R), Cardinal.lift_zero, add_zero] at h2
  have h1' := congrArg Cardinal.toENat h1
  have h2' := congrArg Cardinal.toENat h2
  simp only [Cardinal.toENat_lift] at h1' h2'
  have h3 : Cardinal.toENat (Algebra.trdeg k (FractionRing C)) =
      Cardinal.toENat (Algebra.trdeg k (FractionRing R)) := by
    rw [← h1', h2']
  rw [hC, hR, h3]

/-- **Generic fibre normalization.**  Let `ι : D → C` be an injective `k`-algebra map of finitely
generated `k`-domains, `k` algebraically closed, and `h ≠ 0` in `C`.  Then there are `d`, a nonzero
`g ∈ D`, a nonzero polynomial `a ∈ D[Y₁..Y_d]` and elements `y₁..y_d ∈ C` with
`dim C = dim D + d`, such that every `ι g ^ n * x` (`x ∈ C`) is integral over `D[y₁..y_d]` (via `y`),
and for every `k`-point `σ : D → k` with `σ g ≠ 0`, the polynomial
`a^σ ∈ k[Y]` is nonzero, and for every `t ∈ k^d` with `a^σ(t) ≠ 0` there is a `k`-point
`ψ : C → k` over `σ` with `ψ h ≠ 0` and `ψ (y_i) = t_i`. -/
theorem exists_generic_fibre {k : Type*} [Field k] [IsAlgClosed k]
    {D C : Type*} [CommRing D] [IsDomain D] [Algebra k D] [Algebra.FiniteType k D]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra.FiniteType k C]
    (ι : D →ₐ[k] C) (hι : Function.Injective ι) (h : C) (hh : h ≠ 0) :
    ∃ (d : ℕ) (g : D) (a : MvPolynomial (Fin d) D) (y : Fin d → C),
      g ≠ 0 ∧ ringKrullDim C = ringKrullDim D + d ∧
      (∀ x : C, ∃ (n : ℕ) (p : Polynomial (MvPolynomial (Fin d) D)), p.Monic ∧
        Polynomial.eval₂ (MvPolynomial.eval₂Hom ι.toRingHom y) (ι g ^ n * x) p = 0) ∧
      ∀ σ : D →ₐ[k] k, σ g ≠ 0 → MvPolynomial.map (σ : D →+* k) a ≠ 0 ∧
        ∀ t : Fin d → k, MvPolynomial.eval t (MvPolynomial.map (σ : D →+* k) a) ≠ 0 →
          ∃ ψ : C →ₐ[k] k, ψ.comp ι = σ ∧ ψ h ≠ 0 ∧ ∀ i, ψ (y i) = t i := by
  classical
  letI : Algebra D C := ι.toRingHom.toAlgebra
  have hcomm : ∀ x : D, algebraMap D C x = ι x := fun x => rfl
  have hι' : Function.Injective (algebraMap D C) := hι
  haveI : IsScalarTower k D C := IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  haveI : FaithfulSMul D C := (faithfulSMul_iff_algebraMap_injective _ _).mpr hι'
  haveI : Algebra.FiniteType D C := Algebra.FiniteType.of_restrictScalars_finiteType k D C
  haveI : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing k D
  obtain ⟨d, S', y, f, hf0, hinj, hfin, hS⟩ := exists_subalgebra_finite_inj_aeval_pow_smul_mem D C
  letI : Algebra k S' := Algebra.compHom S' (algebraMap k D)
  haveI : IsScalarTower k D S' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let R := MvPolynomial (Fin d) D
  let g : R →ₐ[k] S' := (aeval y : R →ₐ[D] S').restrictScalars k
  letI : Algebra R S' := (aeval y : R →ₐ[D] S').toRingHom.toAlgebra
  haveI : IsScalarTower k R S' := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap D S' (algebraMap k D x) = aeval y (algebraMap k R x)
    simp [R, MvPolynomial.algebraMap_eq])
  haveI : Algebra.FiniteType k S' := by
    haveI : Module.Finite R S' := hfin
    exact Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  have hgint : g.toRingHom.IsIntegral := RingHom.Finite.to_isIntegral hfin
  have hsmul : ∀ (m : ℕ) (x : C), f ^ m • x = algebraMap D C f ^ m * x := fun m x => by
    rw [Algebra.smul_def, map_pow]
  obtain ⟨n, hn⟩ := hS h
  have hx0 : f ^ n • h ≠ 0 := by
    rw [hsmul]
    exact mul_ne_zero (pow_ne_zero n ((map_ne_zero_iff _ hι').mpr hf0)) hh
  let x' : S' := ⟨f ^ n • h, hn⟩
  have hint : IsIntegral R x' := hfin.to_isIntegral x'
  have hx'0 : x' ≠ 0 := fun h0 => hx0 (congrArg Subtype.val h0)
  have hne := Ideal.comap_ne_bot_of_integral_mem (R := R) (I := Ideal.span {x'}) hx'0
    (Ideal.mem_span_singleton_self x') hint
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (Ideal.mem_comap.mp ha)
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp ha0
  refine ⟨d, f * a.coeff α, a, fun i => (y i : C), mul_ne_zero hf0 hα, ?_, ?_, ?_⟩
  · letI : Algebra R C := (S'.val.comp (aeval y : R →ₐ[D] S')).toRingHom.toAlgebra
    haveI : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq (fun x => by
      show algebraMap k C x = S'.val (aeval y (algebraMap k R x))
      rw [IsScalarTower.algebraMap_apply k D C x]
      simp [R, MvPolynomial.algebraMap_apply])
    haveI : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (Subtype.val_injective.comp hinj)
    haveI : Algebra.IsAlgebraic R C := ⟨fun c => by
      obtain ⟨m, hm⟩ := hS c
      have hxint : IsIntegral R (f ^ m • c) := by
        obtain ⟨p, hpm, hp⟩ := hfin.to_isIntegral ⟨f ^ m • c, hm⟩
        refine ⟨p, hpm, ?_⟩
        have := congrArg (S'.val : S' →+* C) hp
        rw [Polynomial.hom_eval₂] at this
        exact this
      have hy : algebraMap R C (MvPolynomial.C (f ^ m)) = algebraMap D C (f ^ m) := by
        show S'.val (aeval y (MvPolynomial.C (f ^ m))) = _
        rw [aeval_C]; rfl
      have hy0 : algebraMap R C (MvPolynomial.C (f ^ m)) ≠ 0 := by
        rw [hy]; exact (map_ne_zero_iff _ hι').mpr (pow_ne_zero _ hf0)
      exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hy0) (isAlgebraic_algebraMap _)
        (by rw [hy, map_pow, ← hsmul]; exact hxint.isAlgebraic)⟩
    rw [ringKrullDim_eq_of_isAlgebraic k R C]
    simp [R]
  · intro x
    obtain ⟨n, hn⟩ := hS x
    have e1 : ι (f * a.coeff α) ^ n * x = (a.coeff α ^ n) • (f ^ n • x) := by
      rw [smul_smul, Algebra.smul_def, hcomm, ← map_pow, mul_pow, mul_comm (a.coeff α ^ n)]
    have hmem : ι (f * a.coeff α) ^ n * x ∈ S' := by
      rw [e1]; exact S'.smul_mem hn _
    obtain ⟨p, hpm, hp⟩ := hfin.to_isIntegral (⟨_, hmem⟩ : S')
    refine ⟨n, p, hpm, ?_⟩
    have h1 := congrArg (S'.val : S' →+* C) hp
    rw [Polynomial.hom_eval₂, map_zero] at h1
    have hcomp : (S'.val : S' →+* C).comp (aeval y : R →ₐ[D] S').toRingHom = MvPolynomial.eval₂Hom ι.toRingHom
        (fun i => (y i : C)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        show S'.val (aeval y (MvPolynomial.C r)) = _
        rw [aeval_C]; simp [hcomm]
      · intro i
        show S'.val (aeval y (MvPolynomial.X i)) = _
        rw [aeval_X]; simp
    rw [hcomp] at h1
    exact h1
  · intro σ hσ
    have hσf : σ f ≠ 0 := fun h0 => hσ (by simp [h0])
    have hσα : σ (a.coeff α) ≠ 0 := fun h0 => hσ (by simp [h0])
    refine ⟨?_, fun t ht => ?_⟩
    · intro h0
      apply hσα
      have := congrArg ((fun p : MvPolynomial _ _ => p.coeff α)) h0
      rwa [coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    · let θ : R →ₐ[k] k :=
        { MvPolynomial.eval₂Hom (σ : D →+* k) t with
          commutes' := fun r => by
            simp [R, MvPolynomial.algebraMap_apply] }
      have hθ : ∀ p, θ p = MvPolynomial.eval t (MvPolynomial.map (σ : D →+* k) p) := fun p => by
        rw [MvPolynomial.eval_map]; rfl
      have hker : RingHom.ker g.toRingHom ≤ RingHom.ker θ.toRingHom := by
        intro p hp
        have : p = 0 := hinj (hp.trans (map_zero _).symm)
        simp [this]
      obtain ⟨φ', hφ'⟩ := exists_algHom_comp_eq g hgint θ hker
      let T := S'.toSubring
      have hfS : algebraMap D C f ∈ T := S'.algebraMap_mem f
      let φT : T →+* k := φ'.toRingHom
      have hel : ∀ d' : D, (⟨algebraMap D C d', S'.algebraMap_mem d'⟩ : T) = g (MvPolynomial.C d') :=
        fun d' => Subtype.ext (by
          show algebraMap D C d' = ((aeval y (MvPolynomial.C d') : S') : C)
          rw [aeval_C]; rfl)
      have hφg : ∀ p, φ' (g p) = θ p := fun p => by
        rw [← hφ']; rfl
      have hφT : φT ⟨_, hfS⟩ ≠ 0 := by
        show φ' ⟨_, hfS⟩ ≠ 0
        rw [hel f, hφg, hθ]; simpa using hσf
      have hT : ∀ x : C, ∃ n : ℕ, algebraMap D C f ^ n * x ∈ T := fun x => by
        obtain ⟨n, hn⟩ := hS x
        exact ⟨n, by rw [← hsmul]; exact hn⟩
      obtain ⟨ψ0, hψ0⟩ := exists_ringHom_extend T (algebraMap D C f) hfS hT φT hφT
      let ψ : C →ₐ[k] k :=
        { ψ0 with
          commutes' := fun r => by
            have hm : algebraMap k C r ∈ T := by
              rw [IsScalarTower.algebraMap_apply k D C]; exact S'.algebraMap_mem _
            have e : (⟨algebraMap k C r, hm⟩ : T) = algebraMap k S' r :=
              Subtype.ext (IsScalarTower.algebraMap_apply k D C r)
            show ψ0 (algebraMap k C r) = algebraMap k k r
            calc ψ0 (algebraMap k C r) = φT ⟨algebraMap k C r, hm⟩ := hψ0 ⟨algebraMap k C r, hm⟩
              _ = φ' (algebraMap k S' r) := by rw [e]; rfl
              _ = algebraMap k k r := AlgHom.commutes φ' r }
      refine ⟨ψ, ?_, ?_, ?_⟩
      · ext d'
        show ψ0 (algebraMap D C d') = σ d'
        rw [hψ0 ⟨algebraMap D C d', S'.algebraMap_mem d'⟩]
        show φ' ⟨_, _⟩ = _
        rw [hel, hφg, hθ]; simp
      · have hx := hψ0 ⟨f ^ n • h, hn⟩
        have hbx := congrArg φ' hb
        have h1 : φ' (algebraMap R S' a) = θ a := hφg a
        rw [map_mul, h1, hθ] at hbx
        have hφx : φ' x' ≠ 0 := fun h0 => ht (by rw [← hbx, h0, mul_zero])
        intro h0
        apply hφx
        have : ψ0 (f ^ n • h) = φ' x' := hx
        rw [← this, hsmul, map_mul]
        show ψ0 _ * ψ h = 0
        rw [h0, mul_zero]
      · intro i
        show ψ0 (y i) = t i
        rw [hψ0 ⟨y i, (y i).2⟩]
        show φ' (y i) = _
        have : y i = g (MvPolynomial.X i) := (aeval_X y i).symm
        rw [this, hφg, hθ]; simp

end KLOS.Ji

end
