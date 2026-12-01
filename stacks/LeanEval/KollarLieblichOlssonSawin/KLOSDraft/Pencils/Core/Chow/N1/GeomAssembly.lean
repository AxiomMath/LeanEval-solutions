module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomAlg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Chow.N1.GeomFibre

set_option maxSynthPendingDepth 3

/-!
# N1.1/N1.5, assembly: components of `D_y ⊗ Ω` as minimal primes of `κ(y) ⊗[k] Ω`

Setting: `g : Spec E ⟶ X` a preimmersion over `Spec k` with image the point `y`
(`E = κ(y)`, `g = X.fromSpecResidueField y`).  The generic point of a component of `D_y ⊗ Ω`
is `ι q`, `q` a minimal prime of `E ⊗[k] Ω`; and `Aut(Ω/k)` acts on the `q`'s by `comap (id ⊗ σ)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Limits
open scoped TensorProduct

universe u

namespace KLOS.Chow.N1

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

theorem xmap_symm_xmap_aux {Ω : Type u} [Field Ω] [Algebra k Ω] (σ : Ω ≃ₐ[k] Ω) (w : XA f Ω) :
    xmap f (σ.symm : Ω →ₐ[k] Ω) (xmap f (σ : Ω →ₐ[k] Ω) w) = w := by
  have h : (σ : Ω →ₐ[k] Ω).comp (σ.symm : Ω →ₐ[k] Ω) = AlgHom.id k Ω := by
    ext x; simp
  have := xmap_comp f (σ.symm : Ω →ₐ[k] Ω) (σ : Ω →ₐ[k] Ω)
  rw [h, xmap_id] at this
  exact (congrArg (fun g => g w) this).symm

/-- `xmap f σ` as a homeomorphism, for an automorphism `σ` of `Ω` over `k`. -/
def xmapHomeo {Ω : Type u} [Field Ω] [Algebra k Ω] (σ : Ω ≃ₐ[k] Ω) : XA f Ω ≃ₜ XA f Ω where
  toFun := xmap f (σ : Ω →ₐ[k] Ω)
  invFun := xmap f (σ.symm : Ω →ₐ[k] Ω)
  left_inv w := xmap_symm_xmap_aux σ w
  right_inv w := by
    simpa using xmap_symm_xmap_aux (f := f) σ.symm w
  continuous_toFun := (xmap f (σ : Ω →ₐ[k] Ω)).continuous
  continuous_invFun := (xmap f (σ.symm : Ω →ₐ[k] Ω)).continuous

theorem xmap_image_closure_singleton {Ω : Type u} [Field Ω] [Algebra k Ω] (σ : Ω ≃ₐ[k] Ω)
    (γ : XA f Ω) :
    xmap f (σ : Ω →ₐ[k] Ω) '' closure {γ} = closure {xmap f (σ : Ω →ₐ[k] Ω) γ} := by
  have := (xmapHomeo (f := f) σ).image_closure ({γ} : Set (XA f Ω))
  simpa [xmapHomeo] using this


theorem minimalPrimes_comap_algEquiv {R : Type*} [CommRing R] (e : R ≃+* R) {p : Ideal R}
    (hp : p ∈ minimalPrimes R) : p.comap (e : R →+* R) ∈ minimalPrimes R := by
  refine ⟨⟨hp.1.1.comap _, bot_le⟩, ?_⟩
  rintro p0 ⟨hp0, -⟩ hle
  have h1 : p0.comap (e.symm : R →+* R) ≤ p := by
    intro x hx
    have hx' : e.symm x ∈ p0 := hx
    have := hle hx'
    rw [Ideal.mem_comap] at this
    simpa using this
  have h2 := hp.2 ⟨hp0.comap _, bot_le⟩ h1
  intro z hz
  rw [Ideal.mem_comap] at hz
  have := h2 hz
  have h3 : e.symm (e z) ∈ p0 := this
  simpa using h3

section Core

open KLOS.Chow.N1.GeomAlg

variable {E : Type u} [Field E] [Algebra k E] (g : Spec (.of E) ⟶ X)
  (hg : g ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k E)))
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- The point `y` of `X` under `g`. -/
def basePt (y : X) : Prop := Set.range g = {y}

include hg in
/-- **Generic points of components are minimal primes.** -/
theorem exists_minimalPrime_of_isComp [IsPreimmersion g] {y : X} (hy : Set.range g = {y})
    (Γ : Set (XA f Ω)) (hΓ : IsComp (divA f Ω y) Γ) (γ : XA f Ω) (hγ : closure {γ} = Γ)
    (hγy : pullback.fst f (specOver k Ω) γ = y) :
    ∃ q : Spec (.of (E ⊗[k] Ω)), fibIota f g Ω hg q = γ ∧
      q.asIdeal ∈ minimalPrimes (E ⊗[k] Ω) := by
  have hι := isPreimmersion_fibIota f g Ω hg
  have hrange : γ ∈ Set.range (fibIota f g Ω hg) := by
    rw [range_fibIota f g Ω hg, Set.mem_preimage, hy, hγy]; rfl
  obtain ⟨q, hq⟩ := hrange
  refine ⟨q, hq, ?_⟩
  refine ⟨⟨q.isPrime, bot_le⟩, ?_⟩
  rintro p0 ⟨hp0, -⟩ hle
  set q0 : Spec (.of (E ⊗[k] Ω)) := ⟨p0, hp0⟩ with hq0
  have hspec : q0 ⤳ q := by
    exact (PrimeSpectrum.le_iff_specializes (show PrimeSpectrum _ from q0)
      (show PrimeSpectrum _ from q)).1 hle
  have h1 : fibIota f g Ω hg q0 ⤳ γ := by
    rw [← hq]; exact hspec.map (fibIota f g Ω hg).continuous
  have hfst : pullback.fst f (specOver k Ω) (fibIota f g Ω hg q0) = y := by
    have : pullback.fst f (specOver k Ω) (fibIota f g Ω hg q0) ∈ Set.range g := by
      rw [← Scheme.Hom.comp_apply, fibIota_fst]
      exact ⟨_, rfl⟩
    rwa [hy] at this
  have hirr : IsIrreducible (closure {fibIota f g Ω hg q0}) := isIrreducible_singleton.closure
  have hFcl : IsClosed (divA f Ω y) :=
    isClosed_closure.preimage (pullback.fst f (specOver k Ω)).continuous
  have hsub : closure {fibIota f g Ω hg q0} ⊆ divA f Ω y := by
    refine closure_minimal ?_ hFcl
    intro z hz
    have hz' : z = fibIota f g Ω hg q0 := hz
    rw [hz']
    show pullback.fst f (specOver k Ω) (fibIota f g Ω hg q0) ∈ closure {y}
    rw [hfst]; exact subset_closure rfl
  have hΓsub : Γ ⊆ closure {fibIota f g Ω hg q0} := by
    rw [← hγ]
    exact closure_minimal (by simpa using specializes_iff_mem_closure.1 h1) isClosed_closure
  have heq := hΓ.2.2 _ hirr hsub hΓsub
  have hmem : fibIota f g Ω hg q0 ∈ Γ := by
    rw [← heq]; exact subset_closure rfl
  rw [← hγ] at hmem
  have hq0q : q ⤳ q0 := by
    have : fibIota f g Ω hg q ⤳ fibIota f g Ω hg q0 := by
      rw [hq]; exact specializes_iff_mem_closure.2 hmem
    exact (hι.isEmbedding.specializes_iff).1 this
  exact (PrimeSpectrum.le_iff_specializes (show PrimeSpectrum _ from q)
    (show PrimeSpectrum _ from q0)).2 hq0q


theorem xmap_fibIota {Ω' : Type u} [Field Ω'] [Algebra k Ω'] (φ : Ω →ₐ[k] Ω')
    (q : Spec (.of (E ⊗[k] Ω'))) :
    xmap f φ (fibIota f g Ω' hg q) = fibIota f g Ω hg
      (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k E) φ).toRingHom q) := by
  rw [← Scheme.Hom.comp_apply, fibIota_natural f g Ω hg φ, Scheme.Hom.comp_apply]
  rfl

/-- The ring automorphism `id ⊗ σ` of `E ⊗[k] Ω`. -/
def sigTensor (σ : Ω ≃ₐ[k] Ω) : E ⊗[k] Ω ≃ₐ[k] E ⊗[k] Ω :=
  Algebra.TensorProduct.congr (AlgEquiv.refl) σ

theorem sigTensor_coe (σ : Ω ≃ₐ[k] Ω) :
    ((sigTensor (E := E) Ω σ : E ⊗[k] Ω ≃ₐ[k] E ⊗[k] Ω) : E ⊗[k] Ω →+* E ⊗[k] Ω) =
      (Algebra.TensorProduct.map (AlgHom.id k E) (σ : Ω →ₐ[k] Ω)).toRingHom :=
  RingHom.ext fun _ => rfl

theorem comap_sigTensor_minimal (σ : Ω ≃ₐ[k] Ω) {p : Ideal (E ⊗[k] Ω)}
    (hp : p ∈ minimalPrimes (E ⊗[k] Ω)) :
    p.comap (Algebra.TensorProduct.map (AlgHom.id k E) (σ : Ω →ₐ[k] Ω)).toRingHom ∈
      minimalPrimes (E ⊗[k] Ω) := by
  have := minimalPrimes_comap_algEquiv (sigTensor (E := E) Ω σ).toRingEquiv hp
  rw [← sigTensor_coe] at *
  exact this

include hg in
/-- **Transitivity (core).** -/
theorem exists_aut_comp_core [CharZero k] [IsAlgClosed Ω] [Algebra.EssFiniteType k E]
    [IsPreimmersion g] {y : X} (hy : Set.range g = {y})
    (Γ Γ' : Set (XA f Ω)) (hΓ : IsComp (divA f Ω y) Γ) (hΓ' : IsComp (divA f Ω y) Γ')
    (γ γ' : XA f Ω) (hγ : closure {γ} = Γ) (hγ' : closure {γ'} = Γ')
    (hγy : pullback.fst f (specOver k Ω) γ = y) (hγ'y : pullback.fst f (specOver k Ω) γ' = y) :
    ∃ σ : Ω ≃ₐ[k] Ω, xmap f (σ : Ω →ₐ[k] Ω) '' Γ' = Γ := by
  obtain ⟨q, hq, hqm⟩ := exists_minimalPrime_of_isComp g hg Ω hy Γ hΓ γ hγ hγy
  obtain ⟨q', hq', hqm'⟩ := exists_minimalPrime_of_isComp g hg Ω hy Γ' hΓ' γ' hγ' hγ'y
  haveI := q.isPrime
  haveI := q'.isPrime
  obtain ⟨τ, hτ⟩ := GeomAlg.exists_isTau q.asIdeal
  obtain ⟨τ', hτ'⟩ := GeomAlg.exists_isTau q'.asIdeal
  obtain ⟨σ, hσ⟩ := GeomAlg.exists_algEquiv_comp (k := k) (algebraicClosure k E) τ τ'
  refine ⟨σ, ?_⟩
  have hcomp : τ' = (σ : Ω →ₐ[k] Ω).comp τ := AlgHom.ext fun b => (hσ b).symm
  have h1 := GeomAlg.isTau_comap (σ : Ω →ₐ[k] Ω) hcomp hτ'
  have h2 := comap_sigTensor_minimal (E := E) Ω σ hqm'
  have h3 := GeomAlg.eq_of_isTau h2 hqm h1 hτ
  rw [← hγ', xmap_image_closure_singleton, ← hq', xmap_fibIota g hg Ω, ← hγ, ← hq]
  congr 3
  exact PrimeSpectrum.ext h3


include hg in
/-- Stabiliser of a component: `σ` stabilises `Γ` iff `σ ∘ τ = τ`. -/
theorem stab_iff [CharZero k] [IsAlgClosed Ω] [Algebra.EssFiniteType k E]
    [IsPreimmersion g] {y : X} (hy : Set.range g = {y})
    (Γ : Set (XA f Ω)) (hΓ : IsComp (divA f Ω y) Γ)
    (γ : XA f Ω) (hγ : closure {γ} = Γ)
    (hγy : pullback.fst f (specOver k Ω) γ = y)
    (q : Spec (.of (E ⊗[k] Ω))) (hq : fibIota f g Ω hg q = γ)
    (hqm : q.asIdeal ∈ minimalPrimes (E ⊗[k] Ω))
    (τ : algebraicClosure k E →ₐ[k] Ω) (hτ : GeomAlg.IsTau q.asIdeal τ)
    (σ : Ω ≃ₐ[k] Ω) :
    xmap f (σ : Ω →ₐ[k] Ω) '' Γ = Γ ↔ ∀ a, σ (τ a) = τ a := by
  haveI := q.isPrime
  have hι := (isPreimmersion_fibIota f g Ω hg).isEmbedding
  have himg : xmap f (σ : Ω →ₐ[k] Ω) '' Γ = closure {(fibIota f g Ω hg
      (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k E)
        (σ : Ω →ₐ[k] Ω)).toRingHom q))} := by
    rw [← hγ, xmap_image_closure_singleton, ← hq, xmap_fibIota g hg Ω]
  rw [himg, ← hγ, ← hq]
  constructor
  · intro h
    have h1 := Specializes.antisymm (specializes_iff_closure_subset.2 h.le)
      (specializes_iff_closure_subset.2 h.ge)
    have h2 := hι.injective h1.eq
    have h3 : (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k E)
        (σ : Ω →ₐ[k] Ω)).toRingHom q).asIdeal = q.asIdeal := congrArg PrimeSpectrum.asIdeal h2.symm
    have hτ' : (σ.symm : Ω →ₐ[k] Ω).comp τ = (σ.symm : Ω →ₐ[k] Ω).comp τ := rfl
    have hc : τ = (σ : Ω →ₐ[k] Ω).comp ((σ.symm : Ω →ₐ[k] Ω).comp τ) :=
      AlgHom.ext fun b => by simp
    have h4 := GeomAlg.isTau_comap (σ : Ω →ₐ[k] Ω) hc hτ
    have h5 : GeomAlg.IsTau q.asIdeal ((σ.symm : Ω →ₐ[k] Ω).comp τ) := by
      rw [← h3]; exact h4
    have h6 := GeomAlg.isTau_unique q.asIdeal hτ h5
    intro a
    have := congrArg (fun t => t a) h6
    simp only [AlgHom.comp_apply] at this
    simpa using congrArg σ this
  · intro h
    have hc : τ = (σ : Ω →ₐ[k] Ω).comp τ := AlgHom.ext fun b => (h b).symm
    have h4 := GeomAlg.isTau_comap (σ : Ω →ₐ[k] Ω) hc hτ
    have h2 := comap_sigTensor_minimal (E := E) Ω σ hqm
    have h3 := GeomAlg.eq_of_isTau h2 hqm h4 hτ
    have : (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k E)
        (σ : Ω →ₐ[k] Ω)).toRingHom q) = q := PrimeSpectrum.ext h3
    rw [this]

include hg in
/-- **Residue field isomorphism (core).** -/
theorem residue_core [CharZero k] [IsAlgClosure k Ω] [Algebra.EssFiniteType k E]
    [IsPreimmersion g] {y : X} (hy : Set.range g = {y})
    (K : Type u) [Field K] [Algebra k K] (ι : K →ₐ[k] Ω)
    (Γ : Set (XA f Ω)) (hΓ : IsComp (divA f Ω y) Γ)
    (γ : XA f Ω) (hγ : closure {γ} = Γ)
    (hγy : pullback.fst f (specOver k Ω) γ = y)
    (hfix : ∀ x : Ω, x ∈ Set.range ι ↔ ∀ σ : Ω ≃ₐ[k] Ω,
      xmap f (σ : Ω →ₐ[k] Ω) '' Γ = Γ → σ x = x) :
    IsIso (Scheme.Hom.residueFieldMap (pullback.fst f (specOver k K)) (xmap f ι γ)) := by
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  obtain ⟨q, hq, hqm⟩ := exists_minimalPrime_of_isComp g hg Ω hy Γ hΓ γ hγ hγy
  haveI := q.isPrime
  obtain ⟨τ, hτ⟩ := GeomAlg.exists_isTau q.asIdeal
  have hstab := stab_iff g hg Ω hy Γ hΓ γ hγ hγy q hq hqm τ hτ
  -- the image of `ι` lies in the range of `τ`
  have hrange : ∀ x : K, ∃ a, τ a = ι x := by
    intro x
    have hmem : ι x ∈ τ.fieldRange := by
      refine GeomAlg.mem_of_fixed τ.fieldRange (ι x) ?_
      intro σ hσ
      exact (hfix (ι x)).1 ⟨x, rfl⟩ σ ((hstab σ).2 fun a => hσ ⟨τ a, a, rfl⟩)
    obtain ⟨a, ha⟩ := hmem
    exact ⟨a, ha⟩
  have hpt : xmap f ι γ = fibIota f g K hg
      (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k E) ι).toRingHom q) := by
    rw [← hq, xmap_fibIota g hg K ι]
  rw [hpt]
  haveI := isPreimmersion_fibIota f g K hg
  refine isIso_residueFieldMap_fibIota f g K hg _ ?_
  intro r
  induction r using TensorProduct.induction_on with
  | zero => exact ⟨0, by simpa using Ideal.zero_mem _⟩
  | tmul e x =>
    obtain ⟨a, ha⟩ := hrange x
    refine ⟨e * a.1, ?_⟩
    show Algebra.TensorProduct.map (AlgHom.id k E) ι (e ⊗ₜ[k] x - algebraMap E (E ⊗[k] K) (e * a.1)) ∈ q.asIdeal
    have h1 := Ideal.mul_mem_left q.asIdeal (e ⊗ₜ[k] (1 : Ω)) (hτ a)
    have h2 : Algebra.TensorProduct.map (AlgHom.id k E) ι (e ⊗ₜ[k] x -
        algebraMap E (E ⊗[k] K) (e * a.1)) = -((e ⊗ₜ[k] (1 : Ω)) *
          (a.1 ⊗ₜ[k] (1 : Ω) - (1 : E) ⊗ₜ[k] τ a)) := by
      rw [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      simp [Algebra.TensorProduct.algebraMap_apply, ha]
    rw [h2]; exact (Ideal.neg_mem_iff _).2 h1
  | add r₁ r₂ h₁ h₂ =>
    obtain ⟨e₁, he₁⟩ := h₁
    obtain ⟨e₂, he₂⟩ := h₂
    refine ⟨e₁ + e₂, ?_⟩
    have := add_mem he₁ he₂
    convert this using 1
    simp only [map_add]; ring

end Core

end KLOS.Chow.N1

end
