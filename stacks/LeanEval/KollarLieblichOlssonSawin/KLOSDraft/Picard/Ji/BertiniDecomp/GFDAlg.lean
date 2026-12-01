module

public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Topology.KrullDimension
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

set_option maxSynthPendingDepth 3

/-!
# Dimension of the closure of a point in an affine spectrum (helpers for `GFD`)
-/

@[expose] public noncomputable section

open Topology

universe u

namespace KLOS.Ji.GFD

/-- The closure of a point `P` of `Spec R` has dimension `dim R/P`. -/
theorem topologicalKrullDim_closure_singleton_primeSpectrum {R : Type u} [CommRing R]
    (P : PrimeSpectrum R) :
    topologicalKrullDim (closure {P} : Set (PrimeSpectrum R)) = ringKrullDim (R ⧸ P.asIdeal) := by
  have hemb := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ P.asIdeal)
    (Ideal.Quotient.mk P.asIdeal) Ideal.Quotient.mk_surjective
  have hrange : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk P.asIdeal)) =
      (closure {P} : Set (PrimeSpectrum R)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      PrimeSpectrum.closure_singleton]
    simp [Ideal.mk_ker]
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  let e : PrimeSpectrum (R ⧸ P.asIdeal) ≃ₜ (closure {P} : Set (PrimeSpectrum R)) :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  exact (e.isHomeomorph.topologicalKrullDim_eq).symm

/-- If `B` is generated over `A` by one element, then `dim B/𝔓 ≤ dim A/𝔭 + 1` for a prime `𝔓`
of `B` with contraction `𝔭`. -/
theorem ringKrullDim_quotient_le_succ {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A]
    (f : A →+* B) (x : B) (hgen : Function.Surjective (Polynomial.eval₂RingHom f x))
    (𝔓 : Ideal B) [𝔓.IsPrime] :
    ringKrullDim (B ⧸ 𝔓) ≤ ringKrullDim (A ⧸ 𝔓.comap f) + 1 := by
  haveI : IsNoetherianRing (A ⧸ 𝔓.comap f) := inferInstance
  let u : A ⧸ 𝔓.comap f →+* B ⧸ 𝔓 := Ideal.quotientMap 𝔓 f le_rfl
  let ψ : Polynomial (A ⧸ 𝔓.comap f) →+* B ⧸ 𝔓 :=
    Polynomial.eval₂RingHom u (Ideal.Quotient.mk 𝔓 x)
  have hψ : Function.Surjective ψ := by
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := hgen b
    refine ⟨p.map (Ideal.Quotient.mk _), ?_⟩
    have hcomp : u.comp (Ideal.Quotient.mk (𝔓.comap f)) = (Ideal.Quotient.mk 𝔓).comp f :=
      Ideal.quotientMap_comp_mk le_rfl
    show Polynomial.eval₂ u (Ideal.Quotient.mk 𝔓 x) (p.map (Ideal.Quotient.mk _)) =
      Ideal.Quotient.mk 𝔓 (Polynomial.eval₂ f x p)
    rw [Polynomial.eval₂_map, hcomp, Polynomial.hom_eval₂]
  calc ringKrullDim (B ⧸ 𝔓) ≤ ringKrullDim (Polynomial (A ⧸ 𝔓.comap f)) :=
        ringKrullDim_le_of_surjective ψ hψ
    _ = ringKrullDim (A ⧸ 𝔓.comap f) + 1 := Polynomial.ringKrullDim_of_isNoetherianRing

/-- `k[Y_σ]` is generated over `k[Y_τ]` by the one variable not in the image of `τ`. -/
theorem surjective_eval_rename {k : Type u} [CommRing k] {τ σ : Type*} (ι : τ → σ) (x0 : σ)
    (hx : ∀ y, y ≠ x0 → ∃ t, ι t = y) :
    Function.Surjective (Polynomial.eval₂RingHom
      (MvPolynomial.rename (R := k) ι).toRingHom (MvPolynomial.X x0)) := by
  intro p
  let ψ := Polynomial.eval₂RingHom (MvPolynomial.rename (R := k) ι).toRingHom (MvPolynomial.X x0)
  have hX : ∀ y, MvPolynomial.X y ∈ ψ.range := by
    intro y
    by_cases hy : y = x0
    · subst hy
      exact ⟨Polynomial.X, by simp [ψ]⟩
    · obtain ⟨t, rfl⟩ := hx y hy
      exact ⟨Polynomial.C (MvPolynomial.X t), by simp [ψ]⟩
  have : p ∈ ψ.range := by
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨Polynomial.C (MvPolynomial.C a), by simp [ψ]⟩
    | add p q hp hq => exact add_mem hp hq
    | mul_X p y hp => exact mul_mem hp (hX y)
  exact this

/-- Along an inducing map the closure of a point can only get bigger. -/
theorem topologicalKrullDim_closure_singleton_le_of_isInducing {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {h : X → Y} (hh : Topology.IsInducing h) (x : X) :
    topologicalKrullDim (closure {x} : Set X) ≤ topologicalKrullDim (closure {h x} : Set Y) := by
  have hmem : ∀ z : (closure {x} : Set X), h z.1 ∈ closure {h x} := fun z => by
    have := image_closure_subset_closure_image hh.continuous ⟨z.1, z.2, rfl⟩
    simpa [Set.image_singleton] using this
  let φ : (closure {x} : Set X) → (closure {h x} : Set Y) := fun z => ⟨h z.1, hmem z⟩
  have hφ : Continuous φ := Continuous.subtype_mk (hh.continuous.comp continuous_subtype_val) _
  refine Topology.IsInducing.topologicalKrullDim_le (f := φ) ?_
  refine Topology.IsInducing.of_comp (g := Subtype.val) hφ continuous_subtype_val ?_
  exact hh.comp Topology.IsInducing.subtypeVal

end KLOS.Ji.GFD

end
