module

public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal

set_option maxSynthPendingDepth 3

/-!
# Specializations of `(A[Z]/(p0))[1/s]`

Ring homomorphisms out of `Localization.Away s (AdjoinRoot p0)` into a field: existence from a
root of the specialized polynomial, and uniqueness given the image of the root. For `A = K[T]` and
an irreducible specialization `p0(c, Z)`, the homomorphisms to `K̄` over `T ↦ c` form one
`Gal(K̄/K)`-orbit.
-/

@[expose] public noncomputable section

open Polynomial

namespace KLOS.HilbertRatFunc

section General

variable {A : Type*} [CommRing A] (p0 : A[X]) (s : A)

theorem loc_exists_hom {L : Type*} [Field L] (φ : A →+* L) (hs : φ s ≠ 0) (ρ : L)
    (hρ : eval₂ φ ρ p0 = 0) :
    ∃ ψ : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* L,
      ψ.comp (algebraMap A _) = φ := by
  let ψ0 := AdjoinRoot.lift φ ρ hρ
  have hu : IsUnit (ψ0 (algebraMap A (AdjoinRoot p0) s)) := by
    rw [isUnit_iff_ne_zero]
    simpa [ψ0, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of] using hs
  refine ⟨IsLocalization.Away.lift _ hu, ?_⟩
  ext a
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A (AdjoinRoot p0)
    (Localization.Away (algebraMap A (AdjoinRoot p0) s)), IsLocalization.Away.lift_eq]
  simp [ψ0, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem loc_hom_ext {P : Type*} [CommRing P]
    {ψ ψ' : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* P}
    (h : ψ.comp (algebraMap A _) = ψ'.comp (algebraMap A _))
    (hr : ψ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0)) =
      ψ' (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0))) : ψ = ψ' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (AdjoinRoot p0) s))
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
    exact h
  · exact hr

theorem loc_root_eval {P : Type*} [CommRing P]
    (ψ : Localization.Away (algebraMap A (AdjoinRoot p0) s) →+* P) :
    eval₂ (ψ.comp (algebraMap A _)) (ψ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0))) p0
      = 0 := by
  have := congrArg (ψ.comp (algebraMap (AdjoinRoot p0)
    (Localization.Away (algebraMap A (AdjoinRoot p0) s)))) (AdjoinRoot.eval₂_root p0)
  rw [hom_eval₂, map_zero] at this
  have e : ψ.comp (algebraMap A (Localization.Away (algebraMap A (AdjoinRoot p0) s))) =
      (ψ.comp (algebraMap (AdjoinRoot p0) _)).comp (AdjoinRoot.of p0) := by
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, ← AdjoinRoot.algebraMap_eq]
    rw [← IsScalarTower.algebraMap_apply]
  rw [e]
  exact this

end General

theorem exists_algEquiv_of_roots (K : Type*) [Field K] (q : K[X]) (hq : Irreducible q)
    (hm : q.Monic) (ρ ρ' : AlgebraicClosure K) (h : aeval ρ q = 0) (h' : aeval ρ' q = 0) :
    ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, τ ρ = ρ' := by
  have e1 := minpoly.eq_of_irreducible_of_monic hq h hm
  have e2 := minpoly.eq_of_irreducible_of_monic hq h' hm
  obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (AlgebraicClosure K)).1 (e2.symm.trans e1)
  exact ⟨τ, hτ⟩

theorem loc_spec (K : Type*) [Field K] (p0 : (Polynomial K)[X]) (hm : p0.Monic)
    (hd : 0 < p0.natDegree) (s : Polynomial K) (c : K) (hs : s.eval c ≠ 0)
    (hirr : Irreducible (p0.map (Polynomial.evalRingHom c))) :
    (∃ ψ : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+* AlgebraicClosure K,
      ψ.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c)) ∧
    ∀ ψ ψ' : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+*
        AlgebraicClosure K,
      ψ.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) →
      ψ'.comp (algebraMap (Polynomial K) _) =
        (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) →
      ∃ τ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
        ψ' = (τ : AlgebraicClosure K →+* AlgebraicClosure K).comp ψ := by
  set φ := (algebraMap K (AlgebraicClosure K)).comp (Polynomial.evalRingHom c) with hφ
  constructor
  · have hdeg : (p0.map φ).degree ≠ 0 := by
      have : 0 < (p0.map φ).natDegree := by rw [hm.natDegree_map]; exact hd
      exact (natDegree_pos_iff_degree_pos.1 this).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    refine loc_exists_hom p0 s φ ?_ ρ ?_
    · simpa [φ] using hs
    · rwa [IsRoot, eval_map] at hρ
  · intro ψ ψ' hψ hψ'
    have hroot : ∀ χ : Localization.Away (algebraMap (Polynomial K) (AdjoinRoot p0) s) →+*
        AlgebraicClosure K, χ.comp (algebraMap (Polynomial K) _) = φ →
        aeval (χ (algebraMap (AdjoinRoot p0) _ (AdjoinRoot.root p0)))
          (p0.map (Polynomial.evalRingHom c)) = 0 := by
      intro χ hχ
      rw [aeval_def, eval₂_map, ← hφ, ← hχ]
      exact loc_root_eval p0 s χ
    obtain ⟨τ, hτ⟩ := exists_algEquiv_of_roots K _ hirr (hm.map _) _ _ (hroot ψ hψ) (hroot ψ' hψ')
    refine ⟨τ, loc_hom_ext p0 s ?_ ?_⟩
    · rw [hψ', RingHom.comp_assoc, hψ]
      refine RingHom.ext fun a => ?_
      simp [φ]
    · rw [← hτ]
      rfl
