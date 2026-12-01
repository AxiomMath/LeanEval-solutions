module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Localization.Away.Basic

set_option maxSynthPendingDepth 3

/-!
# Descent cluster: the ring `A₁ = k₁[X]_f = k₁ ⊗_k k[X]_f`

`A1 f k₁ = Localization.Away (f.map (algebraMap k k₁))`, with the maps `ιk : k₁ → A₁`,
`ιA : k[X]_f → A₁`, and the universal property `lift1`: a pair `(θ, ψ)` of compatible ring maps
`k₁ → R`, `k[X]_f → R` factors uniquely through `A₁`.
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace KLOS.Descent

variable {k : Type u} [Field k] (f : k[X]) (k₁ : Type u) [Field k₁] [Algebra k k₁]

/-- `k₁[X]_f`. -/
abbrev A1 : Type u := Localization.Away (f.map (algebraMap k k₁))

/-- `k₁ → A₁`. -/
def ιk : k₁ →+* A1 f k₁ := (algebraMap k₁[X] (A1 f k₁)).comp Polynomial.C

/-- `k[X]_f → A₁`. -/
def ιA : Localization.Away f →+* A1 f k₁ :=
  IsLocalization.Away.lift f (g := (algebraMap k₁[X] (A1 f k₁)).comp
    (Polynomial.mapRingHom (algebraMap k k₁))) (by
      simpa using IsLocalization.Away.algebraMap_isUnit (S := A1 f k₁) (f.map (algebraMap k k₁)))

theorem ιA_algebraMap (g : k[X]) :
    ιA f k₁ (algebraMap k[X] (Localization.Away f) g) =
      algebraMap k₁[X] (A1 f k₁) (g.map (algebraMap k k₁)) := by
  simp [ιA, IsLocalization.Away.lift]

variable {f k₁}

theorem A1_ringHom_ext {R : Type u} [CommRing R] {φ φ' : A1 f k₁ →+* R}
    (h1 : φ.comp (ιk f k₁) = φ'.comp (ιk f k₁))
    (h2 : φ.comp (ιA f k₁) = φ'.comp (ιA f k₁)) : φ = φ' := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (f.map (algebraMap k k₁)))
  apply Polynomial.ringHom_ext
  · intro c
    simpa [ιk] using congrArg (fun g => g c) h1
  · have := congrArg (fun g => g (algebraMap k[X] (Localization.Away f) X)) h2
    simpa [ιA_algebraMap] using this

variable (f k₁)

theorem lift1_aux {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away f))) :
    (Polynomial.eval₂RingHom θ (ψ (algebraMap k[X] (Localization.Away f) X))).comp
      (Polynomial.mapRingHom (algebraMap k k₁)) =
      ψ.comp (algebraMap k[X] (Localization.Away f)) := by
  apply Polynomial.ringHom_ext
  · intro c
    have := congrArg (fun g => g c) h
    have e3 : algebraMap k[X] (Localization.Away f) (C c) = algebraMap k (Localization.Away f) c :=
      (IsScalarTower.algebraMap_apply k k[X] (Localization.Away f) c).symm
    simpa [e3] using this
  · simp

/-- Universal property of `A₁ = k₁ ⊗_k k[X]_f`. -/
def lift1 {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away f))) :
    A1 f k₁ →+* R :=
  IsLocalization.Away.lift (f.map (algebraMap k k₁))
    (g := Polynomial.eval₂RingHom θ (ψ (algebraMap k[X] (Localization.Away f) X))) (by
      have e := congrArg (fun g => g f) (lift1_aux f k₁ θ ψ h)
      simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at e
      rw [e]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away f) f).map ψ)

theorem lift1_comp_ιk {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away f))) :
    (lift1 f k₁ θ ψ h).comp (ιk f k₁) = θ := by
  ext c
  simp [lift1, ιk, IsLocalization.Away.lift]

theorem lift1_comp_ιA {R : Type u} [CommRing R] (θ : k₁ →+* R) (ψ : Localization.Away f →+* R)
    (h : θ.comp (algebraMap k k₁) = ψ.comp (algebraMap k (Localization.Away f))) :
    (lift1 f k₁ θ ψ h).comp (ιA f k₁) = ψ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun g => ?_)
  have := lift1_aux f k₁ θ ψ h
  have e2 := congrArg (fun φ => φ g) this
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom] at e2
  simp only [RingHom.comp_apply, ιA_algebraMap]
  simpa [lift1, IsLocalization.Away.lift] using e2

end KLOS.Descent

end
