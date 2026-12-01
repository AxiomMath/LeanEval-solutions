module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

@[expose] public section

namespace Submission.ProjectiveSpecialLinearMap

universe u v

noncomputable section

abbrev SL2 (R : Type u) [CommRing R] :=
  Matrix.SpecialLinearGroup (Fin 2) R

abbrev PSL2 (R : Type u) [CommRing R] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) R

/-- Entrywise application of a ring homomorphism on `SL₂`. -/
def specialLinearMap
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : SL2 R →* SL2 S :=
  Matrix.SpecialLinearGroup.map f

theorem specialLinearMap_maps_center
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) :
    Subgroup.center (SL2 R) ≤
      (Subgroup.center (SL2 S)).comap (specialLinearMap f) := by
  intro A hA
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
  change specialLinearMap f A ∈ Subgroup.center (SL2 S)
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  obtain ⟨r, hrpow, hrscalar⟩ := hA
  refine ⟨f r, ?_, ?_⟩
  · simpa only [map_pow, map_one] using congrArg f hrpow
  · change Matrix.scalar (Fin 2) (f r) =
      ↑(Matrix.SpecialLinearGroup.map f A)
    rw [Matrix.SpecialLinearGroup.map_apply_coe, ← hrscalar]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply, Matrix.diagonal_apply]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply, hij]

/-- Entrywise application descends through the scalar centers to `PSL₂`. -/
def projectiveMap
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) : PSL2 R →* PSL2 S :=
  QuotientGroup.lift (Subgroup.center (SL2 R))
    ((QuotientGroup.mk' (Subgroup.center (SL2 S))).comp
      (specialLinearMap f)) (by
        intro A hA
        exact (QuotientGroup.eq_one_iff _).2
          (specialLinearMap_maps_center f hA))

theorem projectiveMap_comp_project
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) :
    (projectiveMap f).comp (QuotientGroup.mk' (Subgroup.center (SL2 R))) =
      (QuotientGroup.mk' (Subgroup.center (SL2 S))).comp
        (specialLinearMap f) := by
  unfold projectiveMap
  apply QuotientGroup.lift_comp_mk'

/-- An injective coefficient map reflects scalar special-linear matrices. -/
theorem specialLinearMap_reflects_center
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (A : SL2 R)
    (hA : specialLinearMap f A ∈ Subgroup.center (SL2 S)) :
    A ∈ Subgroup.center (SL2 R) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA ⊢
  obtain ⟨r, hrpow, hrscalar⟩ := hA
  let a : R := (A : Matrix (Fin 2) (Fin 2) R) 0 0
  have hr : r = f a := by
    have hentry := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) S => M 0 0) hrscalar
    simpa [a, specialLinearMap,
      Matrix.SpecialLinearGroup.map_apply_coe,
      Matrix.scalar_apply] using hentry
  rw [hr] at hrscalar
  have hscalar : Matrix.scalar (Fin 2) a =
      (A : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    apply hf
    have hentry := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) S => M i j) hrscalar
    by_cases hij : i = j
    · subst j
      simpa [specialLinearMap,
        Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.scalar_apply, Matrix.diagonal_apply] using hentry
    · simpa [specialLinearMap,
        Matrix.SpecialLinearGroup.map_apply_coe,
        Matrix.scalar_apply, Matrix.diagonal_apply, hij] using hentry
  refine ⟨a, ?_, hscalar⟩
  have hdet := A.2
  rw [← hscalar] at hdet
  simpa [Matrix.det_fin_two, Matrix.scalar_apply, pow_two] using hdet

/-- Injectivity of coefficients passes to the projective special-linear
groups; no extra scalar kernel appears. -/
theorem projectiveMap_injective
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    Function.Injective (projectiveMap f) := by
  intro x y hxy
  obtain ⟨A, rfl⟩ :=
    QuotientGroup.mk'_surjective (Subgroup.center (SL2 R)) x
  obtain ⟨B, rfl⟩ :=
    QuotientGroup.mk'_surjective (Subgroup.center (SL2 R)) y
  have hproject (C : SL2 R) :
      projectiveMap f
          (QuotientGroup.mk' (Subgroup.center (SL2 R)) C) =
        QuotientGroup.mk' (Subgroup.center (SL2 S))
          (specialLinearMap f C) := by
    simpa only [MonoidHom.comp_apply] using
      congrArg (fun g : SL2 R →* PSL2 S => g C)
        (projectiveMap_comp_project f)
  rw [hproject A, hproject B] at hxy
  apply (QuotientGroup.eq_iff_div_mem).2
  apply specialLinearMap_reflects_center f hf (A / B)
  rw [map_div]
  exact (QuotientGroup.eq_iff_div_mem).1 hxy

end

end Submission.ProjectiveSpecialLinearMap
