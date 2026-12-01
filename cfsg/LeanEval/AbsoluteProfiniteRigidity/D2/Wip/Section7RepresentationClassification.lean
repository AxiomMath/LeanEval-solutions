module

public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7CharacterRigidity
public import LeanEval.AbsoluteProfiniteRigidity.D2.Wip.Section7InfiniteRepresentation

@[expose] public section

namespace Submission.Section7RepresentationClassification

open Submission.BianchiPresentationGenerators
open Submission.Section7CharacterRigidity
open Submission.Section7ExceptionalFinite
open Submission.Section7InfiniteRepresentation
open Submission.Section7TraceNormalization

universe u

noncomputable section

abbrev SL2 (K : Type u) [CommRing K] :=
  Matrix.SpecialLinearGroup (Fin 2) K

abbrev PSL2 (K : Type u) [CommRing K] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) K

/-- The generator-level Galois-rigidity statement furnished by the Section 7
trace calculation.  Every infinite-image representation of the Eisenstein
Bianchi group has, after choosing special-linear lifts and one simultaneous
change of basis, one of the two explicit Eisenstein model triples. -/
theorem infinite_bianchi_representation_has_eisenstein_model_generators
    {K : Type u} [Field K] [CharZero K]
    (rho : PSL3 →* PSL2 K) [Infinite rho.range] :
    ∃ w : K, w ^ 2 - w + 1 = 0 ∧
      ∃ A B C : SL2 K,
        projectivizationHom K A = rho x ∧
        projectivizationHom K B = rho y ∧
        projectivizationHom K C = rho z ∧
        ∃ T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelAMatrix (K := K))) =
            Matrix.toLinAlgEquiv'
              (A : Matrix (Fin 2) (Fin 2) K) ∧
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelBMatrix w)) =
            Matrix.toLinAlgEquiv'
              (B : Matrix (Fin 2) (Fin 2) K) ∧
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelCMatrix w)) =
            Matrix.toLinAlgEquiv'
              (C : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨A₀, B₀, C₀, A, B, C, hA₀, hB₀, hC₀,
      hsameA, hsameB, hsameC, htA, htB, htC, htAB, htAC, htBC,
      htABC⟩ :=
    exists_eisenstein_normalized_lifts_of_infinite_bianchi_representation rho
  dsimp only at htABC
  let t : K := slTrace (A * B * C)
  let w : K := 1 - t
  have hw : w ^ 2 - w + 1 = 0 := by
    exact one_sub_root (by simpa only [t] using htABC)
  obtain ⟨T, hA, hB, hC⟩ :=
    exists_linearEquiv_conjugating_eisenstein_normalized_triple
      A B C htA htB htC htAB htAC htBC (by simpa only [t] using htABC)
  have hprojA : projectivizationHom K A = rho x :=
    (projectivization_eq_of_sameProjectiveLift hsameA).trans hA₀
  have hprojB : projectivizationHom K B = rho y :=
    (projectivization_eq_of_sameProjectiveLift hsameB).trans hB₀
  have hprojC : projectivizationHom K C = rho z :=
    (projectivization_eq_of_sameProjectiveLift hsameC).trans hC₀
  refine ⟨w, hw, A, B, C, hprojA, hprojB, hprojC, T, ?_, ?_, ?_⟩
  · simpa only [w, t] using hA
  · simpa only [w, t] using hB
  · simpa only [w, t] using hC

/-- Relative to a chosen Eisenstein root, the parameter in the preceding
classification is exactly that root or its nontrivial conjugate. -/
theorem infinite_bianchi_representation_model_parameter_dichotomy
    {K : Type u} [Field K] [CharZero K]
    (omega : K) (homega : omega ^ 2 - omega + 1 = 0)
    (rho : PSL3 →* PSL2 K) [Infinite rho.range] :
    ∃ w : K, (w = omega ∨ w = 1 - omega) ∧
      ∃ A B C : SL2 K,
        projectivizationHom K A = rho x ∧
        projectivizationHom K B = rho y ∧
        projectivizationHom K C = rho z ∧
        ∃ T : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K),
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelAMatrix (K := K))) =
            Matrix.toLinAlgEquiv'
              (A : Matrix (Fin 2) (Fin 2) K) ∧
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelBMatrix w)) =
            Matrix.toLinAlgEquiv'
              (B : Matrix (Fin 2) (Fin 2) K) ∧
          (LinearEquiv.conjAlgEquiv K T)
              (Matrix.toLinAlgEquiv' (modelCMatrix w)) =
            Matrix.toLinAlgEquiv'
              (C : Matrix (Fin 2) (Fin 2) K) := by
  obtain ⟨w, hw, A, B, C, hA, hB, hC, T, hTA, hTB, hTC⟩ :=
    infinite_bianchi_representation_has_eisenstein_model_generators rho
  have hroot : w = omega ∨ w = 1 - omega :=
    Submission.FrickeTrace.eq_root_or_conjugate_root homega hw
  exact ⟨w, hroot, A, B, C, hA, hB, hC, T, hTA, hTB, hTC⟩

end

end Submission.Section7RepresentationClassification
