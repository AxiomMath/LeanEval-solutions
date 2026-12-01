module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspKernelTerms

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspStabilizer
open Complex Matrix.SpecialLinearGroup KloostermanCosets CuspStabilizer CuspScaling
open HyperbolicQuotient EffectiveNebentypus AllCuspLogPackets AllCuspKernelTerms
open scoped MatrixGroups
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual normalized translation subgroup of the chosen cusp in the effective group. -/
def stabilizer (i : SingularCusp χ) : Subgroup (effectiveGamma0 q) :=
  (CuspStabilizer.stabilizer q (RationalCuspAtlas.matrix i.val)).map (gamma0Projection q)

/-- The actual nth normalized cusp translation. -/
def translation (i : SingularCusp χ) (n : ℤ) : effectiveGamma0 q :=
  gamma0Projection q ((generator q (RationalCuspAtlas.matrix i.val))^n)

lemma translation_mem (i : SingularCusp χ) (n : ℤ) : translation χ i n ∈ stabilizer χ i :=
  ⟨_,(CuspStabilizer.stabilizer q _).zpow_mem (generator_mem q _) n,rfl⟩

lemma stabilizer_range (i : SingularCusp χ) :
    (stabilizer χ i : Set (effectiveGamma0 q))=Set.range (translation χ i) := by
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨n,rfl | rfl⟩ := (stabilizer_shape q (RationalCuspAtlas.matrix i.val) b).mp hb
    · exact ⟨n,rfl⟩
    · refine ⟨n,?_⟩
      rw [map_mul,(gamma0Projection_eq_one_iff (minusIdentity q)).mpr (Or.inr rfl),one_mul]
      rfl
  · rintro ⟨n,rfl⟩
    exact translation_mem χ i n

lemma character_translation (i : SingularCusp χ) (n : ℤ) : character χ (translation χ i n)=1 := by
  rw [translation,character_projection]
  exact i.property _ ((CuspStabilizer.stabilizer q _).zpow_mem (generator_mem q _) n)

/-- Exact normalized conjugacy for every positive and negative integral translation. -/
theorem translation_action (i : SingularCusp χ) (n : ℤ) (z : UpperHalfPlane) :
    (scaling q (RationalCuspAtlas.matrix i.val))⁻¹ •
      (translation χ i n • (scaling q (RationalCuspAtlas.matrix i.val) • z)) = (n:ℝ) +ᵥ z := by
  let σ := RationalCuspAtlas.matrix i.val
  have he : mapGL ℝ ((generator q σ)^n).val =
      scaling q σ * mapGL ℝ (KloostermanCosets.translation n) * (scaling q σ)⁻¹ := by
    rw [show ((generator q σ)^n).val=(generator q σ).val^n from rfl,map_zpow]
    rw [← scaling_conjugates q σ,conj_zpow]
    congr 1
    rw [← map_zpow]
    congr 1
    simp only [translation_eq_T_zpow,zpow_one]
  rw [translation,gamma0Projection_smul]
  change (scaling q σ)⁻¹ • (mapGL ℝ ((generator q σ)^n).val • (scaling q σ • z)) = _
  rw [he,mul_smul,mul_smul,inv_smul_smul,inv_smul_smul]
  change KloostermanCosets.translation n • z = _
  rw [translation_eq_T_zpow]
  exact UpperHalfPlane.modular_T_zpow_smul z n

lemma translation_injective (i : SingularCusp χ) : Function.Injective (translation χ i) := by
  intro n m h
  have he := congrArg (fun a : effectiveGamma0 q =>
    (scaling q (RationalCuspAtlas.matrix i.val))⁻¹ •
      (a • (scaling q (RationalCuspAtlas.matrix i.val) • (⟨I,by simp⟩ : UpperHalfPlane)))) h
  rw [translation_action,translation_action] at he
  have hr := congrArg UpperHalfPlane.re he
  simpa using hr

lemma transition_translation (i : SingularCusp χ) (n : ℤ) (x r : ℝ) :
    transition χ i i (translation χ i n) x r=
      (⟨⟨x+n,Real.exp r⟩,Real.exp_pos r⟩ : UpperHalfPlane) := by
  rw [transition,point,translation_action]
  apply UpperHalfPlane.ext
  apply Complex.ext
  · simp [add_comm]
  · simp

lemma term_translation (i : SingularCusp χ) (g : AllCuspComplexLogPackets.Test)
    (n : ℤ) (x r : ℝ) : term χ i i g (translation χ i n) x r =
      (HorizontalMeanPartition.cutoff (x+n):ℂ) * (Real.exp (r/2):ℂ) * g.val r := by
  rw [term,character_translation,transition_translation]
  simp only [inv_one,one_mul,UpperHalfPlane.mk_re,UpperHalfPlane.mk_im,Real.log_exp]

end DirichletWeylBound.AllCuspStabilizer
