module

public import LeanEval.DirichletWeyl.WeylBoundDraft.AllCuspProjectedAction
public import Mathlib.Analysis.Calculus.Deriv.Star

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.AllCuspCompletedCharacter
open scoped ComplexConjugate
open Complex UpperHalfPlane AllCuspLogPackets AllCuspFiniteWeightAction
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

/-- The actual completed theta continuation in the original character convention. -/
def corrected (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  conj (AllCuspBinaryEpstein.completed χ i j ψ z (conj s))

lemma corrected_smul (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    corrected χ i j ψ (cuspRight χ i γ • z) s=
      EffectiveNebentypus.character χ (HyperbolicQuotient.gamma0Projection q γ)*
        corrected χ i j ψ z s := by
  unfold corrected
  rw [AllCuspProjectedAction.completed_covariance,map_mul,
    Complex.inv_eq_conj (EffectiveNebentypus.norm_character χ _),conj_conj]

/-- Place the genuine continued family in the original global coordinates. -/
def globalCompleted (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q) (z : ℍ) (s : ℂ) : ℂ :=
  corrected χ i j ψ ((RationalCuspAtlas.matrix i.val)⁻¹ • z) s

lemma globalCompleted_gamma (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (γ : CongruenceSubgroup.Gamma0 q) (z : ℍ) (s : ℂ) :
    globalCompleted χ i j ψ (γ.val • z) s=
      KloostermanCosets.nebentypus χ γ*globalCompleted χ i j ψ z s := by
  unfold globalCompleted
  have hz : (RationalCuspAtlas.matrix i.val)⁻¹ • (γ.val • z)=
      cuspRight χ i γ • ((RationalCuspAtlas.matrix i.val)⁻¹ • z) := by
    simp only [cuspRight,←mul_smul,mul_assoc,mul_inv_cancel,mul_one]
  rw [hz,corrected_smul,EffectiveNebentypus.character_projection]

lemma globalCompleted_effective (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (g : HyperbolicQuotient.effectiveGamma0 q) (z : ℍ) (s : ℂ) :
    globalCompleted χ i j ψ (g • z) s=
      EffectiveNebentypus.character χ g*globalCompleted χ i j ψ z s :=
  EffectiveNebentypus.automorphic χ (F:=fun z=>globalCompleted χ i j ψ z s)
    (fun γ z=>globalCompleted_gamma χ i j ψ γ z s) g z

lemma differentiableAt_corrected (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : s≠0) (hs1 : s≠1) :
    DifferentiableAt ℂ (corrected χ i j ψ z) s := by
  have hc : conj s≠0 := by
    intro he
    exact hs (by simpa only [conj_conj,map_zero] using congrArg conj he)
  have hc1 : conj s≠1 := by
    intro he
    exact hs1 (by simpa only [conj_conj,map_one] using congrArg conj he)
  change DifferentiableAt ℂ (conj ∘ AllCuspBinaryEpstein.completed χ i j ψ z ∘ conj) s
  simpa only [conj_conj] using
    (AllCuspBinaryEpstein.analyticAt_completed χ i j ψ z hc hc1).differentiableAt.conj_conj

lemma analyticAt_corrected (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : s≠0) (hs1 : s≠1) :
    AnalyticAt ℂ (corrected χ i j ψ z) s := by
  let U : Set ℂ := {0,1}ᶜ
  have ho : IsOpen U := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hd : DifferentiableOn ℂ (corrected χ i j ψ z) U := by
    intro w hw
    have hw0 : w≠0 := fun he=>hw (by simp [he])
    have hw1 : w≠1 := fun he=>hw (by simp [he])
    exact (differentiableAt_corrected χ i j ψ z hw0 hw1).differentiableWithinAt
  exact hd.analyticOnNhd ho s (by simp [U,hs,hs1])

lemma analyticAt_globalCompleted (i j : SingularCusp χ) (ψ : DirichletCharacter ℂ q)
    (z : ℍ) {s : ℂ} (hs : s≠0) (hs1 : s≠1) :
    AnalyticAt ℂ (globalCompleted χ i j ψ z) s :=
  analyticAt_corrected χ i j ψ _ hs hs1

end DirichletWeylBound.AllCuspCompletedCharacter
