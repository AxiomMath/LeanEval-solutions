module

public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.EffectiveNebentypus

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.ReflectionGamma0
open UpperHalfPlane HyperbolicQuotient EffectiveNebentypus ReflectionMatrix CongruenceSubgroup
open scoped MatrixGroups

/-- Reflection changes both off-diagonal signs and preserves the actual Gamma0 condition. -/
def gamma {q : ℕ} (g : Gamma0 q) : Gamma0 q :=
  ⟨sl g.val, by
    apply Gamma0_mem.mpr
    change ((-(g.val 1 0) : ℤ) : ZMod q)=0
    rw [Int.cast_neg,Gamma0_mem.mp g.property,neg_zero]⟩

@[simp] lemma gamma_involutive {q : ℕ} (g : Gamma0 q) : gamma (gamma g)=g := by
  apply Subtype.ext
  exact sl_involutive g.val

lemma gamma_smul {q : ℕ} (g : Gamma0 q) (z : UpperHalfPlane) :
    J • (g • z)=gamma g • (J • z) := ReflectionMatrix.smul g.val z

@[simp] lemma nebentypus_gamma {q : ℕ} (χ : DirichletCharacter ℂ q) (g : Gamma0 q) :
    KloostermanCosets.nebentypus χ (gamma g)=KloostermanCosets.nebentypus χ g := by
  simp [KloostermanCosets.nebentypus_apply,gamma,sl]

/-- A concrete effective conjugation, independent of central representative by its action formula. -/
def effective {q : ℕ} (g : effectiveGamma0 q) : effectiveGamma0 q :=
  gamma0Projection q (gamma (Classical.choose (gamma0Projection_surjective q g)))

lemma effective_smul {q : ℕ} (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    J • (g • z)=effective g • (J • z) := by
  have h := gamma_smul (Classical.choose (gamma0Projection_surjective q g)) z
  simpa only [effective,← gamma0Projection_smul,
    Classical.choose_spec (gamma0Projection_surjective q g)] using h

lemma ext {q : ℕ} {g h : effectiveGamma0 q} (he : ∀ z : UpperHalfPlane, g • z=h • z) : g=h := by
  apply Subtype.ext
  apply Subtype.ext
  exact Equiv.ext he

@[simp] lemma effective_involutive {q : ℕ} (g : effectiveGamma0 q) : effective (effective g)=g := by
  apply ext
  intro z
  have h := effective_smul (effective g) (J • z)
  rw [J_involutive,← effective_smul, J_involutive] at h
  exact h.symm

/-- The genuine effective reflection reindexing, used for fundamental-domain and Poincare transport. -/
def equiv (q : ℕ) : effectiveGamma0 q ≃ effectiveGamma0 q :=
  { toFun := effective, invFun := effective,
    left_inv := effective_involutive, right_inv := effective_involutive }

@[simp] lemma character_effective {q : ℕ} (χ : DirichletCharacter ℂ q) (g : effectiveGamma0 q) :
    character χ (effective g)=character χ g := by
  rw [effective,character_projection,nebentypus_gamma]
  have h := congrArg (character χ) (Classical.choose_spec (gamma0Projection_surjective q g))
  simpa only [character_projection] using h

lemma automorphic {q : ℕ} (χ : DirichletCharacter ℂ q) {F : UpperHalfPlane → ℂ}
    (hF : ∀ g : effectiveGamma0 q, ∀ z, F (g • z)=character χ g*F z)
    (g : effectiveGamma0 q) (z : UpperHalfPlane) :
    F (J • (g • z))=character χ g*F (J • z) := by
  rw [effective_smul,hF,character_effective]

end DirichletWeylBound.ReflectionGamma0
