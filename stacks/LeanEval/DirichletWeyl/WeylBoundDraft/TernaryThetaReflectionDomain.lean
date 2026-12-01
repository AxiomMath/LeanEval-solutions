module

public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaLift
public import LeanEval.DirichletWeyl.WeylBoundDraft.ReflectionMatrix
public import LeanEval.DirichletWeyl.WeylBoundDraft.TernaryThetaSourceReflection

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.TernaryThetaReflectionDomain
open UpperHalfPlane HyperbolicQuotient TernaryThetaPrincipalDomain ReflectionMatrix
open CongruenceSubgroup MeasureTheory TernaryThetaDiscriminant TernaryThetaCuspPairing
open scoped MatrixGroups Pointwise

lemma principal_mem {N : ℕ} {g : SL(2,ℤ)} (hg : g∈Gamma N) : sl g∈Gamma N := by
  have h := Gamma_mem.mp hg
  apply Gamma_mem.mpr
  change (g 0 0:ZMod N)=1 ∧ ((-g 0 1:ℤ):ZMod N)=0 ∧
    ((-g 1 0:ℤ):ZMod N)=0 ∧ (g 1 1:ZMod N)=1
  simpa only [Int.cast_neg,neg_eq_zero] using h

def representative {N : ℕ} (g : group N) : SL(2,ℤ) := Classical.choose g.property

lemma representative_mem {N : ℕ} (g : group N) : representative g∈Gamma N :=
  (Classical.choose_spec g.property).1

lemma representative_projection {N : ℕ} (g : group N) :
    effectiveProjection (representative g)=g.val := (Classical.choose_spec g.property).2

def effective {N : ℕ} (g : group N) : group N :=
  ⟨effectiveProjection (sl (representative g)),⟨sl (representative g),principal_mem (representative_mem g),rfl⟩⟩

lemma effective_smul {N : ℕ} (g : group N) (z : ℍ) :
    J • (g • z)=effective g • (J • z) := by
  have h := ReflectionMatrix.smul (representative g) z
  change J • (effectiveProjection (representative g) • z)=
    effectiveProjection (sl (representative g)) • (J • z) at h
  rw [representative_projection] at h
  exact h

lemma effective_involutive {N : ℕ} (g : group N) : effective (effective g)=g := by
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro z
  have h := effective_smul (effective g) (J • z)
  rw [J_involutive,←effective_smul,J_involutive] at h
  exact h.symm

def equiv (N : ℕ) : group N ≃ group N where
  toFun := effective
  invFun := effective
  left_inv := effective_involutive
  right_inv := effective_involutive

lemma fundamental (N : ℕ) :
    IsFundamentalDomain (group N) (J • domain N) volume := by
  apply (TernaryThetaPrincipalDomain.fundamental N).image_of_equiv (MulAction.toPerm J)
    (measurePreserving_smul J⁻¹ volume).quasiMeasurePreserving (equiv N)
  intro g z
  change J • (effective g • z)=g • (J • z)
  rw [effective_smul,effective_involutive]

/-- Reflection preserves the original principal-domain integral of every invariant integrand. -/
lemma integral_reflection (N : ℕ) (f : ℍ→ℂ)
    (hf : ∀g : group N,∀z : ℍ,f (g • z)=f z) :
    (∫z in domain N,f (J • z))=∫z in domain N,f z := by
  calc
    _ = ∫z in J • domain N,f z :=
      ((measurePreserving_smul J volume).setIntegral_image_emb
        (measurableEmbedding_const_smul J) f (domain N)).symm
    _ = _ := (fundamental N).setIntegral_eq (TernaryThetaPrincipalDomain.fundamental N) hf

/-- The unchanged literal lift annihilates every odd source, component by component. -/
lemma lift_zero_of_odd (N : ℕ) [NeZero N] (F : ℍ→ℂ)
    (ha : ∀g : Gamma0 N,∀z : ℍ,F (g.val • z)=F z)
    (ho : ∀z : ℍ,F (J • z)= -F z) (r : Residues N) (τ : ℍ) :
    TernaryThetaLift.lift N F r τ=0 := by
  have h := integral_reflection N (fun z => pairing N F r z τ)
    (TernaryThetaLift.pairing_invariant N F ha r τ)
  have he : (fun z => pairing N F r (J • z) τ)=(fun z => -pairing N F r z τ) := by
    funext z
    simp only [pairing,ho,TernaryThetaSourceReflection.normalized_reflection,star_neg,neg_mul]
  rw [he,integral_neg] at h
  have hz : (∫z in domain N,pairing N F r z τ)=0 := by
    linear_combination -(1/2:ℂ)*h
  unfold TernaryThetaLift.lift TernaryThetaDomainPairing.integral
  rw [hz,mul_zero]

end DirichletWeylBound.TernaryThetaReflectionDomain
