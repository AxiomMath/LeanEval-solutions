module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega1
public import LeanEval.Ore.Lie.TwistedE6.G.ThreeSym1
public import LeanEval.Ore.Lie.TwistedE6.G.Node1Cov

/-!
# ²E₆(3), node 1: the element `ω = n_{w^P}`, value in the minuscule group
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k] {θ : k →+* k}

/-- `E₆` expansion of a relative letter -/
@[expose] def relE : Fin (Tag.rank .F4) → List (Fin (Tag.rank .E6))
  | ⟨0, _⟩ => [1]
  | ⟨1, _⟩ => [3]
  | ⟨2, _⟩ => [2, 4]
  | ⟨3, _⟩ => [0, 5]

theorem Om_append (a b : List (Fin (Tag.rank .E6))) : Om k (a ++ b) = Om k a * Om k b := by
  simp [Om]

theorem nHatE_Om (i : Fin (Tag.rank .F4)) : nHatE k i = Om k (relE i) := by
  fin_cases i
  · simp [Om, relE, nHatE_zero]; rfl
  · simp [Om, relE, nHatE_one]; rfl
  · simp [Om, relE, nHatE_two]; rfl
  · simp [Om, relE, nHatE_three]; rfl

theorem val_Nw (l : List (Fin (Tag.rank .F4))) :
    ((Nw θ l : fixedGroup k θ) : e6Data_valid.minGroup k) = Om k (l.flatMap relE) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have e : Nw θ (j :: l) = nHat θ j * Nw θ l := by simp [Nw]
    rw [e, Subgroup.coe_mul, ih, nHat_val, nHatE_Om, List.flatMap_cons, Om_append]

theorem flatMap_wP : wPword.flatMap relE = omE := by decide +kernel

variable (θ) in
/-- `ω = n_{w^P}` -/
@[expose] def omegaG : fixedGroup k θ := Nw θ wPword

theorem val_omegaG : ((omegaG θ : fixedGroup k θ) : e6Data_valid.minGroup k) = Om k omE := by
  rw [omegaG, val_Nw, flatMap_wP]

theorem omega_conj_xm {i i2 : Fin (Tag.rank .E6)} {ε ε2 : Bool} (h : ConjOK omE i ε i2 ε2 1) (c : k) :
    ((omegaG θ : fixedGroup k θ) : e6Data_valid.minGroup k) * e6Data_valid.xm k (sgnRoot i ε) c *
      ((omegaG θ : fixedGroup k θ) : e6Data_valid.minGroup k)⁻¹ = e6Data_valid.xm k (sgnRoot i2 ε2) c := by
  rw [val_omegaG, mul_inv_eq_iff_eq_mul, Om_xm h]
  simp

end CFSG.LeanEval.Ore.TwistedE6Core
