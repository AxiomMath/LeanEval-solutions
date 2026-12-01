module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.SR.Layer
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.AutForm.ReeG2
public import CFSG.Walter.Ree.Model.PSL2
public import CFSG.Walter.Ree.Model.Fusion
public import CFSG.LieType.Ree.SmallReeOuterThreeKernel
public import CFSG.LieType.Ree.SmallReeTorusAction

/-!
# Node `lf-SR-G2-basic`: coordinates on `U ≤ ²G₂(3^{2a+1})`

`sU t b c` (`smallReeCoord`), with the group law of `small_Ree_positive_coordinate_product`, the torus
`sH s` acting by `(s^{2θ-1}, s^{1-θ}, s^θ)` (`θ = 3^a`) and the field automorphisms acting entrywise.
-/

public noncomputable section

namespace NikolovSegal.Quasisimple.LargeField.SR

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.Walter.Ree.Model NikolovSegal.Quasisimple NikolovSegal.Quasisimple.LargeField
  NikolovSegal.Quasisimple.LargeField.AutForm

variable {a : ℕ} {K : Type} [Field K] [Finite K] [CharP K ReeTag.G2.prime]
  (hK : Nat.card K = 3 ^ (2 * a + 1))

include hK in
/-- `U`-element with coordinates `(t, b, c)`. -/
@[expose] def sU (t b c : K) : ReeTag.G2.reeGamma K a :=
  ⟨smallReeU a K t b c, ReeTag.reeFixedPosUnipotent_le_reeGamma (smallReeU_mem hK t b c)⟩

include hK in
/-- Torus element. -/
@[expose] def sH (s : Kˣ) : ReeTag.G2.reeGamma K a :=
  ⟨smallReeH a K s, (Subgroup.mem_inf.1 (smallReeH_mem hK s)).2⟩

theorem coe_sU (t b c : K) :
    ((sU (a := a) hK t b c : ReeTag.G2.reeGamma K a) : ModGL ReeTag.G2.tag K) =
      smallReeU a K t b c := rfl

theorem coe_sH (s : Kˣ) :
    ((sH (a := a) hK s : ReeTag.G2.reeGamma K a) : ModGL ReeTag.G2.tag K) = smallReeH a K s := rfl

theorem sU_mul (t b c s d e : K) :
    sU (a := a) hK t b c * sU hK s d e = sU hK (t + s) (b + d + smallReeSigma a t * s)
      (c + e - b * s + smallReeSigma a t * s ^ 2) :=
  Subtype.ext (smallReeCoord_mul hK t b c s d e)

theorem sU_zero : sU (a := a) hK 0 0 0 = 1 :=
  Subtype.ext smallReeCoord_zero

theorem sU_inv (t b c : K) :
    (sU (a := a) hK t b c)⁻¹ = sU hK (-t) (-b + t * smallReeSigma a t)
      (-c - b * t - t ^ 2 * smallReeSigma a t) :=
  Subtype.ext (by
    rw [Subgroup.coe_inv]
    exact smallReeCoord_inv hK t b c)

theorem sU_inj {t b c t' b' c' : K} (h : sU (a := a) hK t b c = sU (a := a) hK t' b' c') :
    t = t' ∧ b = b' ∧ c = c' :=
  by
  have h2 := Subtype.ext_iff.1 h
  exact smallReeU_inj h2

/-- Torus characters. -/
@[expose] def chi0 (a : ℕ) {K : Type} [Field K] (s : Kˣ) : K := ((s ^ (2 * 3 ^ a - 1) : Kˣ) : K)
@[expose] def chi2 (a : ℕ) {K : Type} [Field K] (s : Kˣ) : K :=
  ((s ^ (1 - (3 ^ a : ℤ)) : Kˣ) : K)
@[expose] def chi3 (a : ℕ) {K : Type} [Field K] (s : Kˣ) : K := (s : K) ^ 3 ^ a

theorem sU_act (σ : K ≃+* K) (s : Kˣ) (t b c : K) :
    (MulAut.conj (sH (a := a) hK s) * ReeTag.G2.reeGammaFieldAut K a σ) (sU hK t b c) =
      sU hK (chi0 a s * σ t) (chi2 a s * σ b) (chi3 a s * σ c) := by
  apply Subtype.ext
  have h1 : ((ReeTag.G2.reeGammaFieldAut K a σ (sU (a := a) hK t b c) :
      ReeTag.G2.reeGamma K a) : ModGL ReeTag.G2.tag K) =
      smallReeCoord a K (σ t) (σ b) (σ c) :=
    (ReeTag.coe_reeGammaFieldAut σ _).trans (entrywise_smallReeCoord _ _ _ _)
  rw [MulAut.mul_apply, MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_mul, h1,
    Subgroup.coe_inv]
  exact ReeTag.smallReeTorusElt_conj_smallReeCoord hK s _ _ _

end NikolovSegal.Quasisimple.LargeField.SR
