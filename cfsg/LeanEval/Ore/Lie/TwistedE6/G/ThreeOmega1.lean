module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeOmega0

/-!
# ²E₆: the Weyl element `Ω_E` of `w^P = w₀ w₀^L` in the minuscule group, and its action on simple root elements

`omE` is the `E₆` expansion of the reduced `F₄`-word `[1,2,0,1,2,3,2,1,2,0,1,2,3,1,2,0,1,2,0,1]`.
It maps `x_{α_i}(c) ↦ x_{α_{τ i}}(c)` with sign `+1` for `τ = (0 ↦ 4, 1 ↦ 1, 2 ↦ 5, 4 ↦ 0, 5 ↦ 2)`
(and likewise for the negative roots).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.TwistedE6 CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Universal
  CFSG.ClassicalInvolution.ModelFacts

variable {k : Type} [Field k]

/-- the relative word of `w^P` -/
@[expose] def wPword : List (Fin (Tag.rank .F4)) :=
  [1, 2, 0, 1, 2, 3, 2, 1, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 0, 1]

/-- its `E₆` expansion (`nf 0 ↦ nd 1`, `nf 1 ↦ nd 3`, `nf 2 ↦ nd 2 nd 4`, `nf 3 ↦ nd 0 nd 5`) -/
@[expose] def omE : List (Fin (Tag.rank .E6)) :=
  [3, 2, 4, 1, 3, 2, 4, 0, 5, 2, 4, 3, 2, 4, 1, 3, 2, 4, 0, 5, 3, 2, 4, 1, 3, 2, 4, 1, 3]

/-- the group element -/
@[expose] def Om (k : Type) [Field k] (l : List (Fin (Tag.rank .E6))) : e6Data_valid.minGroup k :=
  (l.map (fun i => e6Data_valid.nm k i)).prod

theorem endo_Om (l : List (Fin (Tag.rank .E6))) : e6Data_valid.endo k (Om k l) = nProd k l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : Om k (i :: l) = e6Data_valid.nm k i * Om k l := by simp [Om]
    rw [e, e6Data_valid.endo_mul, ih, e6Data_valid.endo_nm]
    simp [nProd]

theorem Om_xm {l : List (Fin (Tag.rank .E6))} {i i2 : Fin (Tag.rank .E6)} {ε ε2 : Bool} {σ : ℤ}
    (h : ConjOK l i ε i2 ε2 σ) (c : k) :
    Om k l * e6Data_valid.xm k (sgnRoot i ε) c =
      e6Data_valid.xm k (sgnRoot i2 ε2) ((σ : k) * c) * Om k l := by
  apply e6Data_valid.endo_injective k
  rw [e6Data_valid.endo_mul, e6Data_valid.endo_mul, e6Data_valid.endo_xm, e6Data_valid.endo_xm, endo_Om,
    mul_add, add_mul, mul_one, one_mul, mul_smul_comm, nProd_conj_rootOp h, smul_mul_assoc]
  simp [smul_smul]
  rw [mul_comm]

theorem ok_0p : ConjOK omE 0 true 4 true 1 := by decide +kernel
theorem ok_0m : ConjOK omE 0 false 4 false 1 := by decide +kernel
theorem ok_1p : ConjOK omE 1 true 1 true 1 := by decide +kernel
theorem ok_1m : ConjOK omE 1 false 1 false 1 := by decide +kernel
theorem ok_2p : ConjOK omE 2 true 5 true 1 := by decide +kernel
theorem ok_2m : ConjOK omE 2 false 5 false 1 := by decide +kernel
theorem ok_4p : ConjOK omE 4 true 0 true 1 := by decide +kernel
theorem ok_4m : ConjOK omE 4 false 0 false 1 := by decide +kernel
theorem ok_5p : ConjOK omE 5 true 2 true 1 := by decide +kernel
theorem ok_5m : ConjOK omE 5 false 2 false 1 := by decide +kernel

end CFSG.LeanEval.Ore.TwistedE6Core
