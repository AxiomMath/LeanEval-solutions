module

public import LeanEval.Ore.Lie.ExcResidue.F4Three.LeviHom
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Defs
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Real
public import LeanEval.Ore.Lie.ExcResidue.F4Three.Cover.Final

public import LeanEval.Ore.Lie.ExcResidue.RGVar

/-!
# F4(3): sorried skeleton (relative Gauss with the A₂×A₁ Levi "a", q = 3)

Levi a: `A₂ = {α1,α2}` (long, `nodeF4A2`), `A₁ = {α4}` (short, `nodeF4A1`); removed node α3 (index 2).
`L = ⟨G1, z⟩` with `G1 = SL₃(3) × SL₂(3)`, `z = h_{α3}(-1)`. `z` centralises the `A₂` factor and acts on the `A₁`
root group by `-1`, so `L ≅ SL₃(3) × GL₂(3)` with `z ↦ (1, diag(1,-1))`. Order 269568 (GAP, spike @bc51fee9).

Numerics: `numerics/exc-residue/onebit/q3/f4q3b.g` (spike). Every `G1`-class (including `1`, `-1`, and the
`A₁` cores of order 3 and 6) is `c₀ · d₀` with `c₀` in the `L`-class of a source `c` (fpf on `U⁻`) and `d₀` in
the `L`-class of `c⁻¹` (option `false`) or of `ω c⁻¹ ω⁻¹` (option `true`) (fpf on `U`).

Pieces (historical task breakdown; all proved):
* (1') `exists_leviHom_F4a`: extend the product hom of `TwoHom.lean` to `LGrp`, with `z ↦ torusElt α3 (-1)`.
* (2)  `fpf_srcF4a`: fixed-point-freeness of the sources and partners.
* (3)  `cover_F4a`: the finite cover (data `srcF4a`: spike's minimal source table, to be filled in).
* (4)  `real_F4a`: the inverter `ω` and its action `thetaW` on `L`. `thetaW` follows W2's lattice computation
       (the SL₃ sign pattern is still to be confirmed by the Lean proof). Only needed if `opt = true` is used.
* (5)  `f4_three_of_core`: assembly from the "core" form of the bit lemma (hypothesis `hcore`).
The F4 sq-bit lemma (309b7409) is a hypothesis (`hcore`).
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.F4Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore
  CFSG.LeanEval.Ore.ExcSmall CFSG.LeanEval.Ore.ExcResidue.Q2Bit

@[expose] def litA : Matrix.SpecialLinearGroup (Fin 3) F3 := ⟨!![0, 0, 1; 2, 0, 0; 1, 2, 1], by decide⟩
@[expose] def litB0 : GL (Fin 2) F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 0; 1, 2] (by decide)
@[expose] def litB1 : GL (Fin 2) F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![2, 1; 1, 1] (by decide)
@[expose] def litB2 : GL (Fin 2) F3 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 2; 2, 0] (by decide)


/-! ### (1') the Levi hom -/

theorem exists_leviHom_F4a : ∃ π : LGrp →* ModGL Tag.F4 F3,
    TwoHomSpec nodeF4A2 nodeF4A1 (π.comp incG1) ∧ NormG1 (π.comp incG1) ∧ π zL = torusElt Tag.F4 F3 2 (-1) ∧
    ∀ c, π c ∈ parabolicLevi Tag.F4 F3 (pathSet nodeF4A2 ∪ pathSet nodeF4A1) := by
  obtain ⟨π, h1, hn, h2, h3⟩ := exists_leviHom_aux
  have hz : zL = (1, Dgl) := Prod.ext rfl (Units.ext rfl)
  exact ⟨π, h1, hn, by rw [hz]; exact h2, h3⟩

end CFSG.LeanEval.Ore.ExcResidue.F4Three
