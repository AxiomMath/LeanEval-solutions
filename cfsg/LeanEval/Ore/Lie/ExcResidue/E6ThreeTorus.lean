module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeData
public import LeanEval.Ore.Lie.ExcResidue.TorusPiDiag
public import LeanEval.Ore.Lie.ExcResidue.BitStep
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords

/-!
# E6(3): the square-bit part of the torus lies in `π (SL₆(𝔽₃))`

For `π : SL₆(𝔽₃) → ModGL E6 𝔽₃` extending the `A5` Levi path `nodeE6` (node `α₂` removed), every
`rootDiagUnit a` with `ϖ₂(a)` a square (`ϖ₂ = (1,2,2,3,2,1)`) is `π D`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

/-- the inverse-Cartan row of `α₂` -/
@[expose] def eE6 : Fin Tag.E6.rank → ℤ := ![1, 2, 2, 3, 2, 1]

theorem invCartanRow_E6 : InvCartanRow Tag.E6 ⟨1, by decide⟩ eE6 := by
  intro i; fin_cases i <;> decide

theorem levi_diag_E6
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (a : Fin 5) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3), π D = torusElt Tag.E6 (ZMod 3) (nodeE6 a) (-1) := by
  set X := Matrix.SpecialLinearGroup.transvection
    (show a.castSucc ≠ a.succ from Fin.castSucc_lt_succ.ne) (((-1 : (ZMod 3)ˣ) : ZMod 3)) with hX
  set Y := Matrix.SpecialLinearGroup.transvection
    (show a.succ ≠ a.castSucc from Fin.castSucc_lt_succ.ne')
      (-((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3)) with hY
  have hW : π (X * Y * X) = weylElt Tag.E6 (ZMod 3) (nodeE6 a) (-1) := by
    rw [map_mul, map_mul, hX, hY, hx, hy]
    exact (weylElt_eq_xyx _ _).symm
  refine ⟨(X * Y * X) * (X * Y * X), ?_⟩
  rw [map_mul, hW]; rfl

/-- the generator `α_{node i}^∨(-1)` as a character table row -/
@[expose] def fE6 (i : Fin 5) : Fin Tag.E6.rank → (ZMod 3)ˣ := fun l => (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan (nodeE6 i) l

theorem decomp_E6 : ∀ a : Fin Tag.E6.rank → (ZMod 3)ˣ, (∃ r : (ZMod 3)ˣ, ∏ i, a i ^ eE6 i = r * r) →
    ∃ n : Fin 5 → Fin 2, a = fE6 0 ^ (n 0).val * fE6 1 ^ (n 1).val * fE6 2 ^ (n 2).val *
      fE6 3 ^ (n 3).val * fE6 4 ^ (n 4).val := by
  decide +kernel

theorem torus_sq_le_pi_E6
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hx : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.castSucc ≠ i.succ from Fin.castSucc_lt_succ.ne) c) =
          xUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (hy : ∀ (i : Fin 5) (c : ZMod 3), π (Matrix.SpecialLinearGroup.transvection
        (show i.succ ≠ i.castSucc from Fin.castSucc_lt_succ.ne') c) =
          yUnit Tag.E6 (ZMod 3) (nodeE6 i) c)
    (a : Fin Tag.E6.rank → (ZMod 3)ˣ) (ha : IsSquare (∏ i, a i ^ eE6 i)) :
    ∃ D : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3), π D = rootDiagUnit Tag.E6 a := by
  obtain ⟨r, hr⟩ := ha
  obtain ⟨n, rfl⟩ := decomp_E6 a ⟨r, hr⟩
  choose D hD using levi_diag_E6 hx hy
  have hf : ∀ i, rootDiagUnitHom Tag.E6 (ZMod 3) (fE6 i) = torusElt Tag.E6 (ZMod 3) (nodeE6 i) (-1) :=
    fun i => (torusElt_eq_rootDiagUnit (nodeE6 i) (-1)).symm
  refine ⟨D 0 ^ (n 0).val * D 1 ^ (n 1).val * D 2 ^ (n 2).val * D 3 ^ (n 3).val * D 4 ^ (n 4).val,
    ?_⟩
  have key : π (D 0 ^ (n 0).val * D 1 ^ (n 1).val * D 2 ^ (n 2).val * D 3 ^ (n 3).val *
      D 4 ^ (n 4).val) = rootDiagUnitHom Tag.E6 (ZMod 3) (fE6 0 ^ (n 0).val * fE6 1 ^ (n 1).val *
        fE6 2 ^ (n 2).val * fE6 3 ^ (n 3).val * fE6 4 ^ (n 4).val) := by
    simp only [map_mul, map_pow, hD, hf]
  exact key

end CFSG.LeanEval.Ore.ExcResidue.E6Three
