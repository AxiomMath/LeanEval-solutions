module

public import LeanEval.Ore.Lie.ExcResidue.RealityTwo
public import LeanEval.Ore.Lie.ExcResidue.RGAssembly
public import LeanEval.Ore.Lie.ExcResidue.SingerComp
public import LeanEval.Ore.Lie.ExcResidue.TwoFpf
public import LeanEval.Ore.Lie.ExcResidue.MatCover.SingerBridge

/-!
# Pending inputs for E7(2), E8(2) (sorried; each is another worker's piece)

* `fpf_*`: T-act (309b7409, `-x-rg-act`) + T2-3 criterion: fixed-point-freeness of `π S` on the radicals.
* `cov_*`: T2-4 (`-x-rg-cover`): every `A ∈ SL_n(2)` is `P S P⁻¹ · Q S^ε Q⁻¹`.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.TwoData

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

theorem fpf_E7 {ε : Fin 7 → Fin 7 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2) →* ModGL Tag.E7 (ZMod 2)}
    (hπ : PathHomSpec nodeE7 ε π) :
    (∀ y ∈ parabolicRadical Tag.E7 (ZMod 2) (pathSet nodeE7),
      π (twProd (ZMod 2) 6 SE7) * y = y * π (twProd (ZMod 2) 6 SE7) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E7 (ZMod 2) (pathSet nodeE7),
      π (twProd (ZMod 2) 6 SE7) * y = y * π (twProd (ZMod 2) 6 SE7) → y = 1) := fpf_E7' hπ

theorem fpf_E8 {ε : Fin 8 → Fin 8 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2) →* ModGL Tag.E8 (ZMod 2)}
    (hπ : PathHomSpec nodeE8 ε π) :
    (∀ y ∈ parabolicRadical Tag.E8 (ZMod 2) (pathSet nodeE8),
      π (twProd (ZMod 2) 7 SE8) * y = y * π (twProd (ZMod 2) 7 SE8) → y = 1) ∧
    (∀ y ∈ oppRadical Tag.E8 (ZMod 2) (pathSet nodeE8),
      π (twProd (ZMod 2) 7 SE8) * y = y * π (twProd (ZMod 2) 7 SE8) → y = 1) := fpf_E8' hπ

theorem cov_E7 : ∀ A : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2),
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 7) (ZMod 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * twProd (ZMod 2) 6 SE7 * P⁻¹ * (Q * twProd (ZMod 2) 6 SE7 ^ ε * Q⁻¹) := by
  have h : ExcResidue.S7 = twProd (ZMod 2) 6 SE7 := by
    apply Subtype.ext; ext i j
    rw [ExcResidue.S7_eq_compMat (by simpa [fE7] using fE7_natDegree) i j,
      twProd_E7_eq_compMat i j]
    rfl
  rw [← h]
  exact ExcResidue.singer_cover7

theorem cov_E8 : ∀ A : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2),
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 8) (ZMod 2), ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      A = P * twProd (ZMod 2) 7 SE8 * P⁻¹ * (Q * twProd (ZMod 2) 7 SE8 ^ ε * Q⁻¹) := by
  have h : ExcResidue.S8 = twProd (ZMod 2) 7 SE8 := by
    apply Subtype.ext; ext i j
    rw [ExcResidue.S8_eq_compMat (by simpa [fE8] using fE8_natDegree) i j,
      twProd_E8_eq_compMat i j]
    rfl
  rw [← h]
  exact ExcResidue.singer_cover8

end CFSG.LeanEval.Ore.ExcResidue.TwoData
