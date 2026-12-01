module

public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.Cover5.Final
public import LeanEval.Ore.Lie.ExcResidue.Q2Bit.CoverNeg

/-! `SL₅(2)`: `21a · 21b` covers everything, with sign `-1` throughout. -/

public section
noncomputable section
open CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.Q2Cover5

theorem allneg : W0.all (fun e => !e.2.pos) = true := by decide +kernel

theorem sound_neg : ∀ L ∈ gen MatCover.irrBits 5, ∃ w : Wit, w.pos = false ∧ WitOK 5 S Si L w := by
  intro L hL
  obtain ⟨kk, hkk, hLk⟩ := coverB_sound cover hL
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
  subst hkk
  obtain ⟨⟨L', w⟩, hm, hLL⟩ := List.mem_map.mp hLk
  simp only at hLL
  subst hLL
  refine ⟨w, ?_, chunkOK_sound ok0 hm⟩
  have := List.all_eq_true.1 allneg _ hm
  simpa using this

lemma S5_mul : bitMat 5 S * bitMat 5 Si = 1 := by decide +kernel
lemma S5_mul' : bitMat 5 Si * bitMat 5 S = 1 := by decide +kernel

theorem cover5 (A : Matrix.SpecialLinearGroup (Fin 5) (ZMod 2)) :
    ∃ P Q : Matrix.SpecialLinearGroup (Fin 5) (ZMod 2),
      A = P * slOfInv _ _ S5_mul S5_mul' * P⁻¹ * (Q * (slOfInv _ _ S5_mul S5_mul') ^ (-1 : ℤ) * Q⁻¹) :=
  cover_generic_neg (by norm_num) _ _ S5_mul S5_mul' sound_neg A

end CFSG.LeanEval.Ore.ExcResidue.Q2Cover5
