module

public import LeanEval.Ore.Sporadic.B3B.H5L4a
public import LeanEval.Ore.Sporadic.B3B.NineSyl3

/-!
# H5a: L2 — the real cube of an element of `C` whose model image has order dividing `3`
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

theorem rep1_eq : rep1 = rep0⁻¹ := by
  have h : mulD repD1 (packRows repD0) = idD := by decide +kernel
  have h1 := RepS_mul rep1_rep rep0_rep
  rw [h] at h1
  have : rep1 * rep0 = 1 := RepS_unique h1 RepS_one
  exact eq_inv_of_mul_eq_one_left this

variable {G : Type*} [Group G] [Finite G]

/-- the three cube words -/
structure CubeData (D : ConjData G) where
  s0 : G
  s2 : G
  s3 : G
  s0_acts : D.Acts s0 ⟨0, rep0⟩
  s2_acts : D.Acts s2 ⟨0, rep2⟩
  s3_acts : D.Acts s3 ⟨0, rep3⟩
  s0_cube : s0 ^ 3 = 1
  s2_cube : s2 ^ 3 = 1
  s3_cube : s3 ^ 3 = 1

namespace CubeData

variable {D : ConjData G} (C : CubeData D)

/-- the lifts of the four representatives -/
@[expose] def scw : Fin 4 → G := ![C.s0, C.s0⁻¹, C.s2, C.s3]

theorem scw_acts (i : Fin 4) : D.Acts (C.scw i) ⟨0, repsSn i.val⟩ := by
  fin_cases i
  · exact C.s0_acts
  · have := ConjData.Acts.inv C.s0_acts
    have h2 : (⟨0, repsSn 1⟩ : Mod) = (⟨0, rep0⟩ : Mod)⁻¹ := by
      apply Mod.ext'
      · simp [Mod.inv_def, act_zero]
      · show rep1 = rep0⁻¹
        exact rep1_eq
    show D.Acts C.s0⁻¹ ⟨0, repsSn 1⟩
    rw [h2]; exact this
  · exact C.s2_acts
  · exact C.s3_acts

theorem scw_cube (i : Fin 4) : (C.scw i) ^ 3 = 1 := by
  fin_cases i
  · exact C.s0_cube
  · show C.s0⁻¹ ^ 3 = 1
    rw [inv_pow, C.s0_cube, inv_one]
  · exact C.s2_cube
  · exact C.s3_cube

end CubeData

end CFSG.LeanEval.Ore.B3B
