module

public import LeanEval.Ore.Sporadic.B3B.NineVec
public import LeanEval.Ore.Sporadic.B3B.NineRed

/-!
# 9-layer: elements of `Mod` from digit lists
-/

public section

namespace CFSG.LeanEval.Ore.B3B

open scoped Matrix

/-- the element `(r, A)` of `Mod` -/
@[expose] def modOf (r : Vl) (A : S) : Mod := ⟨toVec r, A⟩

theorem act_toVec {AD : Dg} {A : S} (hA : RepS AD A) {v : Vl} (hv : WFv v) :
    act A (toVec v) = toVec (mv AD v) := by
  rw [(mv_sound hA.1 hv).2, hA.2]; rfl

theorem mul_modOf {AD : Dg} {A : S} (hA : RepS AD A) {r r' : Vl} (hr : WFv r) (hr' : WFv r') (A' : S) :
    modOf r A * modOf r' A' = modOf (vadd r (mv AD r')) (A * A') := by
  apply Mod.ext'
  · show toVec r + act A (toVec r') = toVec (vadd r (mv AD r'))
    rw [act_toVec hA hr', (vadd_sound hr (mv_sound hA.1 hr').1).2]
  · rfl

theorem modOf_eq {r r' : Vl} {A A' : S} (h1 : r = r') (h2 : A = A') : modOf r A = modOf r' A' := by
  rw [h1, h2]

theorem RepS_conj_eq {J M j0 : Dg} {m jb : S} (hJ : WF J) (hM : RepS M m) (hj : RepS j0 jb)
    (h : mulD M (packRows j0) = mulD J (packRows M)) : RepS J (m * jb * m⁻¹) := by
  refine ⟨hJ, ?_⟩
  have h1 := (mulD_sound hM.1 hj.1).2
  have h2 := (mulD_sound hJ hM.1).2
  rw [h] at h1
  rw [h2] at h1
  have h3 : toMat J = toMat J * toMat M * ((m⁻¹ : S) : GL (Fin 8) (ZMod 3)).1 := by
    rw [hM.2]
    have : ((m : GL (Fin 8) (ZMod 3)) : Mat8) * ((m⁻¹ : S) : GL (Fin 8) (ZMod 3)).1 = 1 := by
      simp
    rw [Matrix.mul_assoc, this, Matrix.mul_one]
  rw [h3, h1, hM.2, hj.2]
  simp [mul_assoc]

end CFSG.LeanEval.Ore.B3B
