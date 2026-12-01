module

public import LeanEval.Ore.Lie.ExcResidue.E6ThreeData
public import LeanEval.Ore.Lie.ExcSmall.LeviPath
public import CFSG.ClassicalGroups.SpecialLinear.CyclicRootGroups
public import CFSG.LieType.Chevalley.RootCharacterConjugation
public import CFSG.LieType.Chevalley.GraphFixedD4TorusWords

/-!
# E6(3): the outer torus element `τ₁ = α₂^∨(-1)` acts on `π (SL₆)` as conjugation by `diag(1,1,1,-1,-1,-1)`
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue.E6Three

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall
  CFSG.LeanEval.Ore.ExcResidue CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

@[expose] def dE6 : Fin 6 → ZMod 3 := fun i => if i.val < 3 then 1 else -1

@[expose] def dM : Matrix (Fin 6) (Fin 6) (ZMod 3) := Matrix.diagonal dE6

theorem dM_mul_self : dM * dM = 1 := by
  unfold dM
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  unfold dE6
  split_ifs <;> decide

theorem det_dconj (X : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
    (dM * (X : Matrix (Fin 6) (Fin 6) (ZMod 3)) * dM).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, X.2, mul_one, ← Matrix.det_mul, dM_mul_self, Matrix.det_one]

/-- conjugation by `d = diag(1,1,1,-1,-1,-1)` on `SL₆(𝔽₃)` -/
@[expose] def dconj : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) where
  toFun X := ⟨dM * X * dM, det_dconj X⟩
  map_one' := by
    apply Subtype.ext
    simp [dM_mul_self]
  map_mul' X Y := by
    apply Subtype.ext
    show dM * ((X : Matrix (Fin 6) (Fin 6) (ZMod 3)) * Y) * dM =
      (dM * X * dM) * (dM * Y * dM)
    calc dM * ((X : Matrix (Fin 6) (Fin 6) (ZMod 3)) * Y) * dM
        = dM * X * 1 * Y * dM := by simp [Matrix.mul_assoc]
      _ = dM * X * (dM * dM) * Y * dM := by rw [dM_mul_self]
      _ = _ := by simp [Matrix.mul_assoc]

theorem dE6_sq (a : Fin 6) : dE6 a * dE6 a = 1 := by
  unfold dE6; split_ifs <;> decide

theorem dconj_transvection {i k : Fin 6} (hik : i ≠ k) (c : ZMod 3) :
    dconj (Matrix.SpecialLinearGroup.transvection hik c) =
      Matrix.SpecialLinearGroup.transvection hik (dE6 i * dE6 k * c) := by
  apply Subtype.ext
  show dM * (Matrix.transvection i k c) * dM = Matrix.transvection i k (dE6 i * dE6 k * c)
  ext a b
  simp only [dM, Matrix.transvection, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases hA : i = a ∧ k = b
  · obtain ⟨rfl, rfl⟩ := hA
    have : i ≠ k := hik
    simp only [this, hik, if_false, and_self, if_true, zero_add]
    ring
  · by_cases h2 : a = b
    · subst h2
      simp only [hA, if_false, if_true, add_zero]
      linear_combination dE6_sq a
    · simp [hA, h2]

/-- the character `α₂^∨(-1)` as a diagonal torus parameter -/
@[expose] def a1E6 : Fin Tag.E6.rank → (ZMod 3)ˣ := fun l => (-1 : (ZMod 3)ˣ) ^ Tag.E6.cartan ⟨1, by decide⟩ l

theorem rootChar_pathRoot : ∀ i k : Fin 6, i ≠ k →
    ((rootChar a1E6 (pathRoot nodeE6 i k) : (ZMod 3)ˣ) : ZMod 3) = dE6 i * dE6 k := by
  decide +kernel

/-- the outer torus element `α₂^∨(-1)` -/
@[expose] def tau1E6 : ModGL Tag.E6 (ZMod 3) := rootDiagUnit Tag.E6 a1E6

theorem tau1E6_conj {ε : Fin 6 → Fin 6 → ℤ}
    {π : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3) →* ModGL Tag.E6 (ZMod 3)}
    (hπ : PathHomSpec nodeE6 ε π) (X : Matrix.SpecialLinearGroup (Fin 6) (ZMod 3)) :
    tau1E6 * π X * tau1E6⁻¹ = π (dconj X) := by
  have hE : (MonoidHom.eqLocus ((MulAut.conj tau1E6).toMonoidHom.comp π) (π.comp dconj)) = ⊤ := by
    refine CFSG.ClassicalGroups.SpecialLinear.eq_top_of_forall_transvection_mem _ ?_
    intro i k hik c
    change tau1E6 * π _ * tau1E6⁻¹ = π (dconj _)
    rw [dconj_transvection hik, hπ.2 i k hik c, hπ.2 i k hik, tau1E6,
      rootDiagUnit_conj_pinnedX _ (pathRoot_isRoot isPath_E6 hik), rootChar_pathRoot i k hik]
    congr 1
    ring
  have := (Subgroup.eq_top_iff' _).1 hE X
  exact this

end CFSG.LeanEval.Ore.ExcResidue.E6Three
