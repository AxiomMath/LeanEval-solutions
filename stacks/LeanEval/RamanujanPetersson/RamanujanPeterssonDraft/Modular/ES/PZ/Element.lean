module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Identities
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.Fold

set_option maxSynthPendingDepth 3

/-!
# The element `T̃_n` and its support
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- finiteness of the support at fixed determinant (Lemma 5(a)). -/
theorem pzFun_support_finite (n : ℕ) (hn : 1 ≤ n) :
    (Function.support fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0).Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-(n : ℤ)) n).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset ?_
  intro (M : Mat2) hM
  have hM' : (if M.det = (n : ℤ) then pzFun M else 0) ≠ 0 := hM
  rw [Ne, ite_eq_right_iff, not_forall] at hM'
  obtain ⟨hd, hne⟩ := hM'
  intro i _ j _
  have := pzFun_bound hn hd hne i j
  rw [abs_le] at this
  exact this

/-- The Popa–Zagier element `T̃_n`: the part of `T₁ - T₂ - T₃ - T₄` of determinant `n`. -/
def pzElem (n : ℕ) (hn : 1 ≤ n) : HeckeAlg :=
  MonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0)
      (pzFun_support_finite n hn))

theorem coeff_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    (pzElem n hn).coeff M = if M.det = (n : ℤ) then pzFun M else 0 := by
  simp [pzElem, Finsupp.ofSupportFinite_coe]

theorem pzElem_supported (n : ℕ) (hn : 1 ≤ n) : SupportedDet n (pzElem n hn) := by
  intro M hM
  rw [Finsupp.mem_support_iff, coeff_pzElem] at hM
  by_contra h
  exact hM (if_neg h)

theorem hcFun_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    hcFun (pzElem n hn) M = if M.det = (n : ℤ) then pzHat pzFun M else 0 := by
  have hdet : (-M).det = M.det := by simp [Matrix.det_neg]
  simp only [hcFun, pzHat, coeff_pzElem, hdet]
  split_ifs <;> simp

end RamanujanPetersson
