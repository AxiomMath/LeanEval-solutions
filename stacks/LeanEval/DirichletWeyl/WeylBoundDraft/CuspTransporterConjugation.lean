module
public import LeanEval.DirichletWeyl.WeylBoundDraft.CuspTransporterMatrix

set_option maxSynthPendingDepth 3

noncomputable section
@[expose] public section
namespace DirichletWeylBound.CuspTransporterConjugation
open Matrix Complex UpperHalfPlane
open scoped MatrixGroups

@[expose] def entrySum (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem entrySum_nonneg (M : Matrix (Fin 2) (Fin 2) ℝ) : 0 ≤ entrySum M := by
  unfold entrySum
  positivity

theorem abs_entry_le (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : |M i j| ≤ entrySum M := by
  apply (Finset.single_le_sum (fun k _ => abs_nonneg (M i k)) (Finset.mem_univ j)).trans
  exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun l _ => abs_nonneg (M k l))) (Finset.mem_univ i)

theorem mul_entry_le (M N : Matrix (Fin 2) (Fin 2) ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hM : ∀ i j, |M i j| ≤ A) (hN : ∀ i j, |N i j| ≤ B) (i j : Fin 2) :
    |(M*N) i j| ≤ 2*A*B := by
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ ≤ |M i 0| * |N 0 j|+|M i 1| * |N 1 j| := by simpa only [abs_mul] using abs_add_le (M i 0*N 0 j) (M i 1*N 1 j)
    _ ≤ A*B+A*B := add_le_add (mul_le_mul (hM i 0) (hN 0 j) (abs_nonneg _) hA)
      (mul_le_mul (hM i 1) (hN 1 j) (abs_nonneg _) hA)
    _ = _ := by ring

@[expose] def conjugationConstant (S : GL (Fin 2) ℝ) : ℝ :=
  48*(entrySum (S:Matrix (Fin 2) (Fin 2) ℝ)+1)*(entrySum ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)+1)

theorem conjugationConstant_pos (S : GL (Fin 2) ℝ) : 0 < conjugationConstant S := by
  unfold conjugationConstant
  have h := entrySum_nonneg (S:Matrix (Fin 2) (Fin 2) ℝ)
  have h' := entrySum_nonneg ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)
  positivity

/-- A fixed genuine chart changes only the constant in the entry bound. -/
theorem entries_le {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (S g : GL (Fin 2) ℝ) (hg : g.det = 1) (z w : UpperHalfPlane)
    (hz : z.re ∈ Set.Icc (0:ℝ) 1 ∧ z.im ∈ Set.Icc a (2*a))
    (hw : w.re ∈ Set.Icc (0:ℝ) 1 ∧ w.im ∈ Set.Icc a (2*a))
    (hgw : g • (S • z) = S • w) : ∀ i j : Fin 2, |g i j| ≤ conjugationConstant S/a := by
  let h : GL (Fin 2) ℝ := S⁻¹*g*S
  have hh : h.det = 1 := by dsimp [h];simp [map_mul,map_inv,hg]
  have he : h • z = w := by
    have h' := congrArg (fun t : UpperHalfPlane => S⁻¹ • t) hgw
    simpa [h,mul_smul] using h'
  have hb := CuspTransporterMatrix.entries_le ha ha1 h hh z w hz hw he
  let A := entrySum (S:Matrix (Fin 2) (Fin 2) ℝ)+1
  let B := entrySum ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)+1
  have hA : 0 ≤ A := by dsimp [A];linarith [entrySum_nonneg (S:Matrix (Fin 2) (Fin 2) ℝ)]
  have hB : 0 ≤ B := by dsimp [B];linarith [entrySum_nonneg ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ)]
  have hs (i j : Fin 2) : |S i j| ≤ A := (abs_entry_le _ i j).trans (by dsimp [A];linarith)
  have hv (i j : Fin 2) : |S⁻¹ i j| ≤ B := (abs_entry_le _ i j).trans (by dsimp [B];linarith)
  have hleft := mul_entry_le (S:Matrix (Fin 2) (Fin 2) ℝ) (h:Matrix (Fin 2) (Fin 2) ℝ) hA hs hb
  have hfull := mul_entry_le ((S:Matrix (Fin 2) (Fin 2) ℝ)*(h:Matrix (Fin 2) (Fin 2) ℝ))
    ((S⁻¹ : GL (Fin 2) ℝ):Matrix (Fin 2) (Fin 2) ℝ) (by positivity : 0 ≤ 2*A*(12/a)) hleft hv
  have hid : S*h*S⁻¹=g := by dsimp [h];group
  intro i j
  have h' := hfull i j
  change |(S*h*S⁻¹) i j| ≤ _ at h'
  rw [hid] at h'
  convert h' using 1
  dsimp [A,B,conjugationConstant]
  ring

end DirichletWeylBound.CuspTransporterConjugation
