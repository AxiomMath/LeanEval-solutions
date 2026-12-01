module

public import LeanEval.Ore.Sporadic.CertKitFast.Chain
public import LeanEval.Ore.Sporadic.CertKitFast.Decomp

/-!
# O'Nan, class certificate of `L3(7):2`: class data from a CertKitFast certificate

`ore_of_certs` additionally asks every representative to be a commutator, which is false in the
non-perfect group `L3(7):2`.  Here a representative is given by a word `W k` in the generators
(letters `0,1,2,3` = `A, B, A⁻¹, B⁻¹`) instead; `class_data` is the resulting statement.
-/

public section

namespace CFSG.LeanEval.Ore.CertKitFast

open Equiv CFSG.LeanEval.Ore.Sporadic

variable {D : CertData} {Gp : Subgroup (P D.n)} {A B : P D.n}

/-- the word `W` evaluated in any group, letters `0,1,2,3 = a, b, a⁻¹, b⁻¹` -/
@[expose] def evalG {M : Type*} [Group M] (a b : M) (W : List ℕ) : M :=
  (W.map fun l => if l = 0 then a else if l = 1 then b else if l = 2 then a⁻¹ else b⁻¹).prod

@[expose] def CertData.code (D : CertData) (l : ℕ) : ℕ :=
  if l = 0 then D.CA else if l = 1 then D.CB else if l = 2 then D.CAi else D.CBi

@[expose] def CertData.evalCode (D : CertData) (W : List ℕ) : ℕ :=
  (W.map D.code).foldr D.E.mc D.E.idC

theorem evalCode_pr (F : GenFacts D Gp A B) (W : List ℕ) :
    D.E.PR (D.evalCode W) (evalG A B W) := by
  induction W with
  | nil => exact D.E.idC_pr
  | cons l W ih =>
    unfold CertData.evalCode evalG at *
    simp only [List.map_cons, List.foldr_cons, List.prod_cons]
    refine D.E.mc_pr ?_ ih
    unfold CertData.code
    split_ifs
    · exact F.hA
    · exact F.hB
    · exact F.hAi
    · exact F.hBi

theorem evalG_mem (F : GenFacts D Gp A B) (W : List ℕ) : evalG A B W ∈ Gp := by
  induction W with
  | nil => exact Gp.one_mem
  | cons l W ih =>
    unfold evalG at *
    simp only [List.map_cons, List.prod_cons]
    refine Gp.mul_mem ?_ ih
    have hA : A ∈ Gp := by rw [F.closure]; exact Subgroup.subset_closure (by simp)
    have hB : B ∈ Gp := by rw [F.closure]; exact Subgroup.subset_closure (by simp)
    split_ifs
    · exact hA
    · exact hB
    · exact Gp.inv_mem hA
    · exact Gp.inv_mem hB

/-- representative check without the commutator clause -/
@[expose] def CertData.repOK' (D : CertData) (W : List (List ℕ)) (k : ℕ) : Bool :=
  let c := D.repC k
  (D.PWlit.getD k [] == powL D.E c D.pw D.E.idC) &&
    ((List.range D.n).any fun y => D.E.dg c y != y) &&
    decide (D.ordL.getD k 1 ≤ D.pw) && decide (2 ≤ D.pw) && (D.evalCode (W.getD k []) == c)

theorem rep_spec' (F : GenFacts D Gp A B) (W : List (List ℕ))
    (hrep : (List.range D.K).all (D.repOK' W) = true) (k : ℕ) (hk : k < D.K) :
    D.E.PR (D.repC k) (evalG A B (W.getD k [])) ∧
      (∀ e < D.pw, D.E.PR ((D.PWlit.getD k []).getD e 0) (evalG A B (W.getD k []) ^ e)) ∧
      evalG A B (W.getD k []) ≠ 1 ∧ D.ordL.getD k 1 ≤ D.pw := by
  have h := (List.all_eq_true.1 hrep) k (List.mem_range.2 hk)
  unfold CertData.repOK' at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq,
    List.any_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hpw, ⟨y0, hy0, hne⟩⟩, hord⟩, -⟩, hev⟩ := h
  have hpr : D.E.PR (D.repC k) (evalG A B (W.getD k [])) := by
    rw [← hev]; exact evalCode_pr F _
  refine ⟨hpr, ?_, ?_, hord⟩
  · intro e he
    have := powL_spec hpr D.pw 0 D.E.idC (by rw [pow_zero]; exact D.E.idC_pr) e he
    rw [zero_add] at this
    rw [hpw]; exact this
  · intro h1
    rw [h1] at hpr
    have := D.E.dg_pr hpr (show y0 < D.n by simpa using hy0)
    rw [app_one] at this
    exact hne (by rw [this])

end CFSG.LeanEval.Ore.CertKitFast
