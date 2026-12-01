module

public import LeanEval.Ore.Sporadic.MLoc.X25.CertFast
public import LeanEval.Ore.Sporadic.MLoc.X25.CertGen
public import LeanEval.Ore.Sporadic.MLoc.X25.CertData

/-!
# X25, Step C: the checkers
-/

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.LeanEval.Ore.M.C5B

namespace X25

open scoped Matrix

/-- the point `x e_a + y e_b` -/
@[expose] def pv (a b x y k : ℕ) : ℕ := if k = a then x else if k = b then y else 0

/-- either `q v = 0` or some candidate `K` kills `v` -/
@[expose] def fcov (Q : List (List ℕ))
    (cs : List (List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ)))
    (a0 a1 a2 a3 a4 a5 : ℕ) : Bool :=
  qfast Q a0 a1 a2 a3 a4 a5 == 0 || cs.any fun c => kills c.2.2.1 a0 a1 a2 a3 a4 a5

/-- the covering check over the 25 points of the complement `⟨e_a, e_b⟩` -/
@[expose] def covOK (Q : List (List ℕ))
    (cs : List (List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ))) (a b : ℕ) : Bool :=
  (List.range 25).all fun n =>
    fcov Q cs (pv a b (n % 5) (n / 5) 0) (pv a b (n % 5) (n / 5) 1) (pv a b (n % 5) (n / 5) 2)
      (pv a b (n % 5) (n / 5) 3) (pv a b (n % 5) (n / 5) 4) (pv a b (n % 5) (n / 5) 5)

theorem covOK_sound {Q : List (List ℕ)} {cs : List (List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ))}
    {a b : ℕ} (h : covOK Q cs a b = true) {x y : ℕ} (hx : x < 5) (hy : y < 5) :
    qf (Mz Q) (zv [pv a b x y 0, pv a b x y 1, pv a b x y 2, pv a b x y 3, pv a b x y 4, pv a b x y 5]) = 0 ∨
      ∃ c ∈ cs, Matrix.vecMul
        (zv [pv a b x y 0, pv a b x y 1, pv a b x y 2, pv a b x y 3, pv a b x y 4, pv a b x y 5])
        (Mz c.2.2.1) = 0 := by
  simp only [covOK, List.all_eq_true, List.mem_range] at h
  have := h (x + 5 * y) (by omega)
  have e1 : (x + 5 * y) % 5 = x := by omega
  have e2 : (x + 5 * y) / 5 = y := by omega
  simp only [fcov, e1, e2, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at this
  rcases this with h1 | ⟨c, hc, h2⟩
  · exact Or.inl (qfast_sound h1)
  · exact Or.inr ⟨c, hc, kills_sound h2⟩

/-- the data conditions for one `A`, with `Q0, E0, D0` the data matrices, `(a,b)` the complement -/
@[expose] def goodAux (A Q0 E0 D0 : List (List ℕ)) (a b : ℕ)
    (cs : List (List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ))) : Prop :=
  Mz Q0 = Qmat (Mz A) ∧
  (Qmat (Mz A) + (Qmat (Mz A))ᵀ) * ((Mz A ^ 4 - 1 : Matrix (Fin 6) (Fin 6) (ZMod 5)))ᵀ = 0 ∧
  ((Mz A ^ 4 - 1 : Matrix (Fin 6) (Fin 6) (ZMod 5)) * Qmat (Mz A) * (Mz A ^ 4 - 1)ᵀ +
    ((Mz A ^ 4 - 1 : Matrix (Fin 6) (Fin 6) (ZMod 5)) * Qmat (Mz A) * (Mz A ^ 4 - 1)ᵀ)ᵀ = 0) ∧
  (1 : Matrix (Fin 6) (Fin 6) (ZMod 5)) = Mz E0 + Mz D0 * (Mz A ^ 4 - 1) ∧
  a < 6 ∧ b < 6 ∧ a ≠ b ∧
  (∀ k : Fin 6, (k : ℕ) ≠ a → (k : ℕ) ≠ b → ∀ j, Mz E0 j k = 0) ∧
  (∀ c ∈ cs, (∀ s ∈ c.1, s < 4) ∧
    mmul (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) = idM ∧
    wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1 ≠ idM ∧
    mmul (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) A = mmul A (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) ∧
    Mz c.2.2.1 = (Mz (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) - 1) +
      Mz c.2.1 * (Mz A ^ 4 - 1) * (Mz (wordMat T2.MA0 T2.MAi0 T2.MB0 T2.MBi0 c.1) - 1) ∧
    Mz c.2.2.2 = Mz E0 * Mz c.2.1 - Mz D0)

instance (A Q0 E0 D0 : List (List ℕ)) (a b : ℕ)
    (cs : List (List ℕ × List (List ℕ) × List (List ℕ) × List (List ℕ))) :
    Decidable (goodAux A Q0 E0 D0 a b cs) := by
  unfold goodAux; infer_instance

theorem cov_all : ∀ i < 25, 0 < i → covOK (CD.QL.getD i []) (CD.Cands.getD i [])
    (CD.ABL.getD i (0, 0)).1 (CD.ABL.getD i (0, 0)).2 = true := by
  decide +kernel

theorem sum_all : ∀ i < 25, 0 < i → ∑ n ∈ Finset.range 5, Mz (T5.Lat5 i) ^ n = 0 := by
  decide +kernel

end X25

end CFSG.LeanEval.Ore.M.C5B
