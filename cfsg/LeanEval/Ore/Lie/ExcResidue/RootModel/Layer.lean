module

public import LeanEval.Ore.Lie.ExcResidue.RootModel.Core

/-!
# The layer certificate (certified executable model, WP3)

`LayerData` is the literal data of one graded layer: the root codes, the tables of the
`pinnedE α`, the probe pairs `(b, b')`, the probe matrix `P` and a left inverse.
-/

public section

namespace CFSG.LeanEval.Ore.ExcResidue.RM

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LeanEval.Ore.ExcSmall

/-- Tabulated data for one layer of the root-model computation: encoded basis codes, tables `ET`, probe pairs, and permutation / inverse-permutation index lists. -/
structure LayerData where
  codes : List ℕ
  ET : List Tbl
  probes : List (ℕ × ℕ)
  P : List (List ℕ)
  inv : List (List ℕ)

namespace LayerData

variable (τ : Tag) (p : ℕ) (D : LayerData)

@[expose] def n : ℕ := D.codes.length

@[expose] def alpha (i : ℕ) : Fin τ.rank → ℤ := decodeVec (τ := τ) (D.codes.getD i 0)

@[expose] def Pm : Matrix (Fin D.n) (Fin D.n) (ZMod p) :=
  Matrix.of fun j i => (((D.P.getD j []).getD i 0 : ℕ) : ZMod p)

@[expose] def Lm : Matrix (Fin D.n) (Fin D.n) (ZMod p) :=
  Matrix.of fun j i => (((D.inv.getD j []).getD i 0 : ℕ) : ZMod p)

@[expose] def sumN (f : ℕ → ZMod p) : ℕ → ZMod p
  | 0 => 0
  | m + 1 => sumN f m + f m

theorem sumN_eq (f : ℕ → ZMod p) (m : ℕ) : sumN p f m = ∑ k ∈ Finset.range m, f k := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sumN, ih, Finset.sum_range_succ]

/-- `Linv * P = 1`. -/
@[expose] def invOK : Bool :=
  (List.range D.n).all fun i => (List.range D.n).all fun k =>
    decide (sumN p (fun j => (((D.inv.getD i []).getD j 0 : ℕ) : ZMod p) *
      (((D.P.getD j []).getD k 0 : ℕ) : ZMod p)) D.n = if i = k then 1 else 0)

theorem invOK_spec (h : D.invOK p = true) : D.Lm p * D.Pm p = 1 := by
  simp only [invOK, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have := h i i.2 k k.2
  rw [sumN_eq, ← Fin.sum_univ_eq_sum_range (fun j => (((D.inv.getD i []).getD j 0 : ℕ) : ZMod p) *
      (((D.P.getD j []).getD k 0 : ℕ) : ZMod p)) D.n] at this
  simp only [Lm, Pm, Matrix.of_apply]
  rw [this]
  simp [Fin.ext_iff]

/-- The probe row/column of the probe `j`. -/
@[expose] def probe (j : ℕ) : ℕ × ℕ := D.probes.getD j (0, 0)

@[expose] def probesOK : Bool :=
  (List.range D.n).all fun j => decide ((D.probe j).1 < NL τ) && decide ((D.probe j).2 < NL τ)

/-- The probe entries computed from the tables agree with `P`. -/
@[expose] def entryOK (Ct : Tbl) : Bool :=
  (List.range D.n).all fun j => (List.range D.n).all fun i =>
    decide (coef (D.probe j).2 (entryV Ct (D.ET.getD i []) (D.probe j).1) =
      (((D.P.getD j []).getD i 0 : ℕ) : ZMod p))

end LayerData

end CFSG.LeanEval.Ore.ExcResidue.RM
