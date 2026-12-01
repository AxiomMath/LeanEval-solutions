module

public import LeanEval.Ore.Lie.TwistedE6.G.ThreeFpfF9
public import CFSG.LieType.Steinberg.TwistedE6.CertInputs

/-!
# Letter matrices over `F₉` (T3-F): the root operators of `V₂₇` and the twisted root elements
-/

public section

namespace CFSG.LeanEval.Ore.ThreeFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6 CFSG.LeanEval.Ore.ThreeFpf.F9

abbrev Mat := Matrix (Fin e6Data.d) (Fin e6Data.d) F9

/-- the sign of the `a`-th column entry of the `j`-th root operator -/
@[expose] def esg (j a : ℕ) : F9 := if dig (e6Data.op j) a % 2 = 1 then -1 else 1

/-- the (signed) pattern of the `j`-th root operator -/
@[expose] def emat (j : ℕ) : Mat := fun b a =>
  if 2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = b then esg j a else 0

/-- the twist sign of the `j`-th root -/
@[expose] def epsF (j : ℕ) : F9 := if epsBit j then -1 else 1

/-- the cube (Frobenius) -/
@[expose] def cube (c : F9) : F9 := c * c * c

/-- the twisted root element for the letter `(j, c)`: `1 + c E_j` if `ρ j = j`, else
`(1 + c E_j)(1 + ε_j c³ E_{ρ j})` -/
@[expose] def lmat (l : ℕ × F9) : Mat :=
  if rhoIdx l.1 = l.1 then 1 + l.2 • emat l.1
  else (1 + l.2 • emat l.1) * (1 + (epsF l.1 * cube l.2) • emat (rhoIdx l.1))

@[expose] def wmat (w : List (ℕ × F9)) : Mat := (w.map lmat).prod

/-- `M * (1 + c • E_j)` computed sparsely (the kernel evaluates this much faster than `*`) -/
@[expose] def mulE1 (M : Mat) (j : ℕ) (c : F9) : Mat := fun b a =>
  M b a + c * (if h : 2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 < e6Data.d then
    esg j a * M b ⟨dig (e6Data.op j) a / 2 - 1, h.2⟩ else 0)

@[expose] def mulL (M : Mat) (l : ℕ × F9) : Mat :=
  if rhoIdx l.1 = l.1 then mulE1 M l.1 l.2
  else mulE1 (mulE1 M l.1 l.2) (rhoIdx l.1) (epsF l.1 * cube l.2)

/-- the sparse evaluation of `wmat` -/
@[expose] def wmatS (w : List (ℕ × F9)) : Mat := w.foldl mulL 1

theorem mulE1_eq (M : Mat) (j : ℕ) (c : F9) : mulE1 M j c = M * (1 + c • emat j) := by
  refine Matrix.ext fun b a => ?_
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply]
  unfold mulE1
  refine congrArg (fun t => M b a + c * t) ?_
  symm
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨dig (e6Data.op j) a / 2 - 1, h.2⟩ : Fin e6Data.d)]
    · simp [emat, h.1, mul_comm]
    · intro k _ hk
      have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (k : ℕ)) := fun hh =>
        hk (Fin.ext hh.2.symm)
      simp [emat, this]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (k : ℕ)) := fun hh =>
      h ⟨hh.1, hh.2 ▸ k.2⟩
    simp [emat, this]

theorem mulL_eq (M : Mat) (l : ℕ × F9) : mulL M l = M * lmat l := by
  unfold mulL lmat
  split_ifs
  · exact mulE1_eq _ _ _
  · rw [mulE1_eq, mulE1_eq, Matrix.mul_assoc]

theorem foldl_mulL (w : List (ℕ × F9)) (N : Mat) : w.foldl mulL N = N * wmat w := by
  induction w generalizing N with
  | nil => simp [wmat]
  | cons l w ih => rw [List.foldl_cons, ih, mulL_eq]; simp [wmat, Matrix.mul_assoc]

theorem wmatS_eq (w : List (ℕ × F9)) : wmatS w = wmat w := by
  rw [wmatS, foldl_mulL, Matrix.one_mul]

/-- the inverse word: reversed, with negated parameters -/
@[expose] def wneg (w : List (ℕ × F9)) : List (ℕ × F9) := w.reverse.map fun l => (l.1, -l.2)

/-! ### list-based evaluation (shares sub-computations in the kernel) -/

/-- one row of `M * (1 + c E_j)` from the row of `M` -/
@[expose] def rowStep (j : ℕ) (c : F9) (r : List F9) : List F9 :=
  (List.range 27).map fun a => r.getD a 0 + c *
    (if 2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 < 27 then
      esg j a * r.getD (dig (e6Data.op j) a / 2 - 1) 0 else 0)

@[expose] def mulLL (L : List (List F9)) (l : ℕ × F9) : List (List F9) :=
  if rhoIdx l.1 = l.1 then L.map (rowStep l.1 l.2)
  else (L.map (rowStep l.1 l.2)).map (rowStep (rhoIdx l.1) (epsF l.1 * cube l.2))

@[expose] def idL : List (List F9) :=
  (List.range 27).map fun b => (List.range 27).map fun a => if a = b then 1 else 0

@[expose] def wmatL (w : List (ℕ × F9)) : List (List F9) := w.foldl mulLL idL

/-- the matrix of a list of rows -/
@[expose] def toMat (L : List (List F9)) : Mat := fun b a => (L.getD b []).getD a 0

theorem rowStep_length (j : ℕ) (c : F9) (r : List F9) : (rowStep j c r).length = 27 := by
  simp [rowStep]

theorem toMat_map (L : List (List F9)) (hL : L.length = 27) (j : ℕ) (c : F9) :
    toMat (L.map (rowStep j c)) = mulE1 (toMat L) j c := by
  refine Matrix.ext fun b a => ?_
  have hb : (b : ℕ) < L.length := by rw [hL]; exact b.2
  have ha : (a : ℕ) < 27 := a.2
  have e1 : (L.map (rowStep j c)).getD b [] = rowStep j c (L.getD b []) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hb), List.getD_eq_getElem _ _ hb]
    simp
  simp only [toMat, mulE1, e1, rowStep]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact ha), List.getElem_map, List.getElem_range]
  rfl

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) (n i : ℕ) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

theorem toMat_idL : toMat idL = 1 := by
  refine Matrix.ext fun b a => ?_
  have hb : (b : ℕ) < 27 := b.2
  have ha : (a : ℕ) < 27 := a.2
  simp only [toMat, idL]
  rw [getD_map_range _ _ 27 b hb, getD_map_range _ _ 27 a ha]
  by_cases h : (a : ℕ) = b
  · have : a = b := Fin.ext h
    subst this; simp
  · have : a ≠ b := fun h' => h (by rw [h'])
    simp only [h, if_false]
    exact (Matrix.one_apply_ne (Ne.symm this)).symm

theorem mulLL_length (L : List (List F9)) (hL : L.length = 27) (l : ℕ × F9) :
    (mulLL L l).length = 27 := by
  unfold mulLL; split_ifs <;> simp [hL]

theorem toMat_mulLL (L : List (List F9)) (hL : L.length = 27) (l : ℕ × F9) :
    toMat (mulLL L l) = mulL (toMat L) l := by
  unfold mulLL mulL
  split_ifs
  · exact toMat_map L hL _ _
  · rw [toMat_map _ (by simp [hL]), toMat_map L hL]

theorem wmatL_length : ∀ (w : List (ℕ × F9)) (L : List (List F9)), L.length = 27 →
    (w.foldl mulLL L).length = 27
  | [], L, h => h
  | l :: w, L, h => wmatL_length w _ (mulLL_length L h l)

theorem toMat_foldl : ∀ (w : List (ℕ × F9)) (L : List (List F9)), L.length = 27 →
    toMat (w.foldl mulLL L) = w.foldl mulL (toMat L)
  | [], L, h => rfl
  | l :: w, L, h => by
    rw [List.foldl_cons, List.foldl_cons, toMat_foldl w _ (mulLL_length L h l), toMat_mulLL L h l]

theorem idL_length : idL.length = 27 := by simp [idL]

theorem toMat_wmatL (w : List (ℕ × F9)) : toMat (wmatL w) = wmatS w := by
  rw [wmatL, wmatS, toMat_foldl w _ idL_length, toMat_idL]

end CFSG.LeanEval.Ore.ThreeFpf
