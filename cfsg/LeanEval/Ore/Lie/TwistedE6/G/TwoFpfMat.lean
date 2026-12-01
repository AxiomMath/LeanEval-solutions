module

public import LeanEval.Ore.Lie.TwistedE6.G.TwoFpfF4
public import CFSG.LieType.Steinberg.TwistedE6.CertInputs

/-!
# Letter matrices over `F₄` (T2-F): the root operators of `V₂₇` and the twisted root elements
-/

public section

namespace CFSG.LeanEval.Ore.TwoFpf

open CFSG.LieType.Steinberg.Minuscule CFSG.LieType.Steinberg.TwistedE6

abbrev Mat := Matrix (Fin e6Data.d) (Fin e6Data.d) F4

/-- the `0/1` pattern of the `j`-th root operator (signs vanish in characteristic 2) -/
@[expose] def emat (j : ℕ) : Mat := fun b a =>
  if 2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = b then 1 else 0

/-- the twisted root element for the letter `(j, c)`: `1 + c E_j` if `ρ j = j`, else
`(1 + c E_j)(1 + c² E_{ρ j})` -/
@[expose] def lmat (l : ℕ × F4) : Mat :=
  if rhoIdx l.1 = l.1 then 1 + l.2 • emat l.1
  else (1 + l.2 • emat l.1) * (1 + (l.2 * l.2) • emat (rhoIdx l.1))

@[expose] def wmat (w : List (ℕ × F4)) : Mat := (w.map lmat).prod

@[expose] def fWord : List (ℕ × F4) := [(1, .o), (10, .w), (23, .o), (30, .o)]

/-- `M * (1 + c • E_j)` computed sparsely (the kernel evaluates this ~100× faster than `*`) -/
@[expose] def mulE1 (M : Mat) (j : ℕ) (c : F4) : Mat := fun b a =>
  M b a + c * (if h : 2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 < e6Data.d then
    M b ⟨dig (e6Data.op j) a / 2 - 1, h.2⟩ else 0)

@[expose] def mulL (M : Mat) (l : ℕ × F4) : Mat :=
  if rhoIdx l.1 = l.1 then mulE1 M l.1 l.2
  else mulE1 (mulE1 M l.1 l.2) (rhoIdx l.1) (l.2 * l.2)

/-- the sparse evaluation of `wmat` -/
@[expose] def wmatS (w : List (ℕ × F4)) : Mat := w.foldl mulL 1

theorem mulE1_eq (M : Mat) (j : ℕ) (c : F4) : mulE1 M j c = M * (1 + c • emat j) := by
  ext b a
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply]
  unfold mulE1
  congr 2
  symm
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨dig (e6Data.op j) a / 2 - 1, h.2⟩ : Fin e6Data.d)]
    · simp [emat, h.1]
    · intro k _ hk
      have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (k : ℕ)) := fun hh =>
        hk (Fin.ext hh.2.symm)
      simp [emat, this]
    · simp
  · refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ (2 ≤ dig (e6Data.op j) a ∧ dig (e6Data.op j) a / 2 - 1 = (k : ℕ)) := fun hh =>
      h ⟨hh.1, hh.2 ▸ k.2⟩
    simp [emat, this]

theorem mulL_eq (M : Mat) (l : ℕ × F4) : mulL M l = M * lmat l := by
  unfold mulL lmat
  split_ifs
  · exact mulE1_eq _ _ _
  · rw [mulE1_eq, mulE1_eq, Matrix.mul_assoc]

theorem foldl_mulL (w : List (ℕ × F4)) (N : Mat) : w.foldl mulL N = N * wmat w := by
  induction w generalizing N with
  | nil => simp [wmat]
  | cons l w ih => rw [List.foldl_cons, ih, mulL_eq]; simp [wmat, Matrix.mul_assoc]

theorem wmatS_eq (w : List (ℕ × F4)) : wmatS w = wmat w := by
  rw [wmatS, foldl_mulL, Matrix.one_mul]

set_option maxRecDepth 100000 in
theorem f17 : wmat fWord ^ 17 = 1 := by
  rw [← wmatS_eq]
  decide +kernel

end CFSG.LeanEval.Ore.TwoFpf
