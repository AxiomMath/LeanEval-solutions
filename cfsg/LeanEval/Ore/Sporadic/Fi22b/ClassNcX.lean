module

public import LeanEval.Ore.Sporadic.Fi22b.OuterMem

/-!
# Fi22:2: non-conjugacy in `fi22R` by two transporter searches

`x ~ x'` in `fi22R` iff some `h ∈ fi22P` has `h x = x' h`, or some `p ∈ fi22P` has
`p x = (U x' U) p`.  `noconjX` certifies the absence of a transporter for words `W, W2`;
`not_isConj_R` combines it with the word `U · W2 · U`.
-/

public section

namespace CFSG.LeanEval.Ore.Fi22S

open CFSG.Certificates CFSG.Monster.B.Fischer CFSG.KS CFSG.KS.Raw CFSG.KC.Enum
  CertificateChecks.KernelSpor CFSG.LeanEval.Ore.Sporadic

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] noncomputable def noconjX (W W2 : List ℕ) (ord cg cg2 : ℕ) (GP : List (ℕ × ℕ))
    (FX : List ((ℕ × ℕ) × List ℕ × List ℕ)) : Bool :=
  (repXC W == cg) && (repXC W2 == cg2) && (pwl2 cg cg2 (ord - 1) == GP) &&
  fxOK2 GP FX && ((cfg GP (FXof2 FX) cg cg2).sub 6 0 [] [] == 0)

theorem no_transporter_of_noconjX {W W2 : List ℕ} {ord cg cg2 : ℕ} {GP : List (ℕ × ℕ)}
    {FX : List ((ℕ × ℕ) × List ℕ × List ℕ)} (h : noconjX W W2 ord cg cg2 GP FX = true) :
    ¬ ∃ y ∈ fi22P, y * repXP W = repXP W2 * y := by
  unfold noconjX at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hr1, hr2⟩, hGP⟩, hfx⟩, h0⟩ := h
  have hp1 : PR cg (repXP W) := hr1 ▸ repXC_pr W
  have hp2 : PR cg2 (repXP W2) := hr2 ▸ repXC_pr W2
  subst hGP
  have S := setup_of2 hp1 hp2 (ord - 1) hfx
  exact no_transporter S h0

theorem foldl_xlt (W : List ℕ) (a : P) :
    W.foldl (fun acc k => acc * xlt k) a = a * (W.map xlt).prod := by
  induction W generalizing a with
  | nil => simp
  | cons k W ih => simp [List.foldl_cons, ih, mul_assoc]

theorem repXP_append (W W' : List ℕ) : repXP (W ++ W') = repXP W * repXP W' := by
  unfold repXP
  rw [List.foldl_append, foldl_xlt W' _, foldl_xlt W' 1, foldl_xlt W 1]
  simp [mul_assoc]

theorem repXP_zero : repXP [0] = fi22U := by
  have h : xlt 0 = fi22U := if_pos rfl
  show 1 * xlt 0 = fi22U
  rw [h, one_mul]

theorem not_isConj_R {W W2 : List ℕ} {ord cg cg2 ord' cg' cg2' : ℕ} {GP GP' : List (ℕ × ℕ)}
    {FX FX' : List ((ℕ × ℕ) × List ℕ × List ℕ)}
    (h1 : noconjX W W2 ord cg cg2 GP FX = true)
    (h2 : noconjX W ([0] ++ W2 ++ [0]) ord' cg' cg2' GP' FX' = true) :
    ¬ IsConj (⟨repXP W, repXP_memR W⟩ : ↥fi22R) ⟨repXP W2, repXP_memR W2⟩ := by
  intro hc
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  have hc' : (c : P) * repXP W = repXP W2 * (c : P) := by
    have := congrArg Subtype.val hc
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at this
    rw [← this]; group
  rcases (mem_fi22R_iff (c : P)).1 c.2 with hP | hP
  · exact no_transporter_of_noconjX h1 ⟨c, hP, hc'⟩
  · refine no_transporter_of_noconjX h2 ⟨fi22U * c, hP, ?_⟩
    have e : repXP ([0] ++ W2 ++ [0]) = fi22U * repXP W2 * fi22U := by
      rw [repXP_append, repXP_append, repXP_zero]
    rw [e]
    calc fi22U * (c : P) * repXP W = fi22U * (repXP W2 * (c : P)) := by rw [mul_assoc, hc']
      _ = fi22U * repXP W2 * (fi22U * fi22U) * c := by rw [fi22U_mul_self]; group
      _ = _ := by group

end CFSG.LeanEval.Ore.Fi22S
