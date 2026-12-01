module

public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.CanonicalSquares
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.TraceForm

/-!
# D1 node FNL, glue: coordinates of words in terms of the global character

For four words `ls`, the Gram matrix of the matrices `wd P (ls i)` for the trace form is
`TKof c ls` (mapped by the ring hom `f` with `tr (wd P l) = f (c l)`), so the coordinates of any
word `wd P l` are the same elements `coef c ls l i ∈ ℚ(√-3)`, whatever the representation `P`.

Blueprint node D1.c (Example 4.12), glue for the final assembly. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).

Main results: `gram_wd`, `det_gram_wd_ne`, `expansion`.
-/

@[expose] public section

set_option autoImplicit false

namespace AbsoluteProfiniteRigidity.Submission.D1

open Matrix

variable {Δ : Type} [Group Δ]

/-- The Gram matrix (over `ℚ(√-3)`) of the words `ls` for the trace form, computed from `c`. -/
noncomputable def TKof (c : List Δ → 𝓞) (ls : Fin 4 → List Δ) : Matrix (Fin 4) (Fin 4) KK :=
  Matrix.of fun i j => ((c (ls i ++ ls j) : 𝓞) : KK)

/-- The coordinates of the word `l` in the basis of the words `ls`. -/
noncomputable def coef (c : List Δ → 𝓞) (ls : Fin 4 → List Δ) (l : List Δ) (i : Fin 4) : KK :=
  ∑ j, (TKof c ls)⁻¹ i j * ((c (l ++ ls j) : 𝓞) : KK)

/-- A family of `2×2` matrices spanning `M₂(F)` contains four linearly independent members. -/
theorem exists_four_words {F ι : Type} [Field F] (v : ι → Matrix (Fin 2) (Fin 2) F)
    (h : Submodule.span F (Set.range v) = ⊤) :
    ∃ l : Fin 4 → ι, LinearIndependent F (fun i => v (l i)) := by
  have hfin : Module.finrank F (Submodule.span F (Set.range v)) = 4 := by
    rw [h, finrank_top, Module.finrank_matrix]
    simp
  obtain ⟨f, hfs, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range v)
  revert f
  rw [hfin]
  intro f hfs hli
  choose l hl using hfs
  refine ⟨l, ?_⟩
  have : (fun i => v (l i)) = f := funext hl
  rw [this]; exact hli

/-- Mapping the inverse of an invertible matrix along a ring hom is the inverse of the mapped
  matrix. -/
theorem map_inv_of_det {K L : Type} [Field K] [Field L] (f : K →+* L)
    (M : Matrix (Fin 4) (Fin 4) K) (h : M.det ≠ 0) : (M.map f)⁻¹ = M⁻¹.map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h)]
  simp

/-- The trace of the product of two word evaluations is the trace of the concatenated word. -/
theorem trace_wd_mul {L : Type} [Field L] (P : Δ → SL2 L) (l l' : List Δ) :
    (((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L) * ((wd P l' : SL2 L) : Matrix (Fin 2) (Fin 2) L)).trace
      = ((wd P (l ++ l') : SL2 L) : Matrix (Fin 2) (Fin 2) L).trace := by
  rw [wd_append]; rfl

/-- The Gram matrix of four word evaluations for the trace form is the image under `f` of `TKof c
  ls`. -/
theorem gram_wd {L : Type} [Field L] (f : KK →+* L) (c : List Δ → 𝓞) (P : Δ → SL2 L)
    (htr : ∀ l, ((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L).trace = f ((c l : 𝓞) : KK))
    (ls : Fin 4 → List Δ) :
    gram (fun i => ((wd P (ls i) : SL2 L) : Matrix (Fin 2) (Fin 2) L)) = (TKof c ls).map f := by
  ext i j
  simp only [gram, Matrix.of_apply, TKof, Matrix.map_apply]
  rw [trace_wd_mul, htr]

/-- Nonvanishing of `det (TKof c ls)` gives nonvanishing of the Gram determinant of the word
  evaluations. -/
theorem det_gram_wd_ne {L : Type} [Field L] (f : KK →+* L) (c : List Δ → 𝓞) (P : Δ → SL2 L)
    (htr : ∀ l, ((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L).trace = f ((c l : 𝓞) : KK))
    (ls : Fin 4 → List Δ) (hTK : (TKof c ls).det ≠ 0) :
    (gram (fun i => ((wd P (ls i) : SL2 L) : Matrix (Fin 2) (Fin 2) L))).det ≠ 0 := by
  rw [gram_wd f c P htr ls]
  have : ((TKof c ls).map f).det = f (TKof c ls).det := (RingHom.map_det f (TKof c ls)).symm
  rw [this]
  exact (map_ne_zero f).2 hTK

/-- Expansion of any word evaluation in the four chosen ones, with coefficients `coef c ls l i`
  independent of the representation. -/
theorem expansion {L : Type} [Field L] (f : KK →+* L) (c : List Δ → 𝓞) (P : Δ → SL2 L)
    (htr : ∀ l, ((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L).trace = f ((c l : 𝓞) : KK))
    (ls : Fin 4 → List Δ) (hTK : (TKof c ls).det ≠ 0) (l : List Δ) :
    ((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L) =
      ∑ i, f (coef c ls l i) • ((wd P (ls i) : SL2 L) : Matrix (Fin 2) (Fin 2) L) := by
  have hdet := det_gram_wd_ne f c P htr ls hTK
  have h := expand_gram _ hdet ((wd P l : SL2 L) : Matrix (Fin 2) (Fin 2) L)
  rw [gram_wd f c P htr ls, map_inv_of_det f _ hTK] at h
  conv_lhs => rw [h]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  simp only [coef, map_sum, map_mul, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [trace_wd_mul, htr]

end AbsoluteProfiniteRigidity.Submission.D1
