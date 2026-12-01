module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Basic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Orth
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.ClassNum.Local
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Class numbers: orthogonal decomposition into two-generated pieces (step D3)

Strong induction on `dim W` using the local lemma `exists_twoGen_nondeg` (D2) and orthogonal
complements (D1, `Orth.lean`).

Blueprint node: step D3 (decomposition) of `BLUEPRINT-ClassNumber.md`.  Main results:
`iSupIndep_of_orthogonal`, `exists_twoGen_decomposition_of_le` and `exists_twoGen_decomposition`
(every nondegenerate `V` with isometry `g` is an orthogonal direct sum of nondegenerate `g`-stable
pieces `twoGen g v w`).  This feeds the counting step C (`Count.lean`).

Reference: G. E. Wall, J. Austral. Math. Soc. 3 (1963), as simplified in `BLUEPRINT-ClassNumber.md`;
used for the class-number bound consumed by Nikolov–Segal, Ann. of Math. 165 (2007).
-/

@[expose] public section

namespace NikolovSegal.KeyThm.T1.ClassNum

open Module

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
  {σ : F →+* F} {ε : F} {B : V →ₗ[F] V →ₛₗ[σ] F}

/-- Pairwise orthogonal nondegenerate subspaces are independent. -/
theorem iSupIndep_of_orthogonal (hB : IsEpsHermitian σ ε B) {ι : Type*} (U : ι → Submodule F V)
    (hnd : ∀ i, NondegOn B (U i)) (horth : ∀ i j, i ≠ j → Orthogonal B (U i) (U j)) :
    iSupIndep U := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hxi hx
  refine hnd i x hxi fun u hu => ?_
  have hle : (⨆ (j) (_ : j ≠ i), U j) ≤ LinearMap.ker (B u) := by
    refine iSup₂_le fun j hj y hy => ?_
    exact horth i j (Ne.symm hj) u hu y hy
  have : B u x = 0 := hle hx
  exact hB.eq_zero_iff.1 this

/-- **Orthogonal decomposition, relative version** (step D3). -/
theorem exists_twoGen_decomposition_of_le [FiniteDimensional F V]
    (hB : IsEpsHermitian σ ε B) {g : V ≃ₗ[F] V} (hg : IsIsometry B g)
    {W : Submodule F V} (hgW : ∀ x ∈ W, g x ∈ W) (hW : NondegOn B W) :
    ∃ (s : ℕ) (v w : Fin s → V), (∀ i, v i ∈ W ∧ w i ∈ W) ∧
      (∀ i, NondegOn B (twoGen g (v i) (w i))) ∧
      (∀ i j, i ≠ j → Orthogonal B (twoGen g (v i) (w i)) (twoGen g (v j) (w j))) ∧
      (⨆ i, twoGen g (v i) (w i)) = W := by
  induction hn : finrank F W using Nat.strong_induction_on generalizing W with | _ n ih
  by_cases hW0 : W = ⊥
  · subst hW0
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  obtain ⟨v, hv, w, hw, hne, hnd⟩ := exists_twoGen_nondeg hB hg hgW hW hW0
  set U := twoGen g v w with hUdef
  have hUW : U ≤ W := twoGen_le hgW hv hw
  obtain ⟨hdisj, hsup, hnd', horth⟩ := isCompl_orthIn hB hUW hW hnd
  have hstab := orthIn_stable hg (twoGen_stable g v w) inferInstance hgW
  have hlt : finrank F (orthIn B U W) < n := by
    rw [← hn]
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (fun x hx => hx.1) ?_)
    intro h
    apply hne
    have h' : U ≤ orthIn B U W := by rw [h]; exact hUW
    exact (inf_eq_left.2 h').symm.trans hdisj
  obtain ⟨s, v', w', hmem, hnd2, horth2, hsup2⟩ :=
    ih _ hlt hstab hnd' rfl
  have hle' : ∀ i, twoGen g (v' i) (w' i) ≤ orthIn B U W := fun i =>
    twoGen_le hstab (hmem i).1 (hmem i).2
  refine ⟨s + 1, Fin.cons v v', Fin.cons w w', ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ⟨hv, hw⟩ (fun j => ?_) i
    simp only [Fin.cons_succ]
    exact ⟨(hmem j).1.1, (hmem j).2.1⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hnd
    · simpa using hnd2 j
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> intro hij
    · exact absurd rfl hij
    · intro u hu u' hu'
      simp only [Fin.cons_zero, Fin.cons_succ] at hu hu' ⊢
      exact (hle' b hu').2 u hu
    · intro u hu u' hu'
      simp only [Fin.cons_zero, Fin.cons_succ] at hu hu' ⊢
      exact hB.eq_zero_iff.1 ((hle' a hu).2 u' hu')
    · intro u hu u' hu'
      simp only [Fin.cons_succ] at hu hu' ⊢
      exact horth2 a b (fun h => hij (by rw [h])) u hu u' hu'
  · refine le_antisymm (iSup_le fun i => ?_) ?_
    · refine Fin.cases hUW (fun j => ?_) i
      simp only [Fin.cons_succ]
      exact twoGen_le hgW (hmem j).1.1 (hmem j).2.1
    · rw [← hsup, ← hsup2]
      refine sup_le (le_iSup_of_le 0 (by simp [U])) (iSup_le fun j => ?_)
      exact le_iSup_of_le j.succ (by simp)

/-- **Orthogonal decomposition** (step D3): `V` is the orthogonal direct sum of nondegenerate
`twoGen` subspaces. -/
theorem exists_twoGen_decomposition [FiniteDimensional F V] {σ : F →+* F} {ε : F}
    {B : V →ₗ[F] V →ₛₗ[σ] F} (hB : IsEpsHermitian σ ε B) (hnd : NondegOn B ⊤)
    {g : V ≃ₗ[F] V} (hg : IsIsometry B g) :
    ∃ (s : ℕ) (v w : Fin s → V), (∀ i, NondegOn B (twoGen g (v i) (w i))) ∧
      (∀ i j, i ≠ j → Orthogonal B (twoGen g (v i) (w i)) (twoGen g (v j) (w j))) ∧
      DirectSum.IsInternal (fun i => twoGen g (v i) (w i)) := by
  obtain ⟨s, v, w, -, h1, h2, h3⟩ :=
    exists_twoGen_decomposition_of_le hB hg (W := ⊤) (fun _ _ => trivial) hnd
  exact ⟨s, v, w, h1, h2, DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_of_orthogonal hB _ h1 h2) h3⟩

end NikolovSegal.KeyThm.T1.ClassNum
