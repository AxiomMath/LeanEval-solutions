module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.Affine
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.IrredProofs.FieldFG

set_option maxSynthPendingDepth 3

/-!
# The affine model (book 6.1.10): assembly
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Irred

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)}

theorem exists_affine_model_aux (hX : NPVar X k f) [IsProper f] (F : PencilField f)
    (hF : F.IsPencil f) :
    letI := functionFieldAlgebra f
    ∃ (A B : Subalgebra k X.functionField) (hAB : A ≤ B), A.FG ∧ B.FG ∧
      A.toSubring ≤ F.toSubalgebra.toSubring ∧
      (∀ x ∈ F, ∃ a ∈ A, ∃ c ∈ A, c ≠ 0 ∧ x = a / c) ∧
      (∀ x : X.functionField, ∃ b ∈ B, ∃ c ∈ B, c ≠ 0 ∧ x = b / c) ∧
      ∃ Z : Set (CodimOne X), Z.Finite ∧ ∃ Q : CodimOne X → Ideal B, Set.InjOn Q Zᶜ ∧
        ∀ y ∉ Z, (Q y).IsPrime ∧ (Q y).height = 1 ∧
          ∀ x : X.functionField, x ∈ (algebraMap (X.presheaf.stalk y.1) X.functionField).range ↔
            ∃ b c : B, c ∉ Q y ∧ x * (c : X.functionField) = b := by
  letI := functionFieldAlgebra f
  haveI := hX.charZero
  have hlft : LocallyOfFiniteType f := inferInstance
  haveI : QuasiCompact f := inferInstance
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : IsNoetherian X := {}
  obtain ⟨W0, -, hW0, hηW0, -⟩ := exists_affine_germ_finite (X := X) ∅ ⊤ trivial
  haveI : Nonempty W0 := ⟨⟨genericPoint X, hηW0⟩⟩
  haveI : Algebra.EssFiniteType k X.functionField := essFiniteType_functionField f hlft W0 hW0
  have hfg : F.FG := fg_of_trdeg_lt F (by
    have h1 : Algebra.trdeg k F = 1 := hF
    rw [h1]
    exact Cardinal.one_lt_aleph0)
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨U, -, hU, hηU, hSU⟩ := exists_affine_germ_finite S ⊤ trivial
  haveI : Nonempty U := ⟨⟨genericPoint X, hηU⟩⟩
  have hAB : Algebra.adjoin k (S : Set X.functionField) ≤ secSub f U :=
    Algebra.adjoin_le (fun s hs => hSU s hs)
  refine ⟨Algebra.adjoin k (S : Set X.functionField), secSub f U, hAB, ⟨S, rfl⟩,
    secSub_fg f hlft U hU, ?_, ?_, secSub_frac f U hU, ?_⟩
  · intro x hx
    have : Algebra.adjoin k (S : Set X.functionField) ≤ F.toSubalgebra :=
      Algebra.adjoin_le (by
        intro s hs
        rw [← hS]
        exact IntermediateField.subset_adjoin k _ hs)
    exact this hx
  · intro x hx
    rw [← hS, IntermediateField.mem_adjoin_iff_div] at hx
    obtain ⟨r, hr, t, ht, rfl⟩ := hx
    by_cases ht0 : t = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ht0]⟩
    · exact ⟨r, hr, t, ht, ht0, rfl⟩
  · have hfin : {y : X | coheight y = 1 ∧ y ∉ U}.Finite := finite_codimOne_compl U hηU
    refine ⟨{y : CodimOne X | y.1 ∉ U},
      (hfin.preimage (Subtype.val_injective.injOn)).subset (fun y hy => ⟨y.2, hy⟩),
      fun y => if h : y.1 ∈ U then secQ f U hU y.1 h else ⊥, ?_, ?_⟩
    · intro y hy y' hy' h
      have hyU : y.1 ∈ U := not_not.mp hy
      have hyU' : y'.1 ∈ U := not_not.mp hy'
      simp only [dif_pos hyU, dif_pos hyU'] at h
      exact Subtype.ext (secQ_injOn f U hU _ _ hyU hyU' h)
    · intro y hy
      have hyU : y.1 ∈ U := not_not.mp hy
      simp only [dif_pos hyU]
      exact ⟨secQ_isPrime f U hU y.1 hyU, secQ_height f U hU y.1 hyU y.2,
        secQ_stalk f U hU y.1 hyU⟩

end KLOS.Irred

end
