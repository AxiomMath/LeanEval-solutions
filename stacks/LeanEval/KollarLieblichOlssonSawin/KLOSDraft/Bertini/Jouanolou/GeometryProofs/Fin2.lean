module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IntermediateField.Algebraic

set_option maxSynthPendingDepth 3

/-!
# Finite generation over two algebraically independent elements

If `F` is a finitely generated field extension of `k` of transcendence degree at most `2` and
`x, y ∈ F` are algebraically independent, then `F` is finite over `k(x, y)`.  Used in the
pencil argument of `Jouanolou/Main.lean`.

## Main results
* `KLOS.Bertini.Jouanolou.Fin2.finiteDimensional_adjoin_of_fg` : `F` is finite-dimensional over
  `k⟮x, y⟯`.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Bertini.Jouanolou.Fin2

theorem finiteDimensional_adjoin_of_fg {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]
    (hfg : ∃ S : Finset F, IntermediateField.adjoin k (S : Set F) = ⊤)
    {x y : F} (hxy : AlgebraicIndependent k ![x, y]) (htr : Algebra.trdeg k F ≤ 2) :
    FiniteDimensional (IntermediateField.adjoin k {x, y}) F := by
  obtain ⟨S, hS⟩ := hfg
  have hb : IsTranscendenceBasis k ![x, y] :=
    hxy.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using htr)
  have hrange : Set.range ![x, y] = {x, y} := by simp [Matrix.range_cons, Set.pair_comm]
  haveI := hb.isAlgebraic_field
  rw [hrange] at this
  set E := IntermediateField.adjoin k {x, y}
  have hint : ∀ s ∈ (S : Set F), IsIntegral E s := fun s _ => (Algebra.IsAlgebraic.isAlgebraic s).isIntegral
  haveI := IntermediateField.finiteDimensional_adjoin (S := (S : Set F)) hint
  have htop : IntermediateField.adjoin E (S : Set F) = ⊤ := by
    have hle : IntermediateField.adjoin k (S : Set F) ≤
        (IntermediateField.adjoin E (S : Set F)).restrictScalars k :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    rw [eq_top_iff]
    intro z _
    exact hle (hS ▸ IntermediateField.mem_top)
  rw [htop] at this
  exact LinearEquiv.finiteDimensional (IntermediateField.topEquiv (F := E) (E := F)).toLinearEquiv

end KLOS.Bertini.Jouanolou.Fin2
end
