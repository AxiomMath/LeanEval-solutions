module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs

set_option maxSynthPendingDepth 3

/-!
# Finitely many fixed prime divisors in a member (helper for R1)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Red

variable {X : Scheme.{u}} {L : X.Modules} [IsInvertibleModule X L]

/-- A section not vanishing at the generic point of a Noetherian integral scheme vanishes at
only finitely many codimension-one points: such a point is the generic point of an irreducible
component of the (closed, proper) zero locus. -/
theorem finite_codimOne_zeroLocus [IsIntegral X] [TopologicalSpace.NoetherianSpace X]
    (σ : Γ(L, ⊤)) (hσ : genericPoint X ∉ zeroLocus L σ) :
    {y : KLOS.CodimOne X | y.1 ∈ zeroLocus L σ}.Finite := by
  classical
  let Z : Set X := zeroLocus L σ
  have hZ : IsClosed Z := (Stacks.Chow.zeroSchemeOfSection X L σ).support.isClosed
  haveI : TopologicalSpace.NoetherianSpace Z := inferInstance
  haveI : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  have hfin : (irreducibleComponents Z).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  haveI : Finite (irreducibleComponents Z) := hfin.to_subtype
  have key : ∀ K : irreducibleComponents Z, ∃ c : Z, IsGenericPoint c K.1 := fun K =>
    QuasiSober.sober K.2.1
      (isClosed_of_mem_irreducibleComponents _ K.2)
  choose g hg using key
  have hfinX : (Set.range fun K => (g K).1).Finite := Set.finite_range _
  refine (hfinX.preimage Subtype.val_injective.injOn).subset ?_
  rintro ⟨y, hy1⟩ hy
  have hyZ : y ∈ Z := hy
  let y' : Z := ⟨y, hyZ⟩
  let K : irreducibleComponents Z := ⟨irreducibleComponent y', irreducibleComponent_mem_irreducibleComponents y'⟩
  have hspec : (g K).1 ⤳ y := by
    have : g K ⤳ y' := by
      rw [specializes_iff_mem_closure, (hg K).def]
      exact mem_irreducibleComponent
    exact this.map continuous_subtype_val
  show y ∈ Set.range fun K => (g K).1
  refine ⟨K, ?_⟩
  by_contra hne
  have hne' : (g K).1 ≠ y := hne
  let : PartialOrder X := specializationOrder X
  have h1 : y < (g K).1 := lt_of_le_of_ne (specializes_iff_nhds.mp hspec) (Ne.symm hne')
  have hcη : (g K).1 ≠ genericPoint X := fun h => hσ (h ▸ (g K).2)
  have h2 : (g K).1 < genericPoint X :=
    lt_of_le_of_ne (specializes_iff_nhds.mp (genericPoint_specializes _)) hcη
  have h3 := Order.coheight_add_one_le h1
  have h4 : (1 : ℕ∞) ≤ Order.coheight (g K).1 := by
    have h := Order.coheight_add_one_le h2
    simpa [show genericPoint X = (⊤ : X) from rfl] using h
  have : (2 : ℕ∞) ≤ Order.coheight y := le_trans (by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := add_le_add_left h4 1) h3
  have h5 : Order.coheight y = 1 := hy1
  rw [h5] at this
  exact absurd this (by norm_num)

end KLOS.Bertini.Red

end
