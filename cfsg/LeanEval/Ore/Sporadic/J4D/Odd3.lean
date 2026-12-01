module

public import LeanEval.Ore.Sporadic.J4D.Defs
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.NormalizerAction.J4ThreeClass

/-!
# J4: the single class of elements of order 3 (3A, represented by `cE`)
-/

public section

namespace CFSG.LeanEval.Ore.J4D

open CFSG.Sporadic.J4

/-- representatives of the order-3 classes (3A) -/
@[expose] noncomputable def T3 : Set J := {CFSG.Quasithin.J4M2.cE}

theorem hT_3 : ∀ s : J, orderOf s = 3 → ∃ t ∈ T3, IsConj t s := by
  intro s hs
  have h3 : s ^ 3 = 1 := hs ▸ pow_orderOf_eq_one s
  have h1 : s ≠ 1 := by
    intro h; rw [h, orderOf_one] at hs; exact absurd hs (by norm_num)
  obtain ⟨g, hg⟩ := CFSG.AGLEmbeddingD2.Wilson.NormalizerAction.exists_conj_cE_of_orderThree s h3 h1
  refine ⟨_, rfl, isConj_iff.2 ⟨g⁻¹, ?_⟩⟩
  rw [← hg]; group

end CFSG.LeanEval.Ore.J4D
