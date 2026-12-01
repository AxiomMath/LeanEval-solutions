module

public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.PropA
public import LeanEval.RamanujanPetersson.RamanujanPeterssonDraft.Modular.ES.PZ.PropC

set_option maxSynthPendingDepth 3

/-!
# The Popa–Zagier Hecke element

Popa–Zagier (arXiv:1711.00327), Theorem 1 and §4 (Section `S3` of the TeX): for every `n ≥ 1`
there is `T̃_n ∈ ℚ[M_n]` satisfying (A), (B) and (C). (Popa–Zagier construct an explicit
element satisfying (C), show it satisfies `⟨T̃_n, K⟩ = -1` on right cosets and (B), and deduce (A)
from the theory of their §3.) This is the algebraic heart of the trace formula.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Node B1 (Popa–Zagier).** -/
theorem exists_pzElement (n : ℕ) (hn : 1 ≤ n) :
    ∃ ξ : HeckeAlg, SupportedDet n ξ ∧ PropA n ξ ∧ PropB ξ ∧ PropC n ξ := by
  exact ⟨pzElem n hn, pzElem_supported n hn, pzElem_propA n hn, pzElem_propB n hn,
    pzElem_propC n hn⟩

end RamanujanPetersson
