module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.CurveLemmas
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Core
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Surface

set_option maxSynthPendingDepth 3

/-!
# Equal-degree divisors (book C-8.9.6)

`degEqAt_of_isci` ((2) ⇒ (1)) and `exists_isci_of_degEqAt` ((1) ⇒ (2)).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X] [IsProper f]

/-- **C-8.9.6, (2) ⇒ (1).** If an `H`-isci curve `A` in the regular locus meets the prime divisors
`D₁, D₂` properly in reduced, `k`-isomorphic schemes, then `(D₁·H^d) = (D₂·H^d)`. -/
theorem degEqAt_of_isci (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : CodimOne X) (hH : IsAmpleDiv (primeDiv H))
    (D₁ D₂ : CodimOne X) (a : X) (ha : IsHIsci d H a)
    (hreg : ∀ x ∈ closure {a}, IsRegPt x)
    (hpr₁ : ¬ closure {a} ⊆ closure {D₁.1}) (hpr₂ : ¬ closure {a} ⊆ closure {D₂.1})
    (hred₁ : IsReducedInter a D₁.1) (hred₂ : IsReducedInter a D₂.1)
    (hiso : KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1})) :
    DegEqAt f d H D₁ D₂ := by
  intro L _ m hm hL
  obtain ⟨hh, s, hs, hA⟩ := ha
  have hX' := hX.isIntegral
  choose e M hM t he hiso' hz using fun j =>
    exists_section_of_linSimilar hX H (s j) (hs j) L m hm hL
  have key := degreeFam_eq_of_isci hX d hd hdX M t a hh
    (by rw [hA]; ext x; simp only [Set.mem_iInter, hz]) hreg D₁ D₂ hpr₁ hpr₂ hred₁ hred₂ hiso
  rw [degreeFam_eq_of_iso d L e M hiso' D₁, degreeFam_eq_of_iso d L e M hiso' D₂] at key
  have hne : (∏ j, (e j : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by have := he j; omega
  exact mul_left_cancel₀ hne key

/-- **C-8.9.6, (1) ⇒ (2).** If `(D₁·H^d) = (D₂·H^d)` (`dim X = d + 1 ≥ 2`), then for every closed
`B` of codimension `≥ 2` containing the singular locus there is an `H`-isci curve `A` disjoint
from `B` meeting `D₁, D₂` properly in reduced mutually `k`-isomorphic schemes. -/
theorem exists_isci_of_degEqAt (hX : NPVar X k f) (d : ℕ) (hd : 1 ≤ d)
    (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (H : CodimOne X) (hH : IsAmpleDiv (primeDiv H))
    (D₁ D₂ : CodimOne X) (B : Set X) (hB : IsCodimTwo B) (hsing : ∀ x, ¬ IsRegPt x → x ∈ B)
    (h : DegEqAt f d H D₁ D₂) :
    ∃ a : X, IsHIsci d H a ∧ Disjoint (closure {a}) B ∧
      ¬ closure {a} ⊆ closure {D₁.1} ∧ ¬ closure {a} ⊆ closure {D₂.1} ∧
      IsReducedInter a D₁.1 ∧ IsReducedInter a D₂.1 ∧
      KIsoPts f (closure {a} ∩ closure {D₁.1}) (closure {a} ∩ closure {D₂.1}) := by
  rcases Nat.lt_or_ge d 2 with h1 | h2
  · obtain rfl : d = 1 := by omega
    exact exists_isci_of_degEqAt_one hX hdX H hH D₁ D₂ B hB h
  · exact exists_isci_of_degEqAt_ge_two hX d h2 hdX H hH D₁ D₂ B hB hsing h

end KLOS

end
