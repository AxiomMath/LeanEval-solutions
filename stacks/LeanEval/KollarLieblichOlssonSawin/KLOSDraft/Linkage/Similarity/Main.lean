module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Recog
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.TopTransport
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerA

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Theorem 8.1.2: `|X|` determines `~sa` (cluster L-sim interface)

For `NPVar`s `X`, `Y` of dimension `≥ 3` and a homeomorphism `φ : X ≃ₜ Y` (book 8.5.15 and 8.5.17):

* `isAmpleDiv_primeDiv_transport`: `φ` preserves ample `ℚ`-Cartier prime divisors;
* `linSimilarAmple_transport`: `φ` preserves `~sa` between prime divisors.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace KLOS

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)} [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
  [IsLocallyNoetherian Y]

/-- **Book 8.5.15 (transport form).** -/
theorem isAmpleDiv_primeDiv_transport (hX : NPVar X k f) (hY : NPVar Y l g)
    (hn3 : 3 ≤ topologicalKrullDim X) (φ : X ≃ₜ Y) (x : CodimOne X) :
    IsAmpleDiv (primeDiv x) ↔ IsAmpleDiv (primeDiv (codimOneEquiv φ x)) := by
  have hn3' : 3 ≤ topologicalKrullDim Y := by
    rwa [← topologicalKrullDim_eq_of_homeomorph φ]
  rw [isAmpleDiv_iff_ampleCrit hX hn3, isAmpleDiv_iff_ampleCrit hY hn3',
    ampleCrit_transport φ]

/-- **Theorem 8.1.2** (`|X|` determines `~sa`; 8.5.15 + 8.5.17), for prime divisors. -/
theorem linSimilarAmple_transport (hX : NPVar X k f) (hY : NPVar Y l g)
    (hn3 : 3 ≤ topologicalKrullDim X) (φ : X ≃ₜ Y) (x₁ x₂ : CodimOne X) :
    LinSimilarAmple (primeDiv x₁) (primeDiv x₂) ↔
      LinSimilarAmple (primeDiv (codimOneEquiv φ x₁)) (primeDiv (codimOneEquiv φ x₂)) := by
  have hn3' : 3 ≤ topologicalKrullDim Y := by
    rwa [← topologicalKrullDim_eq_of_homeomorph φ]
  have tr := isAmpleDiv_primeDiv_transport hX hY hn3 φ
  constructor
  · rintro ⟨a₁, a₂, hs⟩
    exact ⟨(tr x₁).1 a₁, (tr x₂).1 a₂,
      (linSimilar_iff_simCrit hY hn3' _ _ ((tr x₁).1 a₁) ((tr x₂).1 a₂)).2
        ((simCrit_transport φ x₁ x₂).1 ((linSimilar_iff_simCrit hX hn3 x₁ x₂ a₁ a₂).1 hs))⟩
  · rintro ⟨b₁, b₂, hs⟩
    exact ⟨(tr x₁).2 b₁, (tr x₂).2 b₂,
      (linSimilar_iff_simCrit hX hn3 x₁ x₂ ((tr x₁).2 b₁) ((tr x₂).2 b₂)).2
        ((simCrit_transport φ x₁ x₂).2
          ((linSimilar_iff_simCrit hY hn3' _ _ b₁ b₂).1 hs))⟩

end KLOS

end
