module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Main

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# `sim_transport`: transport of `IsAmpleDiv` and `~sa` by a homeomorphism (L-num form)

Proved from L-sim's `isAmpleDiv_primeDiv_transport` and `linSimilarAmple_transport`
(`Linkage/Similarity/Main.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

variable {X Y : Scheme.{u}} {k l : Type u} [Field k] [Field l] {f : X ⟶ Spec (.of k)}
  {g : Y ⟶ Spec (.of l)}

/-- **Theorem 8.1.2 (transport form), prime divisors**: a homeomorphism preserves ampleness
of prime ℚ-Cartier divisors and `~sa` between them (`dim ≥ 3`). Owner: L-sim. -/
theorem sim_transport (hX : NPVar X k f) (hY : NPVar Y l g) [IsIntegral X] [IsIntegral Y]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsProper f] [IsProper g]
    (d : ℕ) (hd : 2 ≤ d) (hdX : topologicalKrullDim X = (d + 1 : ℕ)) (φ : X ≃ₜ Y)
    (D D' : CodimOne X) :
    (IsAmpleDiv (primeDiv D) ↔ IsAmpleDiv (primeDiv (codimOneEquiv φ D))) ∧
    (LinSimilarAmple (primeDiv D) (primeDiv D') ↔
      LinSimilarAmple (primeDiv (codimOneEquiv φ D)) (primeDiv (codimOneEquiv φ D'))) :=
  by
  have h3 : 3 ≤ topologicalKrullDim X := by
    rw [hdX]
    exact_mod_cast (by omega : 3 ≤ d + 1)
  exact ⟨isAmpleDiv_primeDiv_transport hX hY h3 φ D, linSimilarAmple_transport hX hY h3 φ D D'⟩

end KLOS

end
