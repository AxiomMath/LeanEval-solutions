module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.Over.LeafC3Inst

set_option maxSynthPendingDepth 3

/-!
# Leaf C3: the Weil-restriction dimension count (book 10.2.7 + 10.2.8)

See `LeafC3Defs.lean` (definitions, `dim_Y_le`, `isCompact_Y0`), `LeafC3Charts.lean` (abstract chart
combination), `LeafC3Chart.lean` (pair charts from families of divisors) and `LeafC3Inst.lean`
(`exists_pairChart`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample
  KLOS.LeanEvalDefs KLOS.Bertini
  Stacks.SectionsVanishingOnSubscheme
open scoped CategoryTheory.Limits
open CategoryTheory.Limits (pullback)

universe u

namespace KLOS.Link.Res.C3

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- **C3** (book 10.2.7 + 10.2.8).  This is the statement of `leaf_pair_general`. -/
theorem leaf_pair_general_core {n : ℕ} (hX : NPVar X k f) (hdim : topologicalKrullDim X = n)
    (hn : 3 ≤ n) (p q : X) (hp : IsClosed {p}) (hq : IsClosed {q})
    (hpns : p ∈ nonsingularLocus X) (φ : X.residueField p ⟶ X.residueField q)
    (hφ : resHom f p ≫ φ = resHom f q)
    (L' : (Xres f p).Modules) [IsInvertibleModule (Xres f p) L']
    (hL' : Scheme.Modules.IsAmple (Xres f p) L') :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → letI : Algebra k (KK p) := residueAlg f p;
      ∀ [FiniteDimensional (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [Module k (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [IsScalarTower k (KK p) (VP (resG' f p) L' (PP f p q φ hφ) m)]
        [FiniteDimensional k (VP (resG' f p) L' (PP f p q φ hφ) m)],
      IsGeneral (k := k) (V := Fin (n - 1) → VP (resG' f p) L' (PP f p q φ hφ) m)
        (fun s => ∀ y : Y f p, y ∉ Set.range (pullback.diagonal (resPr f p)) →
          pullback.fst (resPr f p) (resPr f p) y ∉ PP f p q φ hφ →
          pullback.snd (resPr f p) (resPr f p) y ∉ PP f p q φ hφ →
          ∃ i, pullback.fst (resPr f p) (resPr f p) y ∉
              KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i)) ∨
            pullback.snd (resPr f p) (resPr f p) y ∉
              KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec (s i))) := by
  obtain ⟨m₁, h1⟩ := exists_pairChart f hX hdim hn p q hp hq hpns φ hφ L' hL'
  refine ⟨m₁, fun m hm => ?_⟩
  intro _ _ _ _
  letI : Algebra k (KK p) := residueAlg f p
  have key := isGeneral_of_pairCharts (k := k)
    (E₁ := fun v => {y | pullback.fst (resPr f p) (resPr f p) y ∈
            KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec v)})
    (E₂ := fun v => {y | pullback.snd (resPr f p) (resPr f p) y ∈
            KLOS.Bertini.zeroLocus (tensorPowModule (Xres f p) L' m) (sec v)})
    (isCompact_Y0 f hX p q hp hq hpns φ hφ) (h1 m hm) (dim_Y_le f hX hdim p hp) (n - 1)
    (by omega)
  exact key.mono fun s hs y hyd h1 h2 => hs y ⟨hyd, h1, h2⟩

end KLOS.Link.Res.C3

end
