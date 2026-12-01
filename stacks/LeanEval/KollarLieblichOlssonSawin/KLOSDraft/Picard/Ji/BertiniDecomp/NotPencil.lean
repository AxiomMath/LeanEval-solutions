module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Irreducible
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Defs

set_option maxSynthPendingDepth 3

/-!
# Ji Thm 2.8 (moved out of `Bertini.lean` to avoid an import cycle with `BertiniDecomp.lean`)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}

/-- The base locus of a linear system `V`: the common zeros of all its members. -/
def linSysBaseLocus {L : X.Modules} (V : KLOS.Bertini.LinSys f L) : Set X :=
  {x | ∀ s ∈ V, x ∈ KLOS.Bertini.zeroLocus L s}

section NotPencil

variable {L : X.Modules} [IsInvertibleModule X L]

/-- **Bertini irreducibility, Ji Thm 2.8 (FOV 3.4.10).**  `X` integral proper over `k` of
characteristic `0`, `V ⊆ Γ(L)` finite dimensional, not composed with a pencil (the image of
`X ⇢ ℙ(V^∨)` has dimension `≥ 2`) and with base locus of codimension `≥ 2`.  Then the general
member of `V` is irreducible. -/
theorem bertini_irreducible_not_pencil [CharZero k] [IsIntegral X] [IsProper f]
    (V : KLOS.Bertini.LinSys f L) [FiniteDimensional k V] (hdim : ImageDimGE 2 V)
    (hB : IsCodimTwo (linSysBaseLocus V)) :
    IsGeneral (k := k) (V := V) (fun s => IsIrreducible (locus s)) := by
  refine bertini_irreducible f V (fun y => ?_) hdim
  by_contra h
  have hy : y.1 ∈ linSysBaseLocus V := fun s hs => by
    by_contra hn; exact h ⟨s, hs, hn⟩
  have h2 := hB.2 y.1 hy
  rw [y.2] at h2
  exact absurd h2 (by norm_num)

end NotPencil


end KLOS.Ji

end
