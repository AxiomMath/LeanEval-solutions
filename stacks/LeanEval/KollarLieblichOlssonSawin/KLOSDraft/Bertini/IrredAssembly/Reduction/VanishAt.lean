module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeNonvanishingLocus
public import StacksFrontier.AlgebraicGeometry.NonvanishingPullback.GlobalSections

set_option maxSynthPendingDepth 3

/-!
# Sections vanishing at a point form a subspace (helper for R1)

(Same construction as `KLOS.vanishAt` in `Linkage/Link/LiftProofs/ZeroLocus.lean`, which cannot be
imported here without a cycle.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample

universe u

namespace KLOS.Bertini.Red

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  {L : X.Modules} [IsInvertibleModule X L]

theorem mem_zeroLocus_iff_notMem (s : Γ(L, ⊤)) (x : X) :
    x ∈ zeroLocus L s ↔ x ∉ Stacks.Ample.nonvanishingLocus L s := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (inferInstance : IsInvertibleModule X L)
  have := AlgebraicGeometry.mem_nonvanishingLocus_iff_notMem_supportSet_zeroScheme L s x
  simp only [zeroLocus, this, not_not]
  rfl

/-- The sections of `L` vanishing at `x`, as a `k`-subspace. -/
def vanishAt (x : X) : Submodule k (Stacks.Bertini.globalSections k f L) where
  carrier := {s | x ∉ Stacks.Ample.nonvanishingLocus L (s : Γ(L, ⊤))}
  add_mem' := by
    intro a b ha hb hx
    exact (Stacks.Ample.nonvanishingLocus_add_subset L (a : Γ(L, ⊤)) (b : Γ(L, ⊤)) hx).elim ha hb
  zero_mem' := by
    intro hx
    have : x ∈ Stacks.Ample.nonvanishingLocus L (0 : Γ(L, ⊤)) := hx
    simp at this
  smul_mem' := by
    intro c a ha hx
    have key := Stacks.Ample.nonvanishingLocus_smul L (Stacks.Bertini.baseRingHom k f c)
      (a : Γ(L, ⊤))
    have key' : Stacks.Ample.nonvanishingLocus L ((c • a : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) = ↑(X.basicOpen (Stacks.Bertini.baseRingHom k f c)) ∩
          Stacks.Ample.nonvanishingLocus L (a : Γ(L, ⊤)) := key
    have hx' : x ∈ Stacks.Ample.nonvanishingLocus L ((c • a : Stacks.Bertini.globalSections k f L) :
        Γ(L, ⊤)) := hx
    rw [key'] at hx'
    exact ha hx'.2

/-- A global section viewed in `Γ(L, ⊤)`. -/
abbrev secA (s : Stacks.Bertini.globalSections k f L) : Γ(L, ⊤) := s

theorem mem_vanishAt_iff (x : X) (s : Stacks.Bertini.globalSections k f L) :
    s ∈ vanishAt f (L := L) x ↔ x ∈ zeroLocus L (secA f s) :=
  (mem_zeroLocus_iff_notMem (secA f s) x).symm

end KLOS.Bertini.Red

end
