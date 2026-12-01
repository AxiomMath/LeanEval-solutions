module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.Jouanolou.GeometryProofs.Ratio

set_option maxSynthPendingDepth 3

/-!
# Linearity of the zero locus of a member of a linear system

For `x : X`, the members `s ∈ V` of a linear system with `x ∈ Z(s)` form a `k`-subspace
(`vanishingAt`), and `Z(c • s) = Z(s)` for `c ≠ 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Stacks.Chow Stacks.Ample KLOS.Bertini

universe u

namespace KLOS.Ji

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  {L : X.Modules} [IsInvertibleModule X L] {V : KLOS.Bertini.LinSys f L}

theorem mem_locus_iff (s : V) (x : X) :
    x ∈ locus s ↔ x ∉ nonvanishingLocus L (sec s) :=
  KLOS.Bertini.Jouanolou.Ratio.mem_zeroLocus_iff (L := L) (sec s) x

theorem mem_locus_zero (x : X) : x ∈ locus (0 : V) := by
  rw [mem_locus_iff]
  have : sec (0 : V) = 0 := rfl
  rw [this, nonvanishingLocus_zero]
  simp

theorem mem_locus_add {s t : V} {x : X} (hs : x ∈ locus s) (ht : x ∈ locus t) :
    x ∈ locus (s + t) := by
  rw [mem_locus_iff] at hs ht ⊢
  intro h
  have : sec (s + t) = sec s + sec t := rfl
  rw [this] at h
  rcases nonvanishingLocus_add_subset L _ _ h with h | h
  exacts [hs h, ht h]

theorem locus_smul_of_ne_zero {c : k} (hc : c ≠ 0) (s : V) : locus (c • s) = locus s := by
  have key : nonvanishingLocus L (sec (c • s)) = nonvanishingLocus L (sec s) := by
    have : sec (c • s) = (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f c) • sec s := rfl
    rw [this, nonvanishingLocus_smul]
    have hu : IsUnit (show Γ(X, ⊤) from Stacks.Bertini.baseRingHom k f c) := (isUnit_iff_ne_zero.2 hc).map _
    rw [Scheme.basicOpen_of_isUnit _ hu]
    simp
  ext x
  rw [mem_locus_iff, mem_locus_iff, key]

theorem mem_locus_smul (c : k) {s : V} {x : X} (hs : x ∈ locus s) : x ∈ locus (c • s) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; exact mem_locus_zero x
  · rwa [locus_smul_of_ne_zero hc]

/-- The members of `V` vanishing at `x` form a subspace. -/
def vanishingAt (V : KLOS.Bertini.LinSys f L) (x : X) : Submodule k V where
  carrier := {s | x ∈ locus s}
  add_mem' := mem_locus_add
  zero_mem' := mem_locus_zero x
  smul_mem' c _ hs := mem_locus_smul c hs

@[simp] theorem mem_vanishingAt {x : X} {s : V} : s ∈ vanishingAt V x ↔ x ∈ locus s := Iff.rfl

end KLOS.Ji

end
