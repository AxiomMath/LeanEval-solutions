module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Conic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

set_option maxSynthPendingDepth 3

/-!
# Shared definitions for the proof of Abhyankar's lemma

Everything is phrased with *subrings of the fraction field `K`*:

* `Dominated S W`: the local subring `S ⊆ K` is dominated by the valuation subring `W`
  (`S ⊆ W`, and non-units of `S` are non-units of `W`);
* `resImage h : Subfield κ(W)`: the image of `κ(S)` in `κ(W)` under the induced field map.
-/

@[expose] public noncomputable section

universe u v

namespace KLOS.Abh

open IsLocalRing

variable {K : Type v} [Field K]

/-- The valuation subring `W` of `K` dominates the local subring `S`. -/
structure Dominated (S : Subring K) [IsLocalRing S] (W : ValuationSubring K) : Prop where
  le : S ≤ W.toSubring
  nonunit : ∀ z : S, ¬ IsUnit z → (z : K) ∈ W.nonunits

/-- The ring map `S → W` of a dominated local subring is local. -/
theorem Dominated.isLocalHom {S : Subring K} [IsLocalRing S] {W : ValuationSubring K}
    (h : Dominated S W) : IsLocalHom (Subring.inclusion h.le) := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have h1 := h.nonunit a hna
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at h1
  obtain ⟨hw, hmem⟩ := h1
  have hu : IsUnit (⟨(a : K), h.le a.2⟩ : W) := ha
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hmem

/-- The induced map of residue fields `κ(S) → κ(W)`. -/
def Dominated.resMap {S : Subring K} [IsLocalRing S] {W : ValuationSubring K}
    (h : Dominated S W) : ResidueField S →+* ResidueField W :=
  haveI := h.isLocalHom
  ResidueField.map (Subring.inclusion h.le)

/-- The image of `κ(S)` in `κ(W)`, a subfield of `κ(W)`. -/
def Dominated.resImage {S : Subring K} [IsLocalRing S] {W : ValuationSubring K}
    (h : Dominated S W) : Subfield (ResidueField W) :=
  h.resMap.fieldRange

end KLOS.Abh

end
