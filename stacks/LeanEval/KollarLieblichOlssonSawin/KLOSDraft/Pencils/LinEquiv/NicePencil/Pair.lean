module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.HP647.Pairs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.LeafProofs.ConstField
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Rings
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.PencilDefs

set_option maxSynthPendingDepth 3

/-!
# Elementary facts on a pair `s, t ∈ L(E)` (`HP647.IsPair`) for `exists_nice_pencil`
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil

open KLOS.HP647 KLOS.Plin

variable {X : Scheme.{u}} {k : Type u} [Field k] [IsIntegral X] [IsLocallyNoetherian X]
  [Algebra k X.functionField] {E : Div X} {s t : X.functionField}

theorem pair_ne_zero_left (h : IsPair k E s t) : s ≠ 0 := by
  have := h.li.ne_zero 0
  simpa using this

theorem pair_sub_ne_zero (h : IsPair k E s t) (c : k) :
    t - algebraMap k X.functionField c * s ≠ 0 := by
  intro h0
  have := LinearIndependent.pair_iff.1 h.li (-c) 1 (by
    simp only [Algebra.smul_def, map_neg, map_one, one_mul]
    linear_combination h0)
  simp at this

theorem pair_ne_zero_right (h : IsPair k E s t) : t ≠ 0 := by
  have := pair_sub_ne_zero h 0
  simpa using this

theorem pair_transcendental
    (halg : ∀ a : X.functionField, IsAlgebraic k a → a ∈ Set.range (algebraMap k X.functionField))
    (h : IsPair k E s t) : Transcendental k (t / s) := by
  intro hal
  obtain ⟨c, hc⟩ := halg _ hal
  apply pair_sub_ne_zero h c
  have hs := pair_ne_zero_left h
  rw [hc]; field_simp; ring

end KLOS.NicePencil

end
