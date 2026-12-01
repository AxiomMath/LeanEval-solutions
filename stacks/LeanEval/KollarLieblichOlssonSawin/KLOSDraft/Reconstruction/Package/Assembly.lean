module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Rank
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ZariskiTuple

set_option maxSynthPendingDepth 3

/-!
# Assembly of the `rank`, `lines`, `sums` fields of `KLOS.Package`

Given, for every `m ≥ 1`, a very ample model of `m • D'`, the sets `W m = goodLines` satisfy the
`rank`, `lines` and `sums` fields.  `pkgW` is exposed so that the `closedPts` field (W-pkg-pts) can
use `VeryAmpleModel.inSweep_of_isReducedMember` for the same `W`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

variable {D : Div X}

/-- The open sets of good lines attached to a choice of very ample models of all `m • D`. -/
def pkgW (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (m : ℕ) :
    Set (Submodule κ (L κ (m • D))) :=
  if h : 1 ≤ m then (hmodel m h).toSheafModel.goodLines else ∅

theorem pkgW_of_pos (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) {m : ℕ} (h : 1 ≤ m) :
    pkgW hmodel m = (hmodel m h).toSheafModel.goodLines := dif_pos h

theorem pkg_rank (hdim : 2 ≤ topologicalKrullDim X)
    (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (m : ℕ) (hm : 1 ≤ m) :
    3 ≤ Module.finrank κ (L κ (m • D)) :=
  (hmodel m hm).three_le_finrank hdim

theorem pkg_lines [CharZero κ] (hnorm : IsNormalScheme X) (hdim : 2 ≤ topologicalKrullDim X)
    (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (m : ℕ) (hm : 1 ≤ m) :
    (∀ l ∈ pkgW hmodel m, Module.finrank κ l = 2 ∧ IsDefinable κ (m • D) l) ∧
      IsOpenLines (pkgW hmodel m) ∧ (pkgW hmodel m).Nonempty := by
  rw [pkgW_of_pos hmodel hm]
  refine ⟨fun l hl => ⟨(hmodel m hm).toSheafModel.finrank_of_mem_goodLines hl,
    (hmodel m hm).toSheafModel.isDefinable_of_mem_goodLines hnorm hdim hl⟩,
    (hmodel m hm).toSheafModel.isOpenLines_goodLines hnorm hdim, (hmodel m hm).goodLines_nonempty hnorm hdim⟩

theorem pkg_sums [CharZero κ] (hnorm : IsNormalScheme X) (hc : IsConstantField X κ)
    (hD : IsBasisAmple X D) (hdim : 2 ≤ topologicalKrullDim X)
    (hmodel : ∀ m : ℕ, 1 ≤ m → VeryAmpleModel S (m • D)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ V : Set (Fin m → L κ (1 • D)), IsZariskiOpen (k := κ) V ∧ V.Nonempty ∧
      ∀ v ∈ V, (∀ i, InSweep κ (pkgW hmodel 1) (v i)) ∧
        InSweep κ (pkgW hmodel m)
          ⟨∏ i, (v i : X.functionField), prod_mem_L' κ _ fun i => (v i).2⟩ := by
  let M1 := hmodel 1 le_rfl
  obtain ⟨U, hU, ⟨f, hf⟩, hUred⟩ := M1.exists_open_reduced
  obtain ⟨U', hU', ⟨g, hg⟩, hUgood⟩ := M1.exists_open_good hnorm hdim (hUred f hf)
  have hG := M1.toSheafModel.isZariskiOpen_goodPairs hnorm hdim
  obtain ⟨T, hT, hT0, hTP⟩ := exists_open_tuple (κ := κ) m U hU ⟨f, hf⟩ _ hG ⟨(f, g), hUgood g hg⟩
  refine ⟨T, hT, hT0, fun v hv => ⟨fun i => ?_, ?_⟩⟩
  · rw [pkgW_of_pos hmodel le_rfl]
    exact M1.inSweep_of_isReducedMember hnorm hdim (hUred _ ((hTP v hv).1 i))
  · rw [pkgW_of_pos hmodel hm]
    refine (hmodel m hm).inSweep_of_isReducedMember hnorm hdim ?_
    exact SheafModel.isReducedMember_prod (E := D) hnorm hc (hD.smul le_rfl) (hD.smul hm) hm (hmodel m hm).toSheafModel M1.toSheafModel v
      (fun i => hUred _ ((hTP v hv).1 i)) (fun i j hij => (hTP v hv).2 i j hij)

end KLOS

end
