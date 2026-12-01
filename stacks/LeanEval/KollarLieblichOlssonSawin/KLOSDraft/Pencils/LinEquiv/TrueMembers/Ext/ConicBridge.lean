module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.TrueMembers.Ext.ConicBasic

set_option maxSynthPendingDepth 3

/-!
# From order functions on the ambient field `K` to normalized places of the subfield `F`
-/

@[expose] public noncomputable section

open KLOS.TrueMembers

namespace KLOS.ConicExt

universe u v

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] (F : IntermediateField k K)

/-- Restriction of an order function on `K` to the subfield `F`. -/
def resF (v : K → ℤ) : F → ℤ := fun g => v (g : K)

variable {F}

theorem resF_isOrd {v : K → ℤ} (hv : IsOrd k v) : IsOrd k (resF F v) where
  mul := fun {a b} ha hb => hv.mul (by simpa using ha) (by simpa using hb)
  add := fun {a b} ha hb hab =>
    hv.add (by simpa using ha) (by simpa using hb)
      (fun h => hab (Subtype.ext (by simpa using h)))
  const := fun c hc => hv.const c hc

theorem ringOf_eq_image (v : K → ℤ) :
    ringOf F v = (Subtype.val : F → K) '' rset (resF F v) := by
  ext g
  constructor
  · rintro ⟨hgF, hg⟩
    refine ⟨⟨g, hgF⟩, ?_, rfl⟩
    rcases hg with hg | hg
    · left; exact Subtype.ext hg
    · right; exact hg
  · rintro ⟨g', hg', rfl⟩
    refine ⟨g'.2, ?_⟩
    rcases hg' with hg' | hg'
    · left; exact congrArg Subtype.val hg'
    · right; exact hg'

theorem ringOf_eq_ringOf_iff (v v' : K → ℤ) :
    ringOf F v = ringOf F v' ↔ rset (resF F v) = rset (resF F v') := by
  rw [ringOf_eq_image, ringOf_eq_image]
  exact (Set.image_injective.2 Subtype.val_injective).eq_iff

/-- `ringOf F v` is the valuation ring of the place `u` iff `rset (resF v) = rset u`. -/
def Rset (u : F → ℤ) : Set K := (Subtype.val : F → K) '' rset u

theorem ringOf_eq_Rset_iff (v : K → ℤ) (u : F → ℤ) :
    ringOf F v = Rset u ↔ rset (resF F v) = rset u := by
  rw [ringOf_eq_image, Rset]
  exact (Set.image_injective.2 Subtype.val_injective).eq_iff

theorem Rset_eq_iff (u u' : F → ℤ) : Rset u = Rset u' ↔ rset u = rset u' :=
  (Set.image_injective.2 Subtype.val_injective).eq_iff

theorem ringOf_eq_top_iff {v : K → ℤ} (hv : IsOrd k v) :
    ringOf F v = (F : Set K) ↔ ∀ g ∈ F, g ≠ 0 → v g = 0 := by
  constructor
  · intro h g hgF hg0
    have h1 : g ∈ ringOf F v := h ▸ hgF
    have h2 : g⁻¹ ∈ ringOf F v := h ▸ (F.inv_mem hgF)
    have e1 := h1.2.resolve_left hg0
    have e2 := h2.2.resolve_left (inv_ne_zero hg0)
    rw [hv.inv hg0] at e2
    omega
  · intro h
    ext g
    constructor
    · exact fun hg => hg.1
    · intro hgF
      refine ⟨hgF, ?_⟩
      by_cases hg0 : g = 0
      · left; exact hg0
      · right; rw [h g hgF hg0]

/-- A nontrivial `v` restricts to a positive multiple of a normalized place of `F`. -/
theorem exists_nplace_resF {v : K → ℤ} (hv : IsOrd k v) (hne : ringOf F v ≠ (F : Set K)) :
    ∃ (w : F → ℤ) (e : ℤ), NPlace k w ∧ 0 < e ∧ rset w = rset (resF F v) ∧
      ∀ g : F, g ≠ 0 → v (g : K) = e * w g := by
  have hnt : ∃ g : F, g ≠ 0 ∧ resF F v g ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    rw [ringOf_eq_top_iff hv]
    intro g hgF hg0
    exact hcon ⟨g, hgF⟩ (fun h => hg0 (congrArg Subtype.val h))
  obtain ⟨w, e, hw, he, hr, hwv⟩ := exists_nplace_of_isOrd (resF_isOrd hv) hnt
  exact ⟨w, e, hw, he, hr, hwv⟩

end KLOS.ConicExt

end
