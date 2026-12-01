module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Local
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.LayerAProofs.Hartogs
public import StacksFrontier.AlgebraicGeometry.ProperSectionsGeom.ReducedSections
public import StacksFrontier.AlgebraicGeometry.AmplePowers.Basic

set_option maxSynthPendingDepth 3

/-!
# Layer A: sections with equal zero set differ by a unit

The three primitives of the Layer A argument (Hartogs extension, DVR comparison, global functions on
a proper reduced scheme) and their combination: if two global sections of an invertible module have the
same zero set `B`, disjoint from `Σ(Y)`, on a reduced proper `k`-scheme, then they differ by a global
unit (book 8.3.7 (1) / 8.3.10 (1)).

## Main results
* `KLOS.Lsim.exists_global_coeff` : Primitive 1 (Hartogs extension).
* `KLOS.Lsim.locDvd_total` : Primitive 2 (DVR comparison).
* `KLOS.Lsim.isUnit_of_isUnit_at_minPts` : Primitive 3 (global functions on a proper reduced scheme).
* `KLOS.Lsim.isUnit_of_smul_eq` : sections with the same zero set related by a global function differ by a unit.
* `KLOS.Lsim.assocSec_of_zeroSet_eq` : core of 8.3.7 (1) / 8.3.10 (1).

## References
* Stacks Project, Tag 0E9I.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Order

universe u

attribute [local instance] IsArtinianRing.fieldOfSubtypeIsMaximal

namespace KLOS.Lsim

variable {Y : Scheme.{u}}

variable (M : Y.Modules) [SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.2 M]

/-- **Primitive 1 (Hartogs extension).** If the zero set of `s₁` avoids `Σ(Y)` and `s₁` divides `s₂`
at every generic point of `Z(s₁)`, then `s₂ = r • s₁` globally (the quotient is regular off a
closed subset of `Z(s₁)` of codimension `≥ 2` along which `Y` is `S₂`; Stacks 0E9I). -/
theorem exists_global_coeff [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(M, ⊤))
    (h₁ : Disjoint (zeroSetOf M s₁) (Sigma Y))
    (hdiv : ∀ b, IsMinPt (zeroSetOf M s₁) b → LocDvd M s₁ s₂ b) :
    ∃ r : Γ(Y, ⊤), r • s₁ = s₂ := by
  let Good : Set Y := {x | ∃ V : Y.Opens, x ∈ V ∧ ∃ c : Γ(Y, V),
    c • M.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s₁ = M.presheaf.map (homOfLE le_top).op s₂}
  have hGoodOpen : IsOpen Good := by
    rw [isOpen_iff_forall_mem_open]
    intro x ⟨V, hxV, c, hc⟩
    exact ⟨V, fun y hy => ⟨V, hy, c, hc⟩, V.isOpen, hxV⟩
  let U : Y.Opens := ⟨Good, hGoodOpen⟩
  have hZclosed : IsClosed (zeroSetOf M s₁) := by
    rw [zeroSetOf_eq_supportSet']; exact Scheme.IdealSheafData.isClosed_supportSet _
  have hU : ∀ x : Y, x ∉ (U : Set Y) →
      DepthOK Y x ∧ (2 : ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x) := by
    intro x hxU
    have hxZ : x ∈ zeroSetOf M s₁ := by
      by_contra hx
      exact hxU (good_of_not_mem_zeroSet M s₁ s₂ hx)
    obtain ⟨b, hb, hbx⟩ := exists_isMinPt_specializes_of_mem _ hZclosed hxZ
    have hbne : b ≠ x := by
      rintro rfl
      exact hxU (hdiv b hb)
    have hxS : x ∉ Sigma Y := Set.disjoint_left.1 h₁ hxZ
    refine ⟨?_, ?_⟩
    · by_contra hd
      exact hxS (Or.inr (Or.inr hd))
    · obtain ⟨hd1, -⟩ := minPt_dim_one_regular M s₁ h₁ b hb
      rw [ringKrullDim_stalk_eq_coheight] at hd1 ⊢
      have hb1 : coheight b = 1 := by exact_mod_cast hd1
      have hlt : x < b := lt_of_le_not_ge (show x ≤ b from hbx) (fun h => hbne (hbx.antisymm h).eq)
      have hfin : coheight b < ⊤ := by rw [hb1]; exact ENat.one_lt_top
      have := coheight_strictAnti hlt hfin
      rw [hb1] at this
      exact_mod_cast Order.add_one_le_of_lt this
  obtain ⟨rU, hrU⟩ := glue_coeff M s₁ s₂ h₁ U fun x hx => by
    obtain ⟨V, hxV, c, hc⟩ := hx
    exact ⟨V, fun y hy => ⟨V, hy, c, hc⟩, hxV, c, hc⟩
  obtain ⟨R, hR⟩ := exists_ring_extension U hU rU
  refine ⟨R, ?_⟩
  apply (restriction_bijective_inv M U hU).1
  change M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (R • s₁) =
    M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s₂
  rw [map_smul_res M le_top R s₁, hR]
  exact hrU

/-- **Primitive 2 (DVR comparison).** At a generic point `b` of both zero sets (a regular
codimension-one point, so `𝒪_{Y,b}` is a DVR), one section divides the other. -/
theorem locDvd_total [IsReduced Y] [IsLocallyNoetherian Y] (s₁ s₂ : Γ(M, ⊤))
    (h₁ : Disjoint (zeroSetOf M s₁) (Sigma Y)) (h₂ : Disjoint (zeroSetOf M s₂) (Sigma Y))
    (b : Y) (hb₁ : IsMinPt (zeroSetOf M s₁) b) (hb₂ : IsMinPt (zeroSetOf M s₂) b) :
    LocDvd M s₁ s₂ b ∨ LocDvd M s₂ s₁ b := by
  obtain ⟨hd, hreg⟩ := minPt_dim_one_regular M s₁ h₁ b hb₁
  obtain ⟨ν, hν⟩ := exists_ord M b hd hreg
  have c₁ := coef_ne_zero M b s₁ h₁
  have c₂ := coef_ne_zero M b s₂ h₂
  rcases le_total (ν (coef M b s₁)) (ν (coef M b s₂)) with h | h
  · exact Or.inl (hν s₁ s₂ c₁ c₂ h)
  · exact Or.inr (hν s₂ s₁ c₂ c₁ h)

/-- **Primitive 3 (global functions on a proper reduced scheme).** If `Y` is reduced and proper
over a field and a global function `r` is a unit at every generic point, then `r` is a unit
(`Γ(Y, 𝒪)` is a finite reduced `k`-algebra, i.e. a product of fields). -/
theorem isUnit_of_isUnit_at_minPts {k : Type u} [Field k] [IsReduced Y] (g : Y ⟶ Spec (.of k))
    [IsProper g] (r : Γ(Y, ⊤)) (hr : ∀ y : Y, IsMinPt Set.univ y → y ∈ Y.basicOpen r) :
    IsUnit r := by
  letI : Algebra k Γ(Y, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  haveI : Module.Finite k Γ(Y, ⊤) :=
    Stacks.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k g
  haveI : IsArtinianRing Γ(Y, ⊤) := IsArtinianRing.of_finite k _
  haveI : _root_.IsReduced Γ(Y, ⊤) := inferInstance
  let φ := IsArtinianRing.equivPi Γ(Y, ⊤)
  by_contra hnu
  obtain ⟨I, hI⟩ : ∃ I, φ r I = 0 := by
    by_contra h
    push Not at h
    refine hnu ((MulEquiv.isUnit_map φ.toRingEquiv.toMulEquiv).1 ?_)
    rw [Pi.isUnit_iff]
    intro I
    exact isUnit_iff_ne_zero.2 (h I)
  classical
  set e : Γ(Y, ⊤) := φ.symm (Pi.single I 1) with he
  have he0 : e ≠ 0 := by
    intro h0
    have : φ e I = 1 := by rw [he]; simp
    rw [h0] at this
    simp at this
  have hre : r * e = 0 := by
    apply φ.injective
    rw [map_mul, map_zero, he, AlgEquiv.apply_symm_apply]
    ext J
    by_cases hJ : J = I
    · subst hJ; simp [hI]
    · simp [hJ]
  have hee : e * e = e := by
    apply φ.injective
    rw [map_mul, he, AlgEquiv.apply_symm_apply]
    ext J
    by_cases hJ : J = I
    · subst hJ; simp
    · simp [hJ]
  obtain ⟨y, hy⟩ : ∃ y : Y, (Y.presheaf.Γgerm y).hom e ≠ 0 := by
    by_contra h
    push Not at h
    exact he0 (TopCat.Presheaf.section_ext Y.sheaf ⊤ e 0 fun x hx => by
      rw [map_zero]; exact h x)
  set ge := (Y.presheaf.Γgerm y).hom e with hge
  have hge2 : ge * ge = ge := by rw [hge, ← map_mul, hee]
  have hge1 : ge = 1 := by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self ge with h | h
    · exact h.mul_left_cancel (by rw [mul_one]; exact hge2)
    · exfalso; apply hy
      have : ge * (1 - ge) = 0 := by rw [mul_sub, mul_one, hge2, sub_self]
      exact h.mul_left_eq_zero.1 this
  have hgr : (Y.presheaf.Γgerm y).hom r = 0 := by
    have : (Y.presheaf.Γgerm y).hom (r * e) = 0 := by rw [hre, map_zero]
    rwa [map_mul, ← hge, hge1, mul_one] at this
  have h0' : Y.presheaf.germ ⊤ y trivial r = Y.presheaf.germ ⊤ y trivial 0 := by
    rw [map_zero]; exact hgr
  obtain ⟨W, hyW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq Y.presheaf y _ _ _ _ h0'
  rw [map_zero] at hW
  obtain ⟨η, hη, hηy⟩ := exists_isMinPt_specializes y
  have hηW : η ∈ W := hηy.mem_open W.isOpen hyW
  have hunit := (Y.mem_basicOpen_top r η).1 (hr η hη)
  have hz : Y.presheaf.germ ⊤ η trivial r = 0 := by
    rw [← TopCat.Presheaf.germ_res_apply Y.presheaf (homOfLE le_top : W ⟶ ⊤) η hηW r]
    have e : iU = (homOfLE le_top : W ⟶ ⊤) := Subsingleton.elim _ _
    rw [← e, hW, map_zero]
  rw [hz] at hunit
  exact not_isUnit_zero hunit

theorem isUnit_of_smul_eq {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y] (g : Y ⟶ Spec (.of k))
    [IsProper g] (B : Set Y) (hSig : Disjoint B (Sigma Y)) {s₁ s₂ : Γ(M, ⊤)}
    (h₁ : zeroSetOf M s₁ = B) (h₂ : zeroSetOf M s₂ = B) (r : Γ(Y, ⊤)) (hr : r • s₁ = s₂) :
    IsUnit r := by
  refine isUnit_of_isUnit_at_minPts g r fun y hy => ?_
  have hyB : y ∉ B := fun h => Set.disjoint_left.1 hSig h
    (Or.inl ((ringKrullDim_stalk_eq_zero_iff y).2 hy))
  have : y ∈ Stacks.Ample.nonvanishingLocus M s₂ := by
    by_contra h; exact hyB (h₂ ▸ h)
  rw [← hr, Stacks.Ample.nonvanishingLocus_smul] at this
  exact this.1

/-- **Core of 8.3.7 (1) / 8.3.10 (1).** -/
theorem assocSec_of_zeroSet_eq {k : Type u} [Field k] [IsReduced Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ Spec (.of k)) [IsProper g] (B : Set Y) (hirr : IsIrreducible B)
    (hSig : Disjoint B (Sigma Y)) (hB : IsClosed B) {s₁ s₂ : Γ(M, ⊤)}
    (h₁ : zeroSetOf M s₁ = B) (h₂ : zeroSetOf M s₂ = B) : AssocSec M s₁ s₂ := by
  obtain ⟨b, hb⟩ := QuasiSober.sober hirr hB
  have hmin : ∀ b', IsMinPt B b' ↔ b' = b := by
    intro b'
    constructor
    · rintro ⟨hb', hm⟩
      exact ((hm b hb.mem (hb.specializes hb')).symm)
    · rintro rfl
      exact ⟨hb.mem, fun z hz hzb => (hzb.antisymm (hb.specializes hz)).eq⟩
  have hd₁ : Disjoint (zeroSetOf M s₁) (Sigma Y) := h₁ ▸ hSig
  have hd₂ : Disjoint (zeroSetOf M s₂) (Sigma Y) := h₂ ▸ hSig
  have hb₁ : IsMinPt (zeroSetOf M s₁) b := by rw [h₁]; exact (hmin b).2 rfl
  have hb₂ : IsMinPt (zeroSetOf M s₂) b := by rw [h₂]; exact (hmin b).2 rfl
  rcases locDvd_total M s₁ s₂ hd₁ hd₂ b hb₁ hb₂ with h | h
  · obtain ⟨r, hr⟩ := exists_global_coeff M s₁ s₂ hd₁ fun b' hb' => by
      rw [h₁, hmin] at hb'; exact hb' ▸ h
    exact ⟨(isUnit_of_smul_eq M g B hSig h₁ h₂ r hr).unit, hr.symm⟩
  · obtain ⟨r, hr⟩ := exists_global_coeff M s₂ s₁ hd₂ fun b' hb' => by
      rw [h₂, hmin] at hb'; exact hb' ▸ h
    have hu := isUnit_of_smul_eq M g B hSig h₂ h₁ r hr
    refine ⟨hu.unit⁻¹, ?_⟩
    rw [← hr, smul_smul]
    simp

end KLOS.Lsim

end
