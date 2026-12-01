module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCurve
public import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankIdeal2

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Ideal-sheaf and zero-set facts for the members of a pencil

Helpers for `fibre_relation` and `rankOneData_of_fibre` (`PencilRank.lean`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] {K : Type u} [Field K]
  (gS : S ⟶ Spec (.of K))
  (L : S.Modules) [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  (s₀ s₁ : Γ(L, ⊤))

theorem nvl_algebraMap_smul (M : S.Modules) (u : K) (hu : u ≠ 0) (s : Γ(M, ⊤)) :
    Stacks.Ample.nonvanishingLocus M (algebraMapΓ gS u • s) = Stacks.Ample.nonvanishingLocus M s := by
  have hu' : IsUnit (algebraMapΓ gS u) := (IsUnit.mk0 u hu).map _
  have h := Stacks.Ample.nonvanishingLocus_smul M (algebraMapΓ gS u) s
  rw [S.basicOpen_of_isUnit hu'] at h
  simpa using h

theorem nvl_smul_sub (M : S.Modules) (u : K) (s : Γ(M, ⊤)) :
    Stacks.Ample.nonvanishingLocus M (algebraMapΓ gS u • s) ⊆ Stacks.Ample.nonvanishingLocus M s := by
  rw [Stacks.Ample.nonvanishingLocus_smul]; exact Set.inter_subset_right

theorem nvl_lin (a b : K) (s t : Γ(L, ⊤)) :
    Stacks.Ample.nonvanishingLocus L (algebraMapΓ gS a • s + algebraMapΓ gS b • t) ⊆
      Stacks.Ample.nonvanishingLocus L s ∪ Stacks.Ample.nonvanishingLocus L t := by
  intro x hx
  rcases Stacks.Ample.nonvanishingLocus_add_subset L _ _ hx with h | h
  · exact Or.inl (nvl_smul_sub gS L a s h)
  · exact Or.inr (nvl_smul_sub gS L b t h)

/-- `Z(s₀) ∩ Z(s₁) ⊆ Z(s₀ + u s₁)`. -/
theorem zeroSetOf_pencil_base (u : K) :
    zeroSetOf L s₀ ∩ zeroSetOf L s₁ ⊆ zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) := by
  rintro x ⟨h0, h1⟩ h
  have h' := nvl_lin gS L 1 u s₀ s₁ (by simpa [KLOS.pencilSec] using h)
  rcases h' with h' | h'
  · exact h0 h'
  · exact h1 h'

/-- For `u ≠ u'`: `Z(s_u) ∩ Z(s_{u'}) = Z(s₀) ∩ Z(s₁)` (here `s_u = s₀ + u s₁`). -/
theorem zeroSetOf_pencil_inter (u u' : K) (h : u ≠ u') :
    zeroSetOf L (KLOS.pencilSec L s₀ s₁ u gS) ∩ zeroSetOf L (KLOS.pencilSec L s₀ s₁ u' gS) =
      zeroSetOf L s₀ ∩ zeroSetOf L s₁ :=
  by
  refine Set.Subset.antisymm ?_ (Set.subset_inter (zeroSetOf_pencil_base gS L s₀ s₁ u)
    (zeroSetOf_pencil_base gS L s₀ s₁ u'))
  rintro x ⟨hu1, hu2⟩
  have hd : u - u' ≠ 0 := sub_ne_zero.2 h
  have hd' : u' - u ≠ 0 := sub_ne_zero.2 h.symm
  constructor
  · -- s₀ = (u'-u)⁻¹ (u' s_u - u s_u')
    intro hx
    have e : algebraMapΓ gS (u' - u)⁻¹ • (algebraMapΓ gS u' • KLOS.pencilSec L s₀ s₁ u gS +
        algebraMapΓ gS (-u) • KLOS.pencilSec L s₀ s₁ u' gS) = s₀ := by
      have k : algebraMapΓ gS (u' - u)⁻¹ * (algebraMapΓ gS u' - algebraMapΓ gS u) = 1 := by
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ hd', map_one]
      simp only [KLOS.pencilSec, map_neg]
      have k' : s₀ = (algebraMapΓ gS (u' - u)⁻¹ * (algebraMapΓ gS u' - algebraMapΓ gS u)) • s₀ := by
        rw [k, one_smul]
      conv_rhs => rw [k']
      module
    rw [← e, nvl_algebraMap_smul gS L _ (inv_ne_zero hd')] at hx
    rcases nvl_lin gS L _ _ _ _ hx with h | h
    · exact hu1 h
    · exact hu2 h
  · intro hx
    have e : algebraMapΓ gS (u - u')⁻¹ • (KLOS.pencilSec L s₀ s₁ u gS +
        algebraMapΓ gS (-1) • KLOS.pencilSec L s₀ s₁ u' gS) = s₁ := by
      have k : algebraMapΓ gS (u - u')⁻¹ * (algebraMapΓ gS u - algebraMapΓ gS u') = 1 := by
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ hd, map_one]
      simp only [KLOS.pencilSec, map_neg, map_one]
      have k' : s₁ = (algebraMapΓ gS (u - u')⁻¹ * (algebraMapΓ gS u - algebraMapΓ gS u')) • s₁ := by
        rw [k, one_smul]
      conv_rhs => rw [k']
      module
    rw [← e, nvl_algebraMap_smul gS L _ (inv_ne_zero hd)] at hx
    rcases nvl_lin gS L 1 (-1) _ _ (by rw [map_one, one_smul]; exact hx) with h | h
    · exact hu1 h
    · exact hu2 h


/-- **Leaf A3.**  For `u ≠ 0`, `u' ≠ u`: the ideal sheaves of `C_{u'}` and of `Z(s₀)` pull back to the
same ideal sheaf on the member `C_u` (because on `C_u` the sections `s_{u'}` and `s₀` differ by
the unit `1 - u'/u`: `s_{u'} = (1 - u'/u) s₀ + (u'/u) s_u`). -/
theorem comap_zeroScheme_pencil_eq (u u' : K) (hu : u ≠ 0) (hne : u' ≠ u) :
    (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u' gS)).comap (memι gS L s₀ s₁ u) =
      (Stacks.Chow.zeroSchemeOfSection S L s₀).comap (memι gS L s₀ s₁ u) := by
  set a := algebraMapΓ gS
  have hbot : (Stacks.Chow.zeroSchemeOfSection S L (KLOS.pencilSec L s₀ s₁ u gS)).comap
      (memι gS L s₀ s₁ u) = ⊥ :=
    (Stacks.Divisors.comap_eq_bot_iff_le _ _).2 le_rfl
  have hmono : ∀ {I J : S.IdealSheafData}, I ≤ J →
      I.comap (memι gS L s₀ s₁ u) ≤ J.comap (memι gS L s₀ s₁ u) := fun {I J} h =>
    (Scheme.IdealSheafData.map_gc (memι gS L s₀ s₁ u)).monotone_l h
  have hsup := fun (I J : S.IdealSheafData) =>
    (Scheme.IdealSheafData.map_gc (memι gS L s₀ s₁ u)).l_sup (a₁ := I) (a₂ := J)
  have hr : (1 : K) - u' / u ≠ 0 := by
    intro h
    apply hne
    have h' : u' / u = 1 := (sub_eq_zero.1 h).symm
    exact (div_eq_one_iff_eq hu).1 h'
  refine le_antisymm ?_ ?_
  · have h1 : KLOS.pencilSec L s₀ s₁ u' gS = a (1 - u' / u) • s₀ + a (u' / u) • KLOS.pencilSec L s₀ s₁ u gS := by
      have e1 : a (u' / u) * a u = a u' := by rw [← map_mul, div_mul_cancel₀ _ hu]
      simp only [KLOS.pencilSec, map_sub, map_one]
      rw [← e1]
      module
    have := hmono (h1 ▸ zeroScheme_lin_le L (a (1 - u' / u)) (a (u' / u)) s₀ (KLOS.pencilSec L s₀ s₁ u gS))
    rw [hsup, hbot, sup_bot_eq] at this
    exact this
  · have h2 : s₀ = a (1 - u' / u)⁻¹ • KLOS.pencilSec L s₀ s₁ u' gS +
        a (-(u' / u) * (1 - u' / u)⁻¹) • KLOS.pencilSec L s₀ s₁ u gS := by
      have e1 : a (u' / u) * a u = a u' := by rw [← map_mul, div_mul_cancel₀ _ hu]
      have k : a (1 - u' / u)⁻¹ * (1 - a (u' / u)) = 1 := by
        rw [← map_one a, ← map_sub, ← map_mul, inv_mul_cancel₀ hr, map_one]
      simp only [KLOS.pencilSec, map_mul, map_neg]
      rw [← e1]
      have k' : s₀ = (a (1 - u' / u)⁻¹ * (1 - a (u' / u))) • s₀ := by rw [k, one_smul]
      conv_lhs => rw [k']
      module
    have hle := zeroScheme_lin_le L (a (1 - u' / u)⁻¹) (a (-(u' / u) * (1 - u' / u)⁻¹))
      (KLOS.pencilSec L s₀ s₁ u' gS) (KLOS.pencilSec L s₀ s₁ u gS)
    rw [← h2] at hle
    have := hmono hle
    rw [hsup, hbot, sup_bot_eq] at this
    exact this

end

end KLOS.Lsim.Dense.Rk

end
