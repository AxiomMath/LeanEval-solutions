module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Map
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Leaf.ParamCurve.Divisor
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.LinearSystems.SheafODLocPrinc

set_option maxSynthPendingDepth 3

/-!
# Orders along vertical prime divisors of functions from the parameter curve

If `placeRing t = F ∩ 𝒪_{X,Z}` then `ord_Z (ι b) = e_Z · ord_t b` with `e_Z = fibreMult F Z > 0`;
if `placeRing generic = F ∩ 𝒪_{X,Z}` (the divisor `Z` is horizontal) then `ord_Z (ι b) = 0`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.Pencil.ParamCurve

open KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f] {F : PencilField f} (M : Model f F)

/-- For `b ≠ 0`: `b` is a unit-or-integral at `t` iff `ι b` is integral along `Z`. -/
theorem nonneg_iff {Z : CodimOne X} {t : M.Γ} (ht : Order.coheight t = 1)
    (hs : placeRing f M t = pRing f F Z.1) {b : M.Γ.functionField} (hb : b ≠ 0) :
    0 ≤ X.ord (M.ιRing b) Z.1 ↔ 0 ≤ M.Γ.ord b t := by
  have hι0 : M.ιRing b ≠ 0 := by simpa using hb
  rw [← Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord Z.2 hι0,
    ← Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord ht hb]
  constructor
  · intro h
    have : M.ιRing b ∈ pRing f F Z.1 := ⟨M.ιRing_mem b, h⟩
    rw [← hs] at this
    obtain ⟨c, hc, hcb⟩ := this
    rwa [← M.ιRing.injective hcb]
  · intro h
    have : M.ιRing b ∈ placeRing f M t := ⟨b, h, rfl⟩
    rw [hs] at this
    exact this.2

/-- If `F ⊂ 𝒪_{X,Z}` (the divisor `Z` is horizontal) then `ι b` is a unit at `Z`. -/
theorem ord_ι_eq_zero_of_horizontal {Z : CodimOne X}
    (hs : pRing f F Z.1 = (letI := KLOS.functionFieldAlgebra f; F.toSubalgebra.toSubring))
    {b : M.Γ.functionField} (hb : b ≠ 0) : X.ord (M.ιRing b) Z.1 = 0 := by
  have hι0 : M.ιRing b ≠ 0 := by simpa using hb
  have hι0' : (M.ιRing b)⁻¹ ≠ 0 := inv_ne_zero hι0
  have h1 : M.ιRing b ∈ pRing f F Z.1 := by rw [hs]; exact M.ιRing_mem b
  have h2 : (M.ιRing b)⁻¹ ∈ pRing f F Z.1 := by
    rw [hs]
    letI := KLOS.functionFieldAlgebra f
    exact F.inv_mem (M.ιRing_mem b)
  have h1' := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord Z.2 hι0).1 h1.2
  have h2' := (Scheme.mem_range_algebraMap_stalk_iff_zero_le_ord Z.2 hι0').1 h2.2
  rw [ord_inv hι0] at h2'
  omega

/-- **Ramification.**  If `ι 𝒪_{Γ,t} = F ∩ 𝒪_{X,Z}` for a closed point `t`, then
`ord_Z (ι b) = e_Z · ord_t b` with `e_Z = fibreMult F Z > 0`. -/
theorem ord_ι_eq_of_closed {Z : CodimOne X} {t : CodimOne M.Γ}
    (hs : placeRing f M t.1 = pRing f F Z.1) :
    0 < (letI := KLOS.functionFieldAlgebra f; fibreMult F Z) ∧
      ∀ b : M.Γ.functionField, b ≠ 0 →
        X.ord (M.ιRing b) Z.1 =
          ((letI := KLOS.functionFieldAlgebra f; fibreMult F Z : ℕ) : ℤ) * M.Γ.ord b t.1 := by
  letI := KLOS.functionFieldAlgebra f
  letI := KLOS.functionFieldAlgebra M.gΓ
  have ht := t.2
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one t
  have hι : ∀ b : M.Γ.functionField, b ≠ 0 → M.ιRing b ≠ 0 := fun b hb => by simpa using hb
  set e : ℤ := X.ord (M.ιRing π) Z.1 with he
  have hunit : ∀ u : M.Γ.functionField, u ≠ 0 → M.Γ.ord u t.1 = 0 →
      X.ord (M.ιRing u) Z.1 = 0 := by
    intro u hu hord
    have a1 := (nonneg_iff M ht hs hu).2 (by omega)
    have b1 := (nonneg_iff M ht hs (inv_ne_zero hu)).2 (by rw [ord_inv hu]; omega)
    rw [map_inv₀, ord_inv (hι u hu)] at b1
    omega
  have hepos : 0 < e := by
    have a1 := (nonneg_iff M ht hs hπ0).2 (by omega)
    have h0 : e ≠ 0 := by
      intro h0
      have b1 := (nonneg_iff M ht hs (inv_ne_zero hπ0)).1 (by
        rw [map_inv₀, ord_inv (hι π hπ0)]; omega)
      rw [ord_inv hπ0] at b1
      omega
    omega
  have hmain : ∀ b : M.Γ.functionField, b ≠ 0 → X.ord (M.ιRing b) Z.1 = e * M.Γ.ord b t.1 := by
    intro b hb
    have hιπ : M.ιRing π ≠ 0 := hι π hπ0
    rcases le_or_gt 0 (M.Γ.ord b t.1) with hn | hn
    · obtain ⟨N, hN⟩ := Int.eq_ofNat_of_zero_le hn
      have hπN : π ^ N ≠ 0 := pow_ne_zero N hπ0
      have hu0 : b * (π ^ N)⁻¹ ≠ 0 := mul_ne_zero hb (inv_ne_zero hπN)
      have hu1 : M.Γ.ord (b * (π ^ N)⁻¹) t.1 = 0 := by
        rw [Scheme.ord_mul hb (inv_ne_zero hπN), ord_inv hπN, ord_pow' hπ0, hπ, hN]
        simp
      have hb' : b = π ^ N * (b * (π ^ N)⁻¹) := by field_simp
      have h1 := hunit _ hu0 hu1
      have h2 : X.ord (M.ιRing b) Z.1 = N * e := by
        conv_lhs => rw [hb']
        rw [map_mul, map_pow, Scheme.ord_mul (pow_ne_zero N hιπ) (hι _ hu0), ord_pow' hιπ, h1]
        simp [← he]
      rw [h2, hN]
      ring
    · set N : ℕ := (-M.Γ.ord b t.1).toNat with hNdef
      have hN : (N : ℤ) = - M.Γ.ord b t.1 := by rw [hNdef]; exact Int.toNat_of_nonneg (by omega)
      have hπN : π ^ N ≠ 0 := pow_ne_zero N hπ0
      have hu0 : b * π ^ N ≠ 0 := mul_ne_zero hb hπN
      have hu1 : M.Γ.ord (b * π ^ N) t.1 = 0 := by
        rw [Scheme.ord_mul hb hπN, ord_pow' hπ0, hπ, hN]
        ring
      have hb' : b = (b * π ^ N) * (π ^ N)⁻¹ := by field_simp
      have h1 := hunit _ hu0 hu1
      have h2 : X.ord (M.ιRing b) Z.1 = - (N * e) := by
        conv_lhs => rw [hb']
        rw [map_mul, map_inv₀, map_pow,
          Scheme.ord_mul (hι _ hu0) (inv_ne_zero (pow_ne_zero N hιπ)),
          ord_inv (pow_ne_zero N hιπ), ord_pow' hιπ, h1]
        simp [← he]
      rw [h2]
      have : M.Γ.ord b t.1 = - N := by omega
      rw [this]
      ring
  obtain ⟨eN, heN⟩ := Int.eq_ofNat_of_zero_le hepos.le
  have hfm : fibreMult F Z = eN := by
    unfold fibreMult
    apply le_antisymm
    · apply Nat.sInf_le
      refine ⟨by omega, M.ιRing π, ?_, hι π hπ0, ?_⟩
      · have : M.ιRing π ∈ (F.toSubalgebra) := M.ιRing_mem π
        exact this
      · rw [← he, heN]
    · apply le_csInf
      · exact ⟨eN, by omega, M.ιRing π, M.ιRing_mem π, hι π hπ0, by rw [← he, heN]⟩
      · rintro n ⟨hn, a, haF, ha0, han⟩
        have : a ∈ M.ι.range := by rw [M.range_ι]; exact haF
        obtain ⟨b, rfl⟩ := this
        have hb0 : b ≠ 0 := fun h => ha0 (by rw [h, map_zero])
        have h3 := hmain b hb0
        have h4 : (n : ℤ) = e * M.Γ.ord b t.1 := by rw [← han]; exact h3
        have h5 : 0 < M.Γ.ord b t.1 := by
          by_contra hneg
          push Not at hneg
          have : e * M.Γ.ord b t.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hepos.le hneg
          omega
        have : (eN : ℤ) ≤ n := by
          rw [h4, ← heN]
          nlinarith
        omega
  refine ⟨by rw [hfm]; omega, fun b hb => ?_⟩
  rw [hfm, ← heN]
  exact hmain b hb

end KLOS.Pencil.ParamCurve

end
