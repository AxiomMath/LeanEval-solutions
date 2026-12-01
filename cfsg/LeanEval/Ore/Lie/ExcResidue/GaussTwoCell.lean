module

public import CFSG.Adapters.TauCetiExceptional.BigCellBruhat

/-! Variant of `exists_bigCellMat_eq_natMat` keeping the torus factor in `torusGroup`. -/

public noncomputable section

namespace CFSG.LeanEval.Ore.ExcResidue

open CFSG.TauCetiBridge.BigCell CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LieType.Steinberg.Adjoint CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag}

theorem exists_vtu_eq
    {K : Type} [Field K] {z : ModGL τ K}
    (hz : z ∈ adjointGroup τ K) (hΔ : bigCellDet (natMat τ K z) ≠ 0) :
    ∃ v ∈ negUnipotent τ K, ∃ t ∈ torusGroup τ K, ∃ u ∈ posUnipotent τ K, z = v * t * u := by
  have hBS := triangular_borel_structure.{0, 0} τ K
  have hnz : nLong K * z ∈ (adjointGroup τ K : Set (ModGL τ K)) :=
    mul_mem (canonicalRep_mem_adjointGroup _ K _) hz
  rw [adjointGroup_eq_iUnion_bruhatCell] at hnz
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hnz
  obtain ⟨b, hb, b', hb', hbb⟩ := mem_bruhatCell.1 hw
  have hz' : z = (nLong K)⁻¹ * b * canonicalRep (coxeterSystem τ) K w * b' := by
    rw [mul_assoc, mul_assoc, ← mul_assoc b, hbb, inv_mul_cancel_left]
  have hTU : ∀ x ∈ borelGroup τ K, ∃ t ∈ torusGroup τ K, ∃ u ∈ posUnipotent τ K, t * u = x := by
    intro x hx
    have hx' : x ∈ (borelGroup τ K : Set (ModGL τ K)) := hx
    rw [hBS.2.2.2.2.1] at hx'
    obtain ⟨t, ht, u, hu, e⟩ := Set.mem_mul.1 hx'
    exact ⟨t, ht, u, hu, e⟩
  obtain ⟨t₁, ht₁, u₁, hu₁, rfl⟩ := hTU b hb
  obtain ⟨t₂, ht₂, u₂, hu₂, rfl⟩ := hTU b' hb'
  have hN : nLong K ∈ Subgroup.normalizer (torusGroup τ K : Set (ModGL τ K)) :=
    (canonical_weyl_root_transport τ K).2.2 (longest τ)
  have ht₁' : (nLong K)⁻¹ * t₁ * nLong K ∈ torusGroup τ K := by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hN) t₁).1 ht₁
    rwa [inv_inv] at this
  by_cases hww : w = longest τ
  · subst hww
    have hu₁' : t₁ * u₁ * t₁⁻¹ ∈ posUnipotent τ K :=
      (Subgroup.mem_normalizer_iff.1 (hBS.2.2.1 ht₁) u₁).1 hu₁
    have : canonicalRep (coxeterSystem τ) K (longest τ) = nLong K := rfl
    rw [this] at hz'
    refine ⟨(nLong K)⁻¹ * (t₁ * u₁ * t₁⁻¹) * nLong K, conj_mem_negUnipotent hu₁',
      ((nLong K)⁻¹ * t₁ * nLong K) * t₂, mul_mem ht₁' ht₂, u₂, hu₂, ?_⟩
    rw [hz']
    group
  · exfalso
    apply hΔ
    have hmaps := ((mapsRootLines_canonicalRep (R := K) (longest τ)).inv).mul
      (mapsRootLines_canonicalRep (R := K) w)
    have hne : (longest τ)⁻¹ * w ≠ 1 := fun e => hww (inv_mul_eq_one.1 e).symm
    have hzf : (z : Module.End K (RootModule τ K)) =
        ((((nLong K)⁻¹ * t₁ * nLong K) * ((nLong K)⁻¹ * u₁ * nLong K) :
          (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) *
        ((((nLong K)⁻¹ * canonicalRep (coxeterSystem τ) K w) :
          (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) *
        (((t₂ * u₂) : (Module.End K (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) := by
      rw [← Units.val_mul, ← Units.val_mul, hz']
      congr 1
      group
    have hL : ∀ i j, i < j → natMat τ K ((((nLong K)⁻¹ * t₁ * nLong K) *
        ((nLong K)⁻¹ * u₁ * nLong K) : (Module.End K (RootModule τ K))ˣ) :
          Module.End K (RootModule τ K)) i j = 0 := by
      intro i j hij
      rw [Units.val_mul, map_mul]
      exact lower_diag_mul (natMat_torusGroup ht₁')
        (natMat_negUnipotent (conj_mem_negUnipotent hu₁)).2 i j hij
    apply bigCellDet_eq_zero_of_leadMinor_kPos
    rw [hzf, map_mul, map_mul, leadMinor_mul_mul hL (natMat_borel_upper hb'),
      leadMinor_kPos_eq_zero hmaps hne, mul_zero, zero_mul]

end CFSG.LeanEval.Ore.ExcResidue
