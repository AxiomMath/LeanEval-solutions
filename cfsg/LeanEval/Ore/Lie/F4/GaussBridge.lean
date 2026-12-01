module

public import LeanEval.Ore.Lie.F4.GaussIter
public import CFSG.Adapters.TauCetiExceptional.BigCellBruhat

/-!
# Bridging `bigCellMat` data to the group-level Gauss decomposition
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

variable {τ : Tag} {K : Type} [Field K]

/-- Group-level big cell decomposition of an element of the adjoint group, with torus part in
`torusGroup`. -/
theorem cell_decomp_torus {z : ModGL τ K} (hz : z ∈ adjointGroup τ K)
    (hΔ : bigCellDet (natMat τ K (z : Module.End K (RootModule τ K))) ≠ 0) :
    ∃ t ∈ torusGroup τ K, ∃ cm cp : Fin (nPos τ) → K,
      z = (nLong K)⁻¹ * uProd K cm * nLong K * t * uProd K cp := by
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
    have hbij := (positive_root_collection τ K).2 (posRootEnum τ) (posRootEnum_injective τ)
      (range_posRootEnum τ)
    obtain ⟨cm, -, hcm⟩ := hbij.2.2 hu₁'
    obtain ⟨cp, -, hcp⟩ := hbij.2.2 hu₂
    refine ⟨(nLong K)⁻¹ * t₁ * nLong K * t₂, mul_mem ht₁' ht₂, cm, cp, ?_⟩
    have e1 : uProd K cm = t₁ * u₁ * t₁⁻¹ := hcm
    have e2 : uProd K cp = u₂ := hcp
    rw [e1, e2, hz']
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


theorem charDiag_ones : (charDiag (τ := τ) (R := K) (fun _ => 1)) = 1 := by
  ext i j
  simp [charDiag, Matrix.diagonal_apply, Matrix.one_apply]

/-- If `bigCellMat cm a cp = natMat g` with `g` in the adjoint group, the torus part lies in
the coroot torus. -/
theorem torus_mem_of_cell {g : ModGL τ K} (hg : g ∈ adjointGroup τ K)
    {cm cp : Fin (nPos τ) → K} {a : Fin τ.rank → Kˣ}
    (h : bigCellMat cm a cp = natMat τ K (g : Module.End K (RootModule τ K))) :
    rootDiagUnit τ a ∈ torusGroup τ K := by
  have hΔ : bigCellDet (natMat τ K (g : Module.End K (RootModule τ K))) ≠ 0 := by
    rw [← h]; exact (isUnit_bigCellDet_bigCellMat cm a cp).ne_zero
  obtain ⟨t, ht, cm', cp', hz⟩ := cell_decomp_torus hg hΔ
  have hL1 := isLDU_bigCellMat cm a cp
  have hL2 : IsLDU (natMat τ K (((nLong K)⁻¹ * uProd K cm' * nLong K : (Module.End K
      (RootModule τ K))ˣ) : Module.End K (RootModule τ K))) (natMat τ K (t : Module.End K
      (RootModule τ K))) (natMat τ K (uProd K cp' : Module.End K (RootModule τ K))) :=
    ⟨(natMat_negUnipotent (conj_mem_negUnipotent (uProd_mem_posUnipotent cm'))).1,
     (natMat_negUnipotent (conj_mem_negUnipotent (uProd_mem_posUnipotent cm'))).2,
     fun i j hij => natMat_torusGroup ht i j hij,
     (natMat_posUnipotent (uProd_mem_posUnipotent cp')).1,
     (natMat_posUnipotent (uProd_mem_posUnipotent cp')).2⟩
  have hM2 : natMat τ K (g : Module.End K (RootModule τ K)) =
      natMat τ K (((nLong K)⁻¹ * uProd K cm' * nLong K : (Module.End K
      (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) * natMat τ K (t : Module.End K
      (RootModule τ K)) * natMat τ K (uProd K cp' : Module.End K (RootModule τ K)) := by
    rw [hz]
    simp only [Units.val_mul, map_mul]
  have hM1 : natMat τ K (g : Module.End K (RootModule τ K)) =
      natMat τ K (((nLong K)⁻¹ * uProd K cm * nLong K : (Module.End K
      (RootModule τ K))ˣ) : Module.End K (RootModule τ K)) * charDiag a *
        natMat τ K (uProd K cp : Module.End K (RootModule τ K)) := h.symm
  have hdiag : ∀ m : Fin (nLab τ), charDiag a m m = natMat τ K (t : Module.End K (RootModule τ K)) m m := by
    intro m
    have e1 := hL1.leadMinor_succ m
    have e2 := hL2.leadMinor_succ m
    rw [← hM1] at e1
    rw [← hM2] at e2
    have hne : leadMinor (natMat τ K (g : Module.End K (RootModule τ K))) m.val ≠ 0 := by
      rw [hM1, hL1.leadMinor_eq]
      refine (IsUnit.prod_iff.2 fun i _ => ?_).ne_zero
      rw [charDiag, Matrix.diagonal_apply_eq]
      exact Units.isUnit _
    have := e1.symm.trans e2
    exact mul_left_cancel₀ hne this
  have hmat : natMat τ K (rootDiagUnit τ a : Module.End K (RootModule τ K)) =
      natMat τ K (t : Module.End K (RootModule τ K)) := by
    rw [natMat_rootDiagUnit]
    ext i j
    by_cases hij : i = j
    · subst hij; exact hdiag i
    · rw [charDiag, Matrix.diagonal_apply_ne _ hij, natMat_torusGroup ht i j hij]
  have : rootDiagUnit τ a = t := Units.ext ((natMat τ K).injective hmat)
  rw [this]; exact ht

/-- From `V' ∈ U⁻`, `U' ∈ U⁺` produce `bigCellMat` data with trivial torus. -/
theorem exists_bigCellMat_one {V U : ModGL τ K} (hV : V ∈ negUnipotent τ K)
    (hU : U ∈ posUnipotent τ K) :
    ∃ cm cp : Fin (nPos τ) → K, bigCellMat cm (fun _ => 1) cp =
      natMat τ K ((V * U : ModGL τ K) : Module.End K (RootModule τ K)) := by
  have hbij := (positive_root_collection τ K).2 (posRootEnum τ) (posRootEnum_injective τ)
    (range_posRootEnum τ)
  have hV' : nLong K * V * (nLong K)⁻¹ ∈ posUnipotent τ K := by
    have h := (canonical_weyl_root_transport τ K).1 (longest τ) {α | IsRoot τ α ∧ height α < 0}
      fun α hα => hα.1
    rw [image_longest_negRoots] at h
    have hmem : (MulAut.conj (nLong K)).toMonoidHom V ∈
        (rootSpan τ K {α | IsRoot τ α ∧ height α < 0}).map
          (MulAut.conj (nLong K)).toMonoidHom := Subgroup.mem_map_of_mem _ hV
    rw [h] at hmem
    exact hmem
  obtain ⟨cm, -, hcm⟩ := hbij.2.2 hV'
  obtain ⟨cp, -, hcp⟩ := hbij.2.2 hU
  refine ⟨cm, cp, ?_⟩
  have e1 : uProd K cm = nLong K * V * (nLong K)⁻¹ := hcm
  have e2 : uProd K cp = U := hcp
  rw [bigCellMat, charDiag_ones, mul_one, ← map_mul]
  congr 1
  rw [← Units.val_mul, e1, e2]
  congr 1
  group

end CFSG.LeanEval.Ore.Chev
