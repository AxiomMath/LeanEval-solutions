module

public import CFSG.Adapters.TauCetiExceptional.BigCellOp
public import CFSG.Adapters.TauCetiExceptional.BigCellBruhat
public import CFSG.LieType.Chevalley.ChevalleySplitBN

/-!
# Step 1 of the generic Gauss decomposition: reduction to Weyl representatives

Reduction (proved): if for every Weyl element `w` some `u ∈ posUnipotent` has
`bigCellDet (natMat (u * n_w)) ≠ 0`, then every `g ∈ adjointGroup` has a conjugate in the big
cell.  The remaining input `exists_unip_mul_rep_cell` is sorried.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.TauCetiBridge.BigCell CFSG.LieType.Chevalley

open scoped Pointwise

variable {τ : Tag} {K : Type} [Field K]

theorem leadMinor_one' {n : ℕ} (k : ℕ) : leadMinor (1 : Matrix (Fin n) (Fin n) K) k = 1 := by
  simp [leadMinor]

theorem isUnit_leadMinor_upper {n : ℕ} {U U' : Matrix (Fin n) (Fin n) K}
    (hU : ∀ i j, j < i → U i j = 0) (hU' : ∀ i j, j < i → U' i j = 0) (h : U * U' = 1) (k : ℕ) :
    IsUnit (leadMinor U k) := by
  have := leadMinor_mul_mul (L := 1) (M := U) (U := U') (fun i j hij => by
    simp [Matrix.one_apply, hij.ne]) hU' k
  rw [one_mul, h, leadMinor_one', one_mul] at this
  exact IsUnit.of_mul_eq_one _ this.symm

theorem isUnit_leadMinor_lower {n : ℕ} {L L' : Matrix (Fin n) (Fin n) K}
    (hL : ∀ i j, i < j → L i j = 0) (h : L * L' = 1) (k : ℕ) :
    IsUnit (leadMinor L k) := by
  have := leadMinor_mul_mul (L := L) (M := L') (U := 1) hL (fun i j hij => by
    simp [Matrix.one_apply, hij.ne']) k
  rw [mul_one, h, leadMinor_one', mul_one] at this
  exact IsUnit.of_mul_eq_one _ this.symm


theorem natMat_mul' (a b : ModGL τ K) :
    natMat τ K ((a * b : ModGL τ K) : Module.End K (RootModule τ K)) =
      natMat τ K (a : Module.End K (RootModule τ K)) * natMat τ K (b : Module.End K (RootModule τ K)) := by
  rw [Units.val_mul, map_mul]

theorem natMat_inv_mul (a : ModGL τ K) :
    natMat τ K (a : Module.End K (RootModule τ K)) * natMat τ K ((a⁻¹ : ModGL τ K) : Module.End K (RootModule τ K)) = 1 := by
  rw [← natMat_mul', mul_inv_cancel]; simp

/-- Left multiplication by the torus and right multiplication by the Borel preserve the big cell. -/
theorem bigCellDet_ne_zero_torus_mul_borel {t m b : ModGL τ K} (ht : t ∈ torusGroup τ K)
    (hb : b ∈ borelGroup τ K) (hm : bigCellDet (natMat τ K (m : Module.End K (RootModule τ K))) ≠ 0) :
    bigCellDet (natMat τ K ((t * m * b : ModGL τ K) : Module.End K (RootModule τ K))) ≠ 0 := by
  rw [natMat_mul', natMat_mul']
  have hbl : ∀ x ∈ borelGroup τ K, ∀ i j, j < i →
      natMat τ K (x : Module.End K (RootModule τ K)) i j = 0 := fun x hx i j h => natMat_borel_upper hx i j h
  have hd : ∀ x ∈ torusGroup τ K, ∀ i j, i ≠ j →
      natMat τ K (x : Module.End K (RootModule τ K)) i j = 0 := fun x hx i j h => natMat_torusGroup hx i j h
  rw [bigCellDet] at hm ⊢
  rw [Finset.prod_ne_zero_iff] at hm ⊢
  intro i hi
  have hbb : b⁻¹ ∈ borelGroup τ K := inv_mem hb
  have htt : t⁻¹ ∈ torusGroup τ K := inv_mem ht
  rw [leadMinor_mul_mul (fun i j hij => hd t ht i j hij.ne) (hbl b hb)]
  refine mul_ne_zero (mul_ne_zero ?_ (hm i hi)) ?_
  · exact (isUnit_leadMinor_lower (fun i j hij => hd t ht i j hij.ne) (natMat_inv_mul t) _).ne_zero
  · exact (isUnit_leadMinor_upper (hbl b hb) (hbl _ hbb) (natMat_inv_mul b) _).ne_zero


theorem exists_unip_mul_cell {K : Type} [Field K]
    (h : ∀ w : WeylGroup τ, ∃ u ∈ posUnipotent τ K,
        bigCellDet (natMat τ K ((u * canonicalRep (coxeterSystem τ) K w : ModGL τ K) :
          Module.End K (RootModule τ K))) ≠ 0)
    {g : ModGL τ K} (hg : g ∈ adjointGroup τ K) :
    ∃ u ∈ posUnipotent τ K,
      bigCellDet (natMat τ K ((u * g : ModGL τ K) : Module.End K (RootModule τ K))) ≠ 0 := by
  have hBS := triangular_borel_structure.{0, 0} τ K
  have hg' : g ∈ (adjointGroup τ K : Set (ModGL τ K)) := hg
  rw [adjointGroup_eq_iUnion_bruhatCell] at hg'
  obtain ⟨w, hw⟩ := Set.mem_iUnion.1 hg'
  obtain ⟨b, hb, b', hb', rfl⟩ := mem_bruhatCell.1 hw
  have hb2 : b ∈ (posUnipotent τ K : Set (ModGL τ K)) * (torusGroup τ K : Set (ModGL τ K)) := by
    rw [← hBS.2.2.2.2.2.1]; exact hb
  obtain ⟨u1, hu1, t1, ht1, rfl⟩ := Set.mem_mul.1 hb2
  obtain ⟨u2, hu2, hne⟩ := h w
  have hnorm := hBS.2.2.1 ht1
  have hu3 : t1 * u2 * t1⁻¹ ∈ posUnipotent τ K :=
    (Subgroup.mem_normalizer_iff.1 hnorm u2).1 hu2
  refine ⟨(t1 * u2 * t1⁻¹) * u1⁻¹, mul_mem hu3 (inv_mem hu1), ?_⟩
  have e : (t1 * u2 * t1⁻¹ * u1⁻¹) * (u1 * t1 * canonicalRep (coxeterSystem τ) K w * b') =
      t1 * (u2 * canonicalRep (coxeterSystem τ) K w) * b' := by group
  rw [e]
  exact bigCellDet_ne_zero_torus_mul_borel ht1 hb' hne

end CFSG.LeanEval.Ore.Chev
