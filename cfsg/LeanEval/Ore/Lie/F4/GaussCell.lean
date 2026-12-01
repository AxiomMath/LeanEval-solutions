module

public import LeanEval.Ore.Lie.F4.GaussBruhat
public import LeanEval.Ore.Lie.F4.GaussStep1
public import CFSG.LieType.Chevalley.BruhatCellFactorization

/-!
# `exists_unip_mul_rep_cell`, without any field-size hypothesis

`n_w ∈ R(w) ⊆ R(w0) R(w0) = B n0 B n0 B`, and `n0 B n0 ⊆ B⁻ · T`, so a unipotent translate of
`n_w` lies in `T · U⁻ · B`.
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.Chev

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge.BigCell
open scoped Pointwise

variable {τ : Tag} {K : Type} [Field K]

theorem bigCellDet_natMat_negUnipotent {v : ModGL τ K} (hv : v ∈ negUnipotent τ K) :
    bigCellDet (natMat τ K (v : Module.End K (RootModule τ K))) ≠ 0 := by
  rw [bigCellDet, Finset.prod_ne_zero_iff]
  intro i _
  exact (isUnit_leadMinor_lower (natMat_negUnipotent hv).2 (natMat_inv_mul v) _).ne_zero

theorem exists_unip_mul_rep_cell_all (w : WeylGroup τ) :
    ∃ u ∈ posUnipotent τ K,
      bigCellDet (natMat τ K ((u * canonicalRep (coxeterSystem τ) K w : ModGL τ K) :
        Module.End K (RootModule τ K))) ≠ 0 := by
  have hBS := triangular_borel_structure.{0, 0} τ K
  have hw : canonicalRep (coxeterSystem τ) K w ∈
      bruhatCell τ K (longest τ) * bruhatCell τ K (longest τ) :=
    R_sub_longest_mul_longest w (canonicalRep_mem_bruhatCell w)
  obtain ⟨r1, hr1, r2, hr2, hr⟩ := hw
  obtain ⟨b1, hb1, b1', hb1', rfl⟩ := mem_bruhatCell.1 hr1
  obtain ⟨b2, hb2, b2', hb2', rfl⟩ := mem_bruhatCell.1 hr2
  set n0 := canonicalRep (coxeterSystem τ) K (longest τ) with hn0
  have hTU : ∀ x ∈ borelGroup τ K, ∃ t ∈ torusGroup τ K, ∃ u ∈ posUnipotent τ K, x = t * u := by
    intro x hx
    have hx' : x ∈ (borelGroup τ K : Set (ModGL τ K)) := hx
    rw [hBS.2.2.2.2.1] at hx'
    obtain ⟨t, ht, u, hu, e⟩ := Set.mem_mul.1 hx'
    exact ⟨t, ht, u, hu, e.symm⟩
  have hUT : ∀ x ∈ borelGroup τ K, ∃ u ∈ posUnipotent τ K, ∃ t ∈ torusGroup τ K, x = u * t := by
    intro x hx
    have hx' : x ∈ (borelGroup τ K : Set (ModGL τ K)) := hx
    rw [hBS.2.2.2.2.2.1] at hx'
    obtain ⟨u, hu, t, ht, e⟩ := Set.mem_mul.1 hx'
    exact ⟨u, hu, t, ht, e.symm⟩
  obtain ⟨t2, ht2, u2, hu2, he2⟩ := hTU _ (mul_mem hb1' hb2)
  obtain ⟨u1, hu1, t1, ht1, he1⟩ := hUT _ hb1
  -- n0 t2 n0⁻¹ ∈ torus
  have ht' : n0 * t2 * n0⁻¹ ∈ torusGroup τ K :=
    (Subgroup.mem_normalizer_iff.1 (canonicalRep_mem_normalizer (longest τ)) t2).1 ht2
  -- n0 u2 n0⁻¹ ∈ negUnipotent
  have hu2' : u2 ∈ rootSpan τ K (inversionSet (longest τ)) := by
    rw [(reversesSigns_longest τ).inversionSet_eq]; exact hu2
  have hv : n0 * u2 * n0⁻¹ ∈ negUnipotent τ K := canonicalRep_conj_mem_negUnipotent hu2'
  -- n0 * n0 ∈ torus
  obtain ⟨k, hk, hkk⟩ := canonicalRep_mul_mem (R := K) (τ := τ) (longest τ) (longest τ)
  obtain ⟨-, hsq, -⟩ := longest_facts τ
  rw [hsq, canonicalRep_one, mul_one] at hkk
  have hkk' : n0 * n0 = k := hkk
  refine ⟨u1⁻¹, inv_mem hu1, ?_⟩
  have e : u1⁻¹ * canonicalRep (coxeterSystem τ) K w =
      (t1 * (n0 * t2 * n0⁻¹)) * (n0 * u2 * n0⁻¹) * (k * b2') := by
    rw [← hr, he1]
    have : (b1' * b2) = t2 * u2 := he2
    calc u1⁻¹ * (u1 * t1 * n0 * b1' * (b2 * n0 * b2')) = t1 * n0 * (b1' * b2) * n0 * b2' := by group
      _ = t1 * n0 * (t2 * u2) * n0 * b2' := by rw [this]
      _ = _ := by rw [← hkk']; group
  rw [e]
  exact bigCellDet_ne_zero_torus_mul_borel (mul_mem ht1 ht')
    (mul_mem (torusGroup_le_borelGroup hk) hb2') (bigCellDet_natMat_negUnipotent hv)

/-- STEP 1 (proved, all fields), explicit form: no field-size hypothesis. -/
theorem exists_conj_bigCellDet_ne_all (K : Type) [Field K] [Finite K]
    (g : adjointGroup τ K) (hg : g ∉ Subgroup.center (adjointGroup τ K)) :
    ∃ k : adjointGroup τ K,
      bigCellDet (natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K))) ≠ 0 := by
  obtain ⟨u, hu, hne⟩ := exists_unip_mul_cell (fun w => exists_unip_mul_rep_cell_all w) g.2
  have huG : u ∈ adjointGroup τ K := posUnipotent_le_adjointGroup hu
  refine ⟨⟨u, huG⟩, ?_⟩
  have := bigCellDet_ne_zero_torus_mul_borel (t := 1) (m := u * g.1) (b := u⁻¹) (one_mem _)
    (le_sup_right (a := torusGroup τ K) (b := posUnipotent τ K) (inv_mem hu)) hne
  simpa [mul_assoc] using this

/-- STEP 1 (proved, all fields). -/
theorem exists_conj_bigCellDet_ne' :
    ∃ q₀ : ℕ, ∀ (K : Type) [Field K] [Finite K], q₀ ≤ Nat.card K →
      ∀ g : adjointGroup τ K, g ∉ Subgroup.center (adjointGroup τ K) →
        ∃ k : adjointGroup τ K,
          bigCellDet (natMat τ K ((k * g * k⁻¹ : adjointGroup τ K).1 : Module.End K (RootModule τ K))) ≠ 0 :=
  ⟨0, fun K _ _ _ g hg => exists_conj_bigCellDet_ne_all K g hg⟩

end CFSG.LeanEval.Ore.Chev
