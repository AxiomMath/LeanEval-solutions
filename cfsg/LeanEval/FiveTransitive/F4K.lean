module

public import LeanEval.FiveTransitive.F4J

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Chevalley.RootOps
  CFSG.LieType.Chevalley.ExceptionalCover
open scoped commutatorElement

namespace F4C

variable {F : Type} [Field F] [CharP F 2]

theorem Lpos_hS : ∀ γ ∈ Lpos, ∀ j : Fin 14, ∀ f ∈ commList γ (pos1 j), f.2.2 ∈ S1pos := by
  decide +kernel
theorem Lpos_ne : ∀ γ ∈ Lpos, ∀ j : Fin 14, γ ≠ pos1 j := by decide +kernel
theorem Lpos_Z : ∀ γ ∈ Lpos, commList γ 44 = [] := by decide +kernel
theorem Lpos_bd : ∀ γ ∈ Lpos, 24 ≤ γ ∧ γ ≤ 47 := by decide +kernel

theorem rootL_Zc [Fintype F] {γ : ℕ} (hγ : γ ∈ Lpos) (t c : F) :
    pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).Zc c * (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ =
      (f4D1 F).Zc c := by
  have hb := Lpos_bd γ hγ
  have h := tabK (F := F) hb.1 hb.2 (by norm_num : 24 ≤ 44) (by norm_num) (by
    intro h; subst h; revert hγ; decide) t c
  rw [Lpos_Z γ hγ] at h
  simp only [List.map_nil, List.prod_nil] at h
  have := commutatorElement_eq_one_iff_commute.1 h
  exact mul_inv_eq_iff_eq_mul.2 this

theorem rootL_X [Fintype F] {γ : ℕ} (hγ : γ ∈ Lpos) (j : Fin 14) (t a : F) :
    pinF F (rp γ) (Multiplicative.ofAdd t) * (f4D1 F).X j a * (pinF F (rp γ) (Multiplicative.ofAdd t))⁻¹ ∈
      (f4D1 F).E := by
  rw [conj_gen hγ (Lpos_hS γ hγ) (Lpos_ne γ hγ) j t a]
  exact (f4D1 F).E.mul_mem (FL_mem _ (Lpos_hS γ hγ j) t a) ((f4D1 F).X_mem_E j a)

theorem Lgens_norm [Fintype F] {g : adjointGroup Tag.F4 F} (hg : g ∈ Lgens F) :
    g ∈ (f4D1 F).Dgrp ∧ ∀ c, g * (f4D1 F).Zc c * g⁻¹ = (f4D1 F).Zc c := by
  rcases hg with ⟨γ, hγ, t, rfl⟩ | ⟨k, hk, rfl⟩
  · exact ⟨(f4D1 F).mem_Dgrp_of _ (fun j a => rootL_X hγ j t a)
      (fun c => by rw [rootL_Zc hγ]; exact (f4D1 F).Zc_mem_Z c), fun c => rootL_Zc hγ t c⟩
  · have hk' : sidx k = sidx (⟨k, hk⟩ : Fin 3).val := rfl
    refine ⟨(f4D1 F).mem_Dgrp_of _ (fun j a => ?_) (fun c => ?_), fun c => ?_⟩
    · rw [hk', nW_X]; exact (f4D1 F).X_mem_E _ _
    · rw [hk', nW_Zc]; exact (f4D1 F).Zc_mem_Z c
    · rw [hk', nW_Zc]

theorem L1_le_Dgrp [Fintype F] : L1 F ≤ (f4D1 F).Dgrp := by
  rw [L1, Subgroup.closure_le]
  intro g hg
  exact (Lgens_norm hg).1

theorem L1_central [Fintype F] : ∀ l ∈ L1 F, ∀ z ∈ (f4D1 F).Z, l * z * l⁻¹ = z := by
  have hle : L1 F ≤ Subgroup.centralizer ((f4D1 F).Z : Set (adjointGroup Tag.F4 F)) := by
    rw [L1, Subgroup.closure_le]
    intro g hg
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    rintro _ ⟨c, rfl⟩
    have := (Lgens_norm hg).2 (Multiplicative.toAdd c)
    exact (mul_inv_eq_iff_eq_mul.1 this).symm
  intro l hl z hz
  have := Subgroup.mem_centralizer_iff.1 (hle hl) z hz
  rw [← this]; group

end F4C

end CFSG.Applications.LeanEval.FiveTransitive
