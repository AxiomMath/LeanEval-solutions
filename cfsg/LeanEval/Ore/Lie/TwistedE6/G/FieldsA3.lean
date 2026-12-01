module

public import LeanEval.Ore.Lie.TwistedE6.G.FieldsA2

/-!
# ²E₆ `GaussCore` fields, part A3: Levi normalises the radicals (item FA)
-/

public noncomputable section

namespace CFSG.LeanEval.Ore.TwistedE6Core

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg
  CFSG.LieType.Steinberg.Minuscule CFSG.LieType.CurtisTits CFSG.LieType.Steinberg.TwistedE6
  CFSG.LieType.RootSystem CFSG.ClassicalInvolution.ModelFacts CFSG.LieType.Universal
open MinData.Valid

variable {k : Type} [Field k] {θ : k →+* k} (hθ : ∀ c, θ (θ c) = c)

namespace A

open CFSG.LieType.SpecialLinear CFSG.LieType.Steinberg.Adjoint

theorem sl2_closure_uv (F : Type*) [Field F] :
    Subgroup.closure (Set.range (uSL (K := F)) ∪ Set.range (vSL (K := F))) = ⊤ := by
  set C := Subgroup.closure (Set.range (uSL (K := F)) ∪ Set.range (vSL (K := F)))
  have hU : ∀ c, uSL c ∈ C := fun c => Subgroup.subset_closure (Or.inl ⟨c, rfl⟩)
  have hL : ∀ c, vSL c ∈ C := fun c => Subgroup.subset_closure (Or.inr ⟨c, rfl⟩)
  have hne : ∀ M : SL2 F, (M : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 → M ∈ C := by
    intro M hc
    obtain ⟨a, b, c, d, hm⟩ : ∃ a b c d : F, (M : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] :=
      ⟨_, _, _, _, Matrix.eta_fin_two _⟩
    have hdet := M.2
    rw [hm, Matrix.det_fin_two_of] at hdet
    rw [hm] at hc
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one] at hc
    have hM : M = uSL ((a - 1) / c) * vSL c * uSL ((d - 1) / c) := by
      ext i j
      rw [hm]
      fin_cases i <;> fin_cases j <;>
        simp [coe_uSL, coe_vSL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
        first | ring1 | linear_combination -hdet
    rw [hM]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun M _ => ?_
  by_cases hc : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
  · have hdet := M.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have ha : (M : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
    have h1 : vSL 1 * M ∈ C := hne _ (by
      simpa [coe_vSL, Matrix.mul_apply, Fin.sum_univ_two, hc] using ha)
    have h2 : M = (vSL 1)⁻¹ * (vSL 1 * M) := by group
    rw [h2]
    exact mul_mem (inv_mem (hL 1)) h1
  · exact hne M hc

theorem range_le_of_gen {F : Type*} [Field F] {G : Type*} [Group G] (φ : SL2 F →* G)
    (N : Subgroup G) (hu : ∀ a, φ (uSL a) ∈ N) (hv : ∀ a, φ (vSL a) ∈ N) : φ.range ≤ N := by
  rw [MonoidHom.range_eq_map, ← sl2_closure_uv F, Subgroup.map_le_iff_le_comap,
    Subgroup.closure_le]
  rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
  · exact hu a
  · exact hv a

include hθ in
theorem hHat_le_normalizer_pos (j : Fin (Tag.rank .F4)) :
    (⨆ l, hHat k θ l) ≤
      Subgroup.normalizer (posUnipotentExcept (twistedDatum k θ) j : Set (fixedGroup k θ)) :=
  le_normalizer_iSup₂ fun h hh γ hγ y hy =>
    Subgroup.mem_iSup_of_mem γ (Subgroup.mem_iSup_of_mem hγ
      ((Subgroup.mem_normalizer_iff.mp
        (iSup_le_normalizer_rootGroup (twistedDatum_isCTGroupDatum θ hθ
          (iSup_twistedDatum_rootGroup θ hθ)) hγ.1.1 hh) y).mp hy))

theorem tor_le_hHat : Tor hθ ≤ ⨆ l, hHat k θ l :=
  iSup_le fun j => (Subgroup.closure_le _).2 (by
    rintro _ ⟨t, rfl⟩
    exact Subgroup.mem_iSup_of_mem (fnode j) (tt_mem_hHat hθ j t))

include hθ in
theorem nHat_mem_normalizer_pos (j : Fin (Tag.rank .F4)) :
    nHat θ j ∈ Subgroup.normalizer
      (posUnipotentExcept (twistedDatum k θ) j : Set (fixedGroup k θ)) := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  rw [Subgroup.mem_normalizer_iff]
  intro q
  refine ⟨fun hq => conj_n_mem_posUnipotentExcept hct j hq, fun hq => ?_⟩
  have h := inv_conj_n_mem_posUnipotentExcept hct j hq
  have e : q = (nHat θ j)⁻¹ * (nHat θ j * q * (nHat θ j)⁻¹) * nHat θ j := by group
  rw [e]
  exact h

theorem yy_mem_normalizer_pos (j) (a : Apar θ j) :
    yy hθ j a ∈ Subgroup.normalizer
      (posUnipotentExcept (twistedDatum k θ) (fnode j) : Set (fixedGroup k θ)) := by
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  have hext := twistedDatum_steinbergExtras θ hθ
  have hy : yy hθ j a ∈ (twistedDatum k θ).rootGroup (-Pi.single (fnode j) 1) := yy_mem_root hθ j a
  have hx : nHat θ (fnode j) * yy hθ j a * (nHat θ (fnode j))⁻¹ ∈ Subgroup.normalizer
      (posUnipotentExcept (twistedDatum k θ) (fnode j) : Set (fixedGroup k θ)) :=
    rootGroup_single_le_normalizer hext (fnode j) (conj_n_mem_rootGroup_pos hct (fnode j) hy)
  have hn := nHat_mem_normalizer_pos hθ (fnode j)
  have e : yy hθ j a = (nHat θ (fnode j))⁻¹ * (nHat θ (fnode j) * yy hθ j a * (nHat θ (fnode j))⁻¹)
      * nHat θ (fnode j) := by group
  rw [e]
  exact mul_mem (mul_mem (inv_mem hn) hx) hn

theorem levi_le_normalizer_pos (j) :
    Levi hθ j ≤ Subgroup.normalizer (Rad (θ := θ) j : Set (fixedGroup k θ)) := by
  rw [rad_eq]
  have hext := twistedDatum_steinbergExtras θ hθ
  refine sup_le (range_le_of_gen _ _ (fun a => ?_) (fun a => ?_)) ?_
  · exact rootGroup_single_le_normalizer hext (fnode j) (xx_mem_root hθ j a)
  · exact yy_mem_normalizer_pos hθ j a
  · exact (tor_le_hHat hθ).trans (hHat_le_normalizer_pos hθ _)

theorem levi_le_normalizer_neg (j) :
    Levi hθ j ≤ Subgroup.normalizer (NegRad (θ := θ) j : Set (fixedGroup k θ)) := by
  rw [negrad_eq]
  have hct := twistedDatum_isCTGroupDatum θ hθ (iSup_twistedDatum_rootGroup θ hθ)
  have hext := twistedDatum_steinbergExtras θ hθ
  refine sup_le (range_le_of_gen _ _ (fun a => ?_) (fun a => ?_)) ?_
  · exact rootGroup_single_le_normalizer_negExcept hext (fnode j) (xx_mem_root hθ j a)
  · exact rootGroup_neg_single_le_normalizer_negExcept hext (fnode j) (yy_mem_root hθ j a)
  · exact (tor_le_hHat hθ).trans (iSup_le_normalizer_negUnipotentExcept hct (fnode j))

theorem conj_rad (j) {u q : fixedGroup k θ} (hu : u ∈ Levi hθ j) (hq : q ∈ Rad j) :
    u * q * u⁻¹ ∈ Rad j :=
  (Subgroup.mem_normalizer_iff.mp (levi_le_normalizer_pos hθ j hu) q).mp hq

theorem conj_negrad (j) {u q : fixedGroup k θ} (hu : u ∈ Levi hθ j) (hq : q ∈ NegRad j) :
    u * q * u⁻¹ ∈ NegRad j :=
  (Subgroup.mem_normalizer_iff.mp (levi_le_normalizer_neg hθ j hu) q).mp hq

end A

end CFSG.LeanEval.Ore.TwistedE6Core
