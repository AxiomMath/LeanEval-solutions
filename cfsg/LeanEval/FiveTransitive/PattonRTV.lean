module

public import LeanEval.FiveTransitive.PattonV
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherSubspaceIndex
public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherGaussian
public import CFSG.ThirdParty.OddOrder.Isaacs.PermutationGroups.TransvectionGeneration

@[expose] public section

namespace CFSG.Applications.LeanEval.FiveTransitive.Patton

open Matrix
open scoped Pointwise

variable {F : Type} [Field F] {r : ℕ}

/-- The transvection `1 + x ψᵀ` (`ψ ⬝ᵥ x = 0`) as an element of `SL(r+2,F)`. -/
def trv (x ψ : Fin (r + 2) → F) (h : ψ ⬝ᵥ x = 0) : SL r F :=
  ⟨1 + vecMulVec x ψ, by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]; simp [h]⟩

theorem trv_coe (x ψ : Fin (r + 2) → F) (h : ψ ⬝ᵥ x = 0) :
    ((trv x ψ h : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) = 1 + vecMulVec x ψ := rfl

theorem tau_eq_trv (φ : Vz r F) : tau φ = trv (e0 r F) φ (by
    simp [e0, dotProduct_single, mem_Vz.mp φ.2]) := rfl

theorem coe_inv_mul (h : SL r F) :
    ((h⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) * (h : Matrix _ _ F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem coe_mul_inv (h : SL r F) :
    (h : Matrix (Fin (r + 2)) (Fin (r + 2)) F) * ((h⁻¹ : SL r F) : Matrix _ _ F) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

theorem trv_conj (h : SL r F) (x ψ : Fin (r + 2) → F) (hx : ψ ⬝ᵥ x = 0)
    (y χ : Fin (r + 2) → F) (hy : χ ⬝ᵥ y = 0)
    (hyx : y = (h : Matrix _ _ F) *ᵥ x) (hχ : χ = ψ ᵥ* ((h⁻¹ : SL r F) : Matrix _ _ F)) :
    trv y χ hy = h * trv x ψ hx * h⁻¹ := by
  subst hyx hχ
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, trv_coe, trv_coe]
  rw [Matrix.mul_add, Matrix.add_mul, mul_one, coe_mul_inv, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul]

variable [Fintype F]

/-- `x` is *good* for `H` if all transvections with centre `x` lie in `H`. -/
def Good (H : Subgroup (SL r F)) (x : Fin (r + 2) → F) : Prop :=
  ∀ (ψ : Fin (r + 2) → F) (hψ : ψ ⬝ᵥ x = 0), trv x ψ hψ ∈ H

theorem good_zero (H : Subgroup (SL r F)) : Good H (0 : Fin (r + 2) → F) := by
  intro ψ hψ
  have : trv (0 : Fin (r + 2) → F) ψ hψ = 1 := by
    apply Subtype.ext
    simp [trv_coe]
  rw [this]; exact H.one_mem

theorem good_conj {H : Subgroup (SL r F)} {x : Fin (r + 2) → F} (hx : Good H x) {h : SL r F}
    (hh : h ∈ H) : Good H ((h : Matrix _ _ F) *ᵥ x) := by
  intro ψ hψ
  have hψ' : (ψ ᵥ* (h : Matrix _ _ F)) ⬝ᵥ x = 0 := by
    rw [← dotProduct_mulVec]; exact hψ
  have := trv_conj h x _ hψ' ((h : Matrix _ _ F) *ᵥ x) ψ hψ rfl (by
    rw [Matrix.vecMul_vecMul, coe_mul_inv, Matrix.vecMul_one])
  rw [this]
  exact H.mul_mem (H.mul_mem hh (hx _ hψ')) (H.inv_mem hh)

theorem good_smul {H : Subgroup (SL r F)} {x : Fin (r + 2) → F} (hx : Good H x) (c : F) :
    Good H (c • x) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; exact good_zero H
  intro ψ hψ
  have hψx : ψ ⬝ᵥ x = 0 := by
    rw [dotProduct_smul, smul_eq_mul] at hψ
    exact (mul_eq_zero.mp hψ).resolve_left hc
  have h2 : (c • ψ) ⬝ᵥ x = 0 := by rw [smul_dotProduct, hψx, smul_zero]
  have : trv (c • x) ψ hψ = trv x (c • ψ) h2 := by
    apply Subtype.ext
    simp [trv_coe, vecMulVec_smul, smul_vecMulVec]
  rw [this]; exact hx _ h2

theorem vecMulVec_mulVec' (x ψ y : Fin (r + 2) → F) :
    vecMulVec x ψ *ᵥ y = (ψ ⬝ᵥ y) • x := by
  funext i
  simp [Matrix.mulVec, vecMulVec_apply, dotProduct, Finset.mul_sum, mul_assoc, mul_comm,
    mul_left_comm]

theorem dual_dot (f : Module.Dual F (Fin (r + 2) → F)) (z : Fin (r + 2) → F) :
    (fun i => f (Pi.single i 1)) ⬝ᵥ z = f z := by
  have hz : z = ∑ i, z i • (Pi.single i 1 : Fin (r + 2) → F) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hz]
  simp [dotProduct, mul_comm]

theorem good_add {H : Subgroup (SL r F)} {x y : Fin (r + 2) → F} (hx : Good H x) (hy : Good H y) :
    Good H (x + y) := by
  by_cases hmem : y ∈ Submodule.span F {x}
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hmem
    have : x + a • x = (1 + a) • x := by rw [add_smul, one_smul]
    rw [this]; exact good_smul hx _
  · obtain ⟨f, hfy, hfx⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
    have hfx' : f x = 0 := by
      have : f x ∈ (Submodule.span F {x}).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hfx] at this; simpa using this
    set ψ : Fin (r + 2) → F := (f y)⁻¹ • fun i => f (Pi.single i 1) with hψ
    have hψx : ψ ⬝ᵥ x = 0 := by
      rw [hψ, smul_dotProduct, dual_dot, hfx', smul_zero]
    have hψy : ψ ⬝ᵥ y = 1 := by
      rw [hψ, smul_dotProduct, dual_dot, smul_eq_mul, inv_mul_cancel₀ hfy]
    have hT := hx ψ hψx
    have hgood := good_conj hy hT
    have hcalc : ((trv x ψ hψx : SL r F) : Matrix _ _ F) *ᵥ y = x + y := by
      rw [trv_coe, Matrix.add_mulVec, Matrix.one_mulVec]
      rw [vecMulVec_mulVec', hψy, one_smul]
      exact add_comm _ _
    rwa [hcalc] at hgood

/-- The `F`-subspace of good vectors. -/
def goodSub (H : Subgroup (SL r F)) : Submodule F (Fin (r + 2) → F) where
  carrier := {x | Good H x}
  add_mem' := fun hx hy => good_add hx hy
  zero_mem' := good_zero H
  smul_mem' := fun c _ hx => good_smul hx c

theorem goodSub_stable {H : Subgroup (SL r F)} {x : Fin (r + 2) → F} (hx : x ∈ goodSub H)
    {h : SL r F} (hh : h ∈ H) : (h : Matrix _ _ F) *ᵥ x ∈ goodSub H :=
  good_conj hx hh


open CFSG.LocalAnalysis.ComponentInitial.LinearFlag in
theorem index_stabilizer_eq {k : ℕ} (hk : k ≤ r + 2) (W : Submodule F (Fin (r + 2) → F))
    (hW : Module.finrank F W = k) :
    ((stabilizer W).index : ℚ) = gaussianCoeff (r + 2) k (Nat.card F) := by
  rw [stabilizer_eq_mulAction_stabilizer, MulAction.index_stabilizer, ← card_finrank_eq hk,
    ← Nat.card_coe_set_eq]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun W' => ?_)
  rw [MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [smul_submodule_eq_map, ← hW]
    exact LinearEquiv.finrank_map_eq (Matrix.SpecialLinearGroup.toLin' g) W
  · intro h
    obtain ⟨g, hg⟩ := exists_map_eq_of_finrank_eq (h.trans hW.symm).symm
    exact ⟨g, hg⟩

theorem eq_top_of_goodSub_top {H : Subgroup (SL r F)} (h : goodSub H = ⊤) : H = ⊤ := by
  rw [eq_top_iff, ← CFSG.FiveTransitive.OddOrder.Isaacs.Ch08.closure_transvections_eq_top
    (n := Fin (r + 2)) (𝕜 := F), Subgroup.closure_le]
  rintro t ⟨i, j, hij, c, ht⟩
  have hx : Good H (Pi.single i 1 : Fin (r + 2) → F) := by
    have : (Pi.single i 1 : Fin (r + 2) → F) ∈ goodSub H := by rw [h]; trivial
    exact this
  have hd : (Pi.single j c : Fin (r + 2) → F) ⬝ᵥ (Pi.single i 1 : Fin (r + 2) → F) = 0 := by
    simp [dotProduct_single, Pi.single_apply, hij.symm]
  have : t = trv (Pi.single i 1) (Pi.single j c) hd := by
    apply Subtype.ext
    rw [ht, trv_coe, Matrix.transvection]
    congr 1
    ext a b
    simp [vecMulVec_apply, Matrix.single_apply, Pi.single_apply]
    split_ifs <;> grind
  rw [this]; exact hx _ hd

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag in
theorem index_ge_of_V_le_aux (hr : 1 ≤ r) (H : Subgroup (SL r F)) (hH : H ≠ ⊤) (g : SL r F)
    (hg : ∀ φ : Vz r F, g⁻¹ * tau φ * g ∈ H) :
    Fintype.card F ^ (r + 2) - 1 ≤ H.index * (Fintype.card F - 1) := by
  classical
  have hq2 : 2 ≤ Nat.card F := by
    have := Finite.one_lt_card (α := F); omega
  have hnat : Fintype.card F = Nat.card F := (Nat.card_eq_fintype_card).symm
  -- the base point is good
  have hx0 : (((g⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ e0 r F) ∈ goodSub H := by
    show Good H _
    intro ψ hψ
    set ψ' : Fin (r + 2) → F := ψ ᵥ* ((g⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) with hψ'def
    have hψ'0 : ψ' ⬝ᵥ e0 r F = 0 := by
      rw [hψ'def, ← dotProduct_mulVec]; exact hψ
    have hψ'1 : ψ' ∈ Vz r F := by
      rw [mem_Vz]
      simpa [e0, dotProduct_single] using hψ'0
    have hconj := trv_conj (g⁻¹) (e0 r F) ψ' hψ'0 _ ψ hψ rfl (by
      rw [inv_inv, hψ'def, Matrix.vecMul_vecMul, coe_inv_mul, Matrix.vecMul_one])
    rw [hconj]
    have h1 : g⁻¹ * trv (e0 r F) ψ' hψ'0 * g ∈ H := hg ⟨ψ', hψ'1⟩
    rwa [inv_inv]
  have hx0ne : (((g⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ e0 r F) ≠ 0 := by
    intro h0
    have : e0 r F = 0 := by
      calc e0 r F = (g : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ
            (((g⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ e0 r F) := by
            rw [Matrix.mulVec_mulVec, coe_mul_inv, Matrix.one_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have h00 := congrFun this 0
    simp [e0] at h00
  by_cases hU : goodSub H = ⊤
  · exact absurd (eq_top_of_goodSub_top hU) hH
  have hne : goodSub H ≠ ⊥ := fun h => hx0ne (by
    have := hx0; rw [h] at this; simpa using this)
  have hk1 : 1 ≤ Module.finrank F (goodSub H) := Submodule.one_le_finrank_iff.mpr hne
  have hkd : Module.finrank F (goodSub H) < r + 2 := by
    have := Submodule.finrank_lt hU
    simpa using this
  have hle : H ≤ stabilizer (goodSub H) := by
    intro h hh
    rw [mem_stabilizer]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact goodSub_stable hx hh
    · intro x hx
      refine ⟨((h⁻¹ : SL r F) : Matrix (Fin (r + 2)) (Fin (r + 2)) F) *ᵥ x, goodSub_stable hx (H.inv_mem hh), ?_⟩
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, coe_mul_inv, Matrix.one_mulVec]
  have hidx := Subgroup.index_dvd_of_le hle
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hle2 : (stabilizer (goodSub H)).index ≤ H.index := Nat.le_of_dvd hpos hidx
  have hst := index_stabilizer_eq hkd.le (goodSub H) rfl
  obtain ⟨hg1, hg2, -⟩ := gaussian_minimum (q := Nat.card F) hq2 (by omega : 3 ≤ r + 2) hk1 hkd
  have hq1 : (1 : ℚ) < Nat.card F := by exact_mod_cast hq2
  have hQ : ((Nat.card F : ℚ) ^ (r + 2) - 1) ≤ (H.index : ℚ) * ((Nat.card F : ℚ) - 1) := by
    have h3 : ((Nat.card F : ℚ) ^ (r + 2) - 1) / ((Nat.card F : ℚ) - 1) ≤ H.index := by
      rw [← hg1]
      calc gaussianCoeff (r + 2) 1 (Nat.card F) ≤ gaussianCoeff (r + 2) _ (Nat.card F) := hg2
        _ = _ := hst.symm
        _ ≤ _ := by exact_mod_cast hle2
    rwa [div_le_iff₀ (by linarith)] at h3
  rw [hnat]
  have hpow : 1 ≤ Nat.card F ^ (r + 2) := Nat.one_le_pow _ _ (by omega)
  have key : (((Nat.card F ^ (r + 2) - 1 : ℕ)) : ℚ) ≤ ((H.index * (Nat.card F - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub hpow, Nat.cast_sub (by omega : 1 ≤ Nat.card F)]
    push_cast
    exact hQ
  exact_mod_cast key

end CFSG.Applications.LeanEval.FiveTransitive.Patton
