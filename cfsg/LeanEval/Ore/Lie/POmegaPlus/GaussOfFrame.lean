module

public import LeanEval.Ore.Lie.POmegaPlus.Frame
public import LeanEval.Ore.Lie.POmegaPlus.UnitriOmega
public import LeanEval.Ore.Lie.POmegaPlus.UVmem
public import LeanEval.Ore.Lie.POmegaPlus.GLBlocks
public import LeanEval.Ore.Lie.POmegaPlus.Triang
public import LeanEval.Ore.Lie.PSL.Sourour

/-!
# The Gauss step for `Ω⁺_{2n}(K)` from the frame lemma
-/

public section

namespace CFSG.LeanEval.Ore

open CFSG.Open Matrix

/-- An isometry with bottom-right block `1` is `rU B * (lower unipotent)`. -/
theorem factor_one {n : ℕ} {K : Type} [Field K] (M : GL (Fin n ⊕ Fin n) K)
    (hM : M ∈ isoGrp (StatedQuadPlus n K))
    (h : toBlocks₂₂ (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = 1) :
    ∃ B C : Matrix (Fin n) (Fin n) K, Alt B ∧
      (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) = fromBlocks (1 + B * C) B C 1 := by
  have hM' := (mem_isoGrp_iff _ _).1 hM
  set Mm : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K := (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)
    with hMm
  have e : Mm = fromBlocks (toBlocks₁₁ Mm) (toBlocks₁₂ Mm) (toBlocks₂₁ Mm) 1 := by
    conv_lhs => rw [← fromBlocks_toBlocks Mm]
    rw [h]
  rw [e] at hM'
  obtain ⟨hB, hA⟩ := iso_fromBlocks_one hM'
  refine ⟨toBlocks₁₂ Mm, toBlocks₂₁ Mm, hB, ?_⟩
  rw [← hA]; exact e

theorem omegaPlus_gauss (n : ℕ) (hn : 2 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : 2 * n + 1 ≤ Nat.card K) (g : GL (Fin n ⊕ Fin n) K)
    (hg : g ∈ StatedOmega (StatedQuadPlus n K)) (hgZ : g ∉ StatedScalars (Fin n ⊕ Fin n) K) :
    ∃ c ∈ isoGrp (StatedQuadPlus n K), ∃ u ∈ uSet n K, ∃ v ∈ vSet n K,
      ∃ z ∈ StatedScalars (Fin n ⊕ Fin n) K, c * g * c⁻¹ = u * v * z := by
  obtain ⟨c₁, hc₁, hdet, hD⟩ := omegaPlus_frame n hn K hq g hg hgZ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set M₁ : GL (Fin (m+1) ⊕ Fin (m+1)) K := c₁ * g * c₁⁻¹ with hM₁
  set D := toBlocks₂₂ (M₁ : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) with hDdef
  have hS : ∃ (P : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) (L U : Matrix (Fin (m+1)) (Fin (m+1)) K),
      L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧ (∀ i, U i i = 1) ∧
      D = (P : Matrix (Fin (m+1)) (Fin (m+1)) K) * (L * U) * (↑P⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) := by
    rcases hD with h | h
    · refine ⟨1, 1, 1, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j hij; exact Matrix.one_apply_ne (fun hh => by subst hh; exact lt_irrefl _ hij)
      · intro i j hij; exact Matrix.one_apply_ne (fun hh => by subst hh; exact lt_irrefl _ hij)
      · intro i; simp
      · intro i; simp
      · simp [h]
    · exact sourour m D (fun _ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => one_ne_zero)
        (Or.inr h) (by simpa using hdet.symm)
  obtain ⟨P, L, U, hL, hU, hLd, hUd, hPA⟩ := hS
  have hLu : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).2
    (by rw [det_eq_one_of_lower hL hLd]; exact isUnit_one)
  have hUu : IsUnit U := (Matrix.isUnit_iff_isUnit_det U).2
    (by rw [det_eq_one_of_upper hU hUd]; exact isUnit_one)
  set Lu : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ := hLu.unit with hLudef
  set Uu : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ := hUu.unit with hUudef
  have hLuv : (Lu : Matrix (Fin (m+1)) (Fin (m+1)) K) = L := hLu.unit_spec
  have hUuv : (Uu : Matrix (Fin (m+1)) (Fin (m+1)) K) = U := hUu.unit_spec
  -- the isometry group contains the conjugate
  have hM₁iso : M₁ ∈ isoGrp (StatedQuadPlus (m+1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem hc₁ (statedOmega_le_isoGrp _ hg)) ((isoGrp _).inv_mem hc₁)
  set c₂ : GL (Fin (m+1) ⊕ Fin (m+1)) K := bd P⁻¹ with hc₂
  have hc₂iso : c₂ ∈ isoGrp (StatedQuadPlus (m+1) K) := bd_mem _
  set M₂ : GL (Fin (m+1) ⊕ Fin (m+1)) K := c₂ * M₁ * c₂⁻¹ with hM₂
  have hM₂iso : M₂ ∈ isoGrp (StatedQuadPlus (m+1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem hc₂iso hM₁iso) ((isoGrp _).inv_mem hc₂iso)
  have hM₂22 : toBlocks₂₂ (M₂ : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) = L * U := by
    have := toBlocks₂₂_bd_mul_inv P⁻¹ P⁻¹ (M₁ : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K)
    rw [hM₂, Units.val_mul, Units.val_mul]
    rw [this, ← hDdef, hPA]
    simp [mul_assoc]
  set M' : GL (Fin (m+1) ⊕ Fin (m+1)) K := bd Lu⁻¹ * M₂ * (bd Uu)⁻¹ with hM'
  have hM'iso : M' ∈ isoGrp (StatedQuadPlus (m+1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem (bd_mem _) hM₂iso) ((isoGrp _).inv_mem (bd_mem _))
  have hM'22 : toBlocks₂₂ (M' : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) = 1 := by
    have := toBlocks₂₂_bd_mul_inv Lu⁻¹ Uu (M₂ : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K)
    rw [hM', Units.val_mul, Units.val_mul]
    rw [this, hM₂22, ← hLuv, ← hUuv]
    simp [mul_assoc]
  obtain ⟨B, C, hB, hM'mat⟩ := factor_one M' hM'iso hM'22
  have hrU := rU_mem (n := m+1) (K := K) hB
  set V₀ : GL (Fin (m+1) ⊕ Fin (m+1)) K := (rU B)⁻¹ * M' with hV₀
  have hV₀mat : (V₀ : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) = fromBlocks 1 0 C 1 := by
    rw [hV₀, Units.val_mul, hM'mat]
    show fromBlocks 1 (-B) 0 1 * _ = _
    rw [fromBlocks_multiply]
    simp
  set t_L : GL (Fin (m+1) ⊕ Fin (m+1)) K := (bd Lu⁻¹)⁻¹ with ht_L
  set u : GL (Fin (m+1) ⊕ Fin (m+1)) K := t_L * rU B with hu
  set v : GL (Fin (m+1) ⊕ Fin (m+1)) K := V₀ * bd Uu with hv
  have hLinv := inv_lower hL hLd
  have hUinv := inv_upper hU hUd
  have hLiv : ((Lu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix (Fin (m+1)) (Fin (m+1)) K) = L⁻¹ := by
    rw [Matrix.coe_units_inv, hLuv]
  have hUiv : ((Uu⁻¹ : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) : Matrix (Fin (m+1)) (Fin (m+1)) K) = U⁻¹ := by
    rw [Matrix.coe_units_inv, hUuv]
  have humat : (u : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) =
      fromBlocks (L⁻¹)ᵀ ((L⁻¹)ᵀ * B) 0 L := by
    rw [hu, Units.val_mul, ht_L, bd_inv_val, rU_val, fromBlocks_multiply]
    simp [hLiv, hLuv]
  have hvmat : (v : Matrix (Fin (m+1) ⊕ Fin (m+1)) (Fin (m+1) ⊕ Fin (m+1)) K) =
      fromBlocks (U⁻¹)ᵀ 0 (C * (U⁻¹)ᵀ) U := by
    rw [hv, Units.val_mul, hV₀mat, bd_val, fromBlocks_multiply]
    simp [hUiv, hUuv]
  obtain ⟨hu1, hu0⟩ := uShape humat (transpose_lower hLinv.1) (fun i => by simpa using hLinv.2 i) hL hLd
  obtain ⟨hv1, hv0⟩ := vShape hvmat (transpose_upper hUinv.1) (fun i => by simpa using hUinv.2 i) hU hUd
  have huiso : u ∈ isoGrp (StatedQuadPlus (m+1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).inv_mem (bd_mem _)) hrU
  have hviso : v ∈ isoGrp (StatedQuadPlus (m+1) K) :=
    (isoGrp _).mul_mem ((isoGrp _).mul_mem ((isoGrp _).inv_mem hrU) hM'iso) (bd_mem _)
  refine ⟨c₂ * c₁, (isoGrp _).mul_mem hc₂iso hc₁, u, ⟨unitriU_mem_omega (m+1) hn K hq u huiso hu1 hu0, hu1, hu0⟩,
    v, ⟨unitriV_mem_omega (m+1) hn K hq v hviso hv1 hv0, hv1, hv0⟩, 1, one_mem _, ?_⟩
  have e1 : M₂ = t_L * M' * bd Uu := by
    rw [hM', ht_L]; group
  have e2 : u * v = M₂ := by
    rw [hu, hv, hV₀, e1]; group
  rw [mul_one, e2, hM₂, hM₁]
  group
end CFSG.LeanEval.Ore
