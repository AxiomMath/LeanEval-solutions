module

public import LeanEval.Ore.Lie.GLNielsen.CommonCompl
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Subspace part of the normal form
-/

public section

namespace CFSG.LeanEval.Ore.GLNielsen

open Matrix Module

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mulVec_inv_mulVec {M : Matrix ι ι K} (hM : IsUnit M.det) (x : ι → K) :
    M⁻¹ *ᵥ (M *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

theorem mulVec_mulVec_inv {M : Matrix ι ι K} (hM : IsUnit M.det) (x : ι → K) :
    M *ᵥ (M⁻¹ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

theorem map_span_mulVec (M : Matrix ι ι K) {κ : Type*} (c : κ → ι → K) :
    (Submodule.span K (Set.range c)).map M.mulVecLin
      = Submodule.span K (Set.range fun j => M *ᵥ c j) := by
  rw [Submodule.map_span, ← Set.range_comp]; rfl

theorem exists_basis_data {M : Matrix ι ι K} (hM : IsUnit M.det) {v w : ι → K}
    (hli : LinearIndependent K ![v, w, M *ᵥ v, M *ᵥ w]) :
    ∃ (m : ℕ) (_ : m + 4 = Fintype.card ι) (l : Fin m → ι → K),
      LinearIndependent K (Sum.elim (fun j : Fin 2 => M⁻¹ *ᵥ ![v, w] j) (Sum.elim l ![v, w])) ∧
      Disjoint (Submodule.span K (Set.range (Sum.elim l ![v, w])))
        (Submodule.span K (Set.range fun j : Fin 2 => M *ᵥ ![v, w] j)) ∧
      (∀ k, M *ᵥ l k ∈ Submodule.span K (Set.range (Sum.elim l ![v, w]))) := by
  set g : Fin 2 → ι → K := ![v, w] with hg_def
  set u : Fin 2 → ι → K := fun j => M *ᵥ g j with hu_def
  have hsum : LinearIndependent K (Sum.elim g u) := by
    have := hli.comp (Sum.elim ![0, 1] ![2, 3] : Fin 2 ⊕ Fin 2 → Fin 4) (by
      intro x y h
      rcases x with x | x <;> rcases y with y | y <;> fin_cases x <;> fin_cases y <;>
        simp_all)
    convert this using 1
    funext x
    rcases x with x | x <;> fin_cases x <;> simp [hg_def, hu_def]
  obtain ⟨hg, hu, hTU⟩ := linearIndependent_sum.1 hsum
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr] at hg hu hTU
  set T := Submodule.span K (Set.range g) with hT
  set U₁ := Submodule.span K (Set.range u) with hU₁
  set a : Fin 2 → ι → K := fun j => M⁻¹ *ᵥ g j with ha_def
  set U₂ := Submodule.span K (Set.range a) with hU₂
  have hMa : ∀ j, M *ᵥ a j = g j := fun j => mulVec_mulVec_inv hM _
  have ha : LinearIndependent K a := by
    apply LinearIndependent.of_comp M.mulVecLin
    convert hg using 1
    funext j; exact hMa j
  have hinj : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    rw [← mulVec_inv_mulVec hM x, hx, Matrix.mulVec_zero]
  have hT2 : finrank K T = 2 := by rw [hT, finrank_span_eq_card hg]; simp
  have hU1 : finrank K U₁ = 2 := by rw [hU₁, finrank_span_eq_card hu]; simp
  have hU2 : finrank K U₂ = 2 := by rw [hU₂, finrank_span_eq_card ha]; simp
  have hmapT : T.map M.mulVecLin = U₁ := map_span_mulVec M g
  have hmapU2 : U₂.map M.mulVecLin = T := by
    rw [hU₂, map_span_mulVec]; congr 2; funext j; exact hMa j
  have hTU2 : Disjoint T U₂ := by
    rw [Submodule.disjoint_def]
    intro x hxT hxU
    have h1 : M *ᵥ x ∈ U₁ := hmapT ▸ Submodule.mem_map_of_mem (f := M.mulVecLin) hxT
    have h2 : M *ᵥ x ∈ T := hmapU2 ▸ Submodule.mem_map_of_mem (f := M.mulVecLin) hxU
    exact hinj x (Submodule.disjoint_def.1 hTU _ h2 h1)
  obtain ⟨H, hTH, hHU1, hHU2, hH⟩ := exists_extend_avoiding T U₁ U₂ hTU hTU2 hU1 hU2
  have hn : finrank K (ι → K) = Fintype.card ι := by simp
  let e' : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofLinear M⁻¹.mulVecLin M.mulVecLin
    (LinearMap.ext fun x => mulVec_inv_mulVec hM x) (LinearMap.ext fun x => mulVec_mulVec_inv hM x)
  set H' : Submodule K (ι → K) := H.map (e' : (ι → K) →ₗ[K] (ι → K)) with hH'
  have hmem : ∀ x, x ∈ H' ↔ M *ᵥ x ∈ H := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change M *ᵥ (M⁻¹ *ᵥ y) ∈ H
      rw [mulVec_mulVec_inv hM]; exact hy
    · intro h
      exact ⟨M *ᵥ x, h, mulVec_inv_mulVec hM x⟩
  have hH'dim : finrank K H' = finrank K H := e'.finrank_map_eq H
  have hU2H' : U₂ ≤ H' := by
    rw [hU₂, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, hmem, hMa]
    exact hTH (Submodule.subset_span ⟨j, rfl⟩)
  have hHU2top : H ⊔ U₂ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_sup_of_disjoint' H U₂ hHU2]
    omega
  have hsupH : H ⊔ H' = ⊤ := eq_top_iff.2 (hHU2top ▸ sup_le_sup_left hU2H' H)
  have hLdim := Submodule.finrank_sup_add_finrank_inf_eq H H'
  rw [hsupH, finrank_top] at hLdim
  set L : Submodule K (ι → K) := H ⊓ H' with hL
  have hm : finrank K L + 4 = Fintype.card ι := by omega
  have hLT : Disjoint L T := by
    rw [Submodule.disjoint_def]
    intro x hxL hxT
    have h1 : M *ᵥ x ∈ H := (hmem x).1 ((show L ≤ H' from inf_le_right) hxL)
    have h2 : M *ᵥ x ∈ U₁ := hmapT ▸ Submodule.mem_map_of_mem (f := M.mulVecLin) hxT
    exact hinj x (Submodule.disjoint_def.1 hHU1 _ h1 h2)
  have hLTH : L ⊔ T = H := by
    apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left hTH)
    rw [finrank_sup_of_disjoint' L T hLT]
    omega
  let bL := Module.finBasis K L
  set l : Fin (finrank K L) → ι → K := fun k => (bL k : ι → K) with hl_def
  have hl : LinearIndependent K l := bL.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hspanl : Submodule.span K (Set.range l) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact (bL k).2
    · rw [finrank_span_eq_card hl]; simp
  have hspan : Submodule.span K (Set.range (Sum.elim l g)) = H := by
    rw [Set.Sum.elim_range, Submodule.span_union, hspanl, ← hT, hLTH]
  have hsum2 : LinearIndependent K (Sum.elim l g) :=
    hl.sum_type hg (by rw [hspanl]; exact hLT)
  refine ⟨finrank K L, hm, l, ha.sum_type hsum2 (by rw [hspan]; exact hHU2.symm), ?_, ?_⟩
  · rw [hspan]; exact hHU1
  · intro k
    rw [hspan]
    exact (hmem _).1 ((show L ≤ H' from inf_le_right) (bL k).2)

end CFSG.LeanEval.Ore.GLNielsen
