module

-- Copied from the Ore team (`leaneval/ore_conjecture`, Lie/PSL/SourourStep.lean) with the namespace
-- changed.

public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SourourVec
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Center
public import Mathlib.LinearAlgebra.Matrix.Block
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Width.SourourBlk

/-!
# Width.SourourStep

The inductive step (`sourour_step`) of Sourour's theorem: a non-scalar matrix is similar to
one with prescribed first row and column data.
-/

public section

namespace NikolovSegal.Quasisimple.Width

open Matrix

variable {K : Type*} [Field K]

theorem exists_complement_family {m : ℕ} (φ : (Fin (m+1) → K) →ₗ[K] K) (x : Fin (m+1) → K)
    (hφx : φ x = 1) :
    ∃ w : Fin m → (Fin (m+1) → K), (∀ j, φ (w j) = 0) ∧
      LinearIndependent K (Fin.cons x w : Fin (m+1) → (Fin (m+1) → K)) := by
  have hsurj : Function.Surjective φ := fun c => ⟨c • x, by simp [hφx]⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 hsurj
  have hker : Module.finrank K (LinearMap.ker φ) = m := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  let b := Module.finBasisOfFinrankEq K (LinearMap.ker φ) hker
  refine ⟨fun j => (b j : Fin (m+1) → K), fun j => (b j).2, ?_⟩
  have hw : LinearIndependent K (fun j => (b j : Fin (m+1) → K)) := by
    have := b.linearIndependent.map' (LinearMap.ker φ).subtype (Submodule.ker_subtype _)
    exact this
  rw [linearIndependent_fin_cons]
  refine ⟨hw, ?_⟩
  intro hx
  have hle : Submodule.span K (Set.range fun j => (b j : Fin (m+1) → K)) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b j).2
  have := hle hx
  simp [hφx] at this


theorem exists_indep_of_not_scalar {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (hns : ∀ c : K, A ≠
    c • 1) :
    ∃ x : Fin N → K, LinearIndependent K ![x, A *ᵥ x] := by
  by_contra hno
  push Not at hno
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := A.mulVecLin) (fun v => by simpa using hno v)
  apply hns c
  ext i j
  have := congrArg (fun g => g (Pi.single j 1) i) hc
  simpa [Matrix.mulVec_single_one, Matrix.one_apply, Pi.single_apply, eq_comm] using this

theorem sourour_step {m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin (m+1)) (Fin (m+1)) K)
    (hdet : A.det ≠ 0) (hns : ∀ c : K, A ≠ c • 1) {a : K} (ha : a ≠ 0) :
    ∃ (B : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K),
      A = B * blk a r c D * B⁻¹ ∧
      (m = 1 ∨ ∀ lam : K, D - a⁻¹ • vecMulVec c r ≠ lam • 1) := by
  classical
  obtain ⟨x, hx⟩ := exists_indep_of_not_scalar A hns
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).2 (isUnit_iff_ne_zero.2 hdet)
  have hinj : Function.Injective A.mulVecLin := by
    intro u v h
    exact (Matrix.mulVec_injective_iff_isUnit (A := A)).2 hunit h
  obtain ⟨φ, hφx, hφf, hφ⟩ : ∃ φ : (Fin (m+1) → K) →ₗ[K] K, φ x = 1 ∧ φ (A *ᵥ x) = a ∧
      (m = 1 ∨ ∀ lam : K, ¬ ∀ v, A *ᵥ v - (φ (A *ᵥ v) / a) • (A *ᵥ x) = lam • (v - φ v • x)) := by
    rcases Nat.eq_or_lt_of_le hm with h | h
    · obtain ⟨φ, h1, h2⟩ := exists_dual_two x (A *ᵥ x) hx 1 a
      exact ⟨φ, h1, h2, Or.inl h.symm⟩
    · have hdim : 3 ≤ Module.finrank K (Fin (m+1) → K) := by simp; omega
      obtain ⟨φ, h1, h2, h3⟩ := exists_phi hdim A.mulVecLin hinj ha x (by simpa using hx)
      exact ⟨φ, h1, by simpa using h2, Or.inr (by simpa using h3)⟩
  obtain ⟨w, hw0, hwli⟩ := exists_complement_family φ x hφx
  let Bm : Matrix (Fin (m+1)) (Fin (m+1)) K := Matrix.of fun i j =>
    (Fin.cons x w : Fin (m+1) → (Fin (m+1) → K)) j i
  have hBcol : Bm.col = (Fin.cons x w : Fin (m+1) → (Fin (m+1) → K)) := by ext j i; rfl
  have hBu : IsUnit Bm := Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hBcol]; exact hwli)
  have F1 : ∀ u, Bm *ᵥ u = u 0 • x + ∑ j, u j.succ • w j := by
    intro u; ext i
    simp [Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  have F2 : ∀ u, φ (Bm *ᵥ u) = u 0 := by
    intro u; rw [F1]; simp [hφx, hw0]
  obtain ⟨Bi, hBBi, hBiB⟩ : ∃ Bi : Matrix (Fin (m+1)) (Fin (m+1)) K, Bm * Bi = 1 ∧ Bi * Bm = 1 :=
    ⟨Bm⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu)⟩
  have hcancel : ∀ v, Bm *ᵥ (Bi *ᵥ v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, hBBi, Matrix.one_mulVec]
  have F3 : ∀ v, (Bi *ᵥ v) 0 = φ v := by
    intro v; conv_rhs => rw [← hcancel v]
    rw [F2]
  let A1 : Matrix (Fin (m+1)) (Fin (m+1)) K := Bi * A * Bm
  have hA1 : A = Bm * A1 * Bi := by
    simp only [A1]
    rw [← mul_assoc, ← mul_assoc, hBBi, one_mul, mul_assoc, hBBi, mul_one]
  have e0 : Bm *ᵥ (Pi.single 0 1) = x := by rw [F1]; simp
  have es : ∀ j : Fin m, Bm *ᵥ (Pi.single j.succ 1) = w j := by
    intro j; rw [F1]
    simp [Pi.single_apply, Fin.succ_ne_zero, Fin.succ_inj]
  have hcol : ∀ i j, A1 i j = (Bi *ᵥ (A *ᵥ (Bm *ᵥ Pi.single j 1))) i := by
    intro i j
    have : A1 i j = (A1 *ᵥ Pi.single j 1) i := by simp [Matrix.mulVec_single_one]
    rw [this]; simp only [A1, ← Matrix.mulVec_mulVec]
  have hA00 : A1 0 0 = a := by
    rw [hcol, e0, F3, hφf]
  have hblk : A1 = blk a (fun j => A1 0 j.succ) (fun i => A1 i.succ 0) (fun i j =>
                                                            A1 i.succ j.succ) := by
    conv_lhs => rw [eq_blk A1, hA00]
  refine ⟨⟨Bm, Bi, hBBi, hBiB⟩, fun j => A1 0 j.succ, fun i => A1 i.succ 0,
    fun i j => A1 i.succ j.succ, ?_, ?_⟩
  · rw [← hblk]; exact hA1
  · rcases hφ with h | hφ
    · exact Or.inl h
    refine Or.inr fun lam hS => hφ lam ?_
    let Tl : (Fin (m+1) → K) →ₗ[K] (Fin (m+1) → K) :=
      A.mulVecLin - a⁻¹ • ((φ.comp A.mulVecLin).smulRight (A *ᵥ x))
    have hT : ∀ v, Tl v = A *ᵥ v - (φ (A *ᵥ v) / a) • (A *ᵥ x) := by
      intro v; simp [Tl, div_eq_inv_mul, smul_smul]
    have hTx : Tl x = 0 := by
      rw [hT, hφf]; simp [div_self ha]
    have hφT : ∀ v, φ (Tl v) = 0 := by
      intro v; rw [hT, map_sub, map_smul, hφf]; simp [div_mul_cancel₀ _ ha]
    have hTw : ∀ j, Tl (w j) = lam • w j := by
      intro j
      have hu : Bi *ᵥ (Tl (w j)) = lam • Pi.single j.succ 1 := by
        ext k
        refine Fin.cases ?_ (fun i => ?_) k
        · rw [F3, hφT]; simp
        · have hS' : A1 i.succ j.succ - a⁻¹ * (A1 i.succ 0 * A1 0 j.succ) =
              lam * (if i = j then 1 else 0) := congr_fun (congr_fun hS i) j
          rw [hT, Matrix.mulVec_sub, Matrix.mulVec_smul]
          have h1 : (Bi *ᵥ (A *ᵥ w j)) i.succ = A1 i.succ j.succ := by
            rw [hcol, es]
          have h2 : (Bi *ᵥ (A *ᵥ x)) i.succ = A1 i.succ 0 := by
            rw [hcol, e0]
          have h3 : φ (A *ᵥ w j) = A1 0 j.succ := by
            rw [hcol, es, F3]
          have h4 : (Pi.single j.succ (1:K) : Fin (m+1) → K) i.succ = if i = j then 1 else 0 := by
            simp [Pi.single_apply, Fin.succ_inj]
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4]
          linear_combination hS'
      have := hcancel (Tl (w j))
      rw [hu, Matrix.mulVec_smul, es] at this
      exact this.symm
    intro v
    have hv := hcancel v
    set z := Bi *ᵥ v with hz
    have hz0 : z 0 = φ v := F3 v
    have hvz : v - φ v • x = ∑ j, z j.succ • w j := by
      have := F1 z
      rw [hv, hz0] at this
      linear_combination (norm := module) this
    rw [← hT v, hvz]
    calc Tl v = Tl (z 0 • x + ∑ j, z j.succ • w j) := by rw [← F1, hv]
      _ = lam • ∑ j, z j.succ • w j := by
        rw [map_add, map_smul, hTx, map_sum, Finset.smul_sum, smul_zero, zero_add]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, hTw, smul_comm]

end NikolovSegal.Quasisimple.Width
