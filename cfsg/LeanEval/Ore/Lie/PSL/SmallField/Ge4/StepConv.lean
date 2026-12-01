module

public import LeanEval.Ore.Lie.PSL.SourourStep
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.CycBlk
public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {K : Type*} [Field K]

/-- Conversion of the intrinsic Sourour data `(x, φ, w₁, w₂, w₃)` into the matrix data of `step_ge4`. -/
theorem step_of_xphi {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) K) (ρ κ : Fin (m+1) → K)
    (x : Fin (m+1) → K) (φ : (Fin (m+1) → K) →ₗ[K] K)
    (hx : φ x = 1) (hν : φ (A *ᵥ x) = 1) (hind : LinearIndependent K ![x, A *ᵥ x])
    (hr : ∃ w, φ w = 0 ∧ φ (A *ᵥ w) ≠ 0)
    (hρ : ρ ⬝ᵥ x ≠ 0) (hκ : φ κ ≠ 0)
    (w1 w2 w3 : Fin (m+1) → K) (h1 : φ w1 = 0) (h2 : φ w2 = 0) (h3 : φ w3 = 0)
    (hi : LinearIndependent K ![A *ᵥ w1 - w1, A *ᵥ w2 - w2, A *ᵥ x])
    (hn : LinearIndependent K ![w3, A *ᵥ w3 - φ (A *ᵥ w3) • (A *ᵥ x)]) :
    ∃ (B : (Matrix (Fin (m+1)) (Fin (m+1)) K)ˣ) (r c : Fin m → K) (D : Matrix (Fin m) (Fin m) K),
      A = (B : Matrix (Fin (m+1)) (Fin (m+1)) K) * blk 1 r c D * (↑B⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) ∧
      r ≠ 0 ∧ c ≠ 0 ∧ GoodMat (D - vecMulVec c r) ∧
      (ρ ᵥ* (B : Matrix (Fin (m+1)) (Fin (m+1)) K)) 0 ≠ 0 ∧
      ((↑B⁻¹ : Matrix (Fin (m+1)) (Fin (m+1)) K) *ᵥ κ) 0 ≠ 0 := by
  classical
  obtain ⟨w, hw0, hwli⟩ := exists_complement_family φ x hx
  let Bm : Matrix (Fin (m+1)) (Fin (m+1)) K :=
    Matrix.of fun i j => (Fin.cons x w : Fin (m+1) → (Fin (m+1) → K)) j i
  have hBcol : Bm.col = (Fin.cons x w : Fin (m+1) → (Fin (m+1) → K)) := by ext j i; rfl
  have hBu : IsUnit Bm := Matrix.linearIndependent_cols_iff_isUnit.1 (by rw [hBcol]; exact hwli)
  have F1 : ∀ u, Bm *ᵥ u = u 0 • x + ∑ j, u j.succ • w j := by
    intro u; ext i
    simp [Bm, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]
  have F2 : ∀ u, φ (Bm *ᵥ u) = u 0 := by
    intro u; rw [F1]; simp [hx, hw0]
  obtain ⟨Bi, hBBi, hBiB⟩ : ∃ Bi : Matrix (Fin (m+1)) (Fin (m+1)) K, Bm * Bi = 1 ∧ Bi * Bm = 1 :=
    ⟨Bm⁻¹, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu),
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu)⟩
  have hcancel : ∀ v, Bm *ᵥ (Bi *ᵥ v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, hBBi, Matrix.one_mulVec]
  have hcancel' : ∀ v, Bi *ᵥ (Bm *ᵥ v) = v := by
    intro v; rw [Matrix.mulVec_mulVec, hBiB, Matrix.one_mulVec]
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
  have hA00 : A1 0 0 = 1 := by
    rw [hcol, e0, F3, hν]
  have hblk : A1 = blk 1 (fun j => A1 0 j.succ) (fun i => A1 i.succ 0) (fun i j => A1 i.succ j.succ) := by
    conv_lhs => rw [eq_blk A1, hA00]
  set r : Fin m → K := fun j => A1 0 j.succ with hr_def
  set c : Fin m → K := fun i => A1 i.succ 0 with hc_def
  set D : Matrix (Fin m) (Fin m) K := fun i j => A1 i.succ j.succ with hD_def
  have hBiv : ∀ u, (Bi *ᵥ (Bm *ᵥ u)) = u := hcancel'
  have hexp : ∀ z : Fin m → K, Bm *ᵥ (Fin.cons 0 z : Fin (m+1) → K) = ∑ j, z j • w j := by
    intro z; rw [F1]; simp
  have hBiw : ∀ z : Fin m → K, Bi *ᵥ (∑ j, z j • w j) = (Fin.cons 0 z : Fin (m+1) → K) := by
    intro z; rw [← hexp, hcancel']
  have hcoord : ∀ v, φ v = 0 → v = ∑ j, (Bi *ᵥ v) j.succ • w j := by
    intro v hv
    have h := hcancel v
    rw [F1, F3, hv, zero_smul, zero_add] at h
    exact h.symm
  have htail : ∀ z : Fin m → K, (fun j : Fin m => (Bi *ᵥ (∑ j, z j • w j)) j.succ) = z := by
    intro z; rw [hBiw]; funext j; simp
  have hkerinj : ∀ v v', φ v = 0 → φ v' = 0 → (fun j : Fin m => (Bi *ᵥ v) j.succ) = (fun j : Fin m => (Bi *ᵥ v') j.succ) →
      v = v' := by
    intro v v' hv hv' h
    rw [hcoord v hv, hcoord v' hv']
    exact Finset.sum_congr rfl fun j _ => by rw [congrFun h j]
  have hA1blk : ∀ u, Bi *ᵥ (A *ᵥ (Bm *ᵥ u)) = blk 1 r c D *ᵥ u := by
    intro u
    rw [← hblk, show A1 = Bi * A * Bm from rfl, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hAw : ∀ z : Fin m → K, Bi *ᵥ (A *ᵥ (∑ j, z j • w j)) =
      (Fin.cons (r ⬝ᵥ z) (fun i => (D *ᵥ z) i) : Fin (m+1) → K) := by
    intro z
    rw [← hexp, hA1blk, blk_mulVec]
    congr 1
    · simp
    · funext i; simp
  have hAx : Bi *ᵥ (A *ᵥ x) = (Fin.cons 1 c : Fin (m+1) → K) := by
    have := hA1blk (Pi.single 0 1)
    rw [e0] at this
    rw [this]
    have h2 := blk_mulVec (1 : K) r c D 1 (0 : Fin m → K)
    have : (Pi.single 0 1 : Fin (m+1) → K) = Fin.cons 1 (0 : Fin m → K) := by
      ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    rw [this, h2]
    congr 1
    · simp
    · funext i; simp
  have hBix : Bi *ᵥ x = Pi.single 0 1 := by rw [← e0, hcancel']
  refine ⟨⟨Bm, Bi, hBBi, hBiB⟩, r, c, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show A = Bm * blk 1 r c D * Bi
    rw [← hblk]; exact hA1
  · obtain ⟨wr, hwr0, hwr⟩ := hr
    intro hr0
    apply hwr
    have := congrFun (hAw (fun j : Fin m => (Bi *ᵥ wr) j.succ)) 0
    rw [← hcoord wr hwr0, F3, hr0] at this
    simpa using this
  · intro hc0
    have h1 : Bi *ᵥ (A *ᵥ x) = Bi *ᵥ x := by
      rw [hAx, hBix, hc0]
      ext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have h2 : A *ᵥ x = x := by
      rw [← hcancel (A *ᵥ x), h1, hcancel]
    have := LinearIndependent.pair_iff.1 hind 1 (-1) (by rw [h2]; simp)
    simp at this
  · -- GoodMat of the compression
    have hφAu : ∀ z : Fin m → K, φ (A *ᵥ (∑ j, z j • w j)) = r ⬝ᵥ z := by
      intro z
      rw [← F3, hAw z]; simp
    have hSz : ∀ z : Fin m → K, (D - vecMulVec c r) *ᵥ z = fun j : Fin m =>
        (Bi *ᵥ (A *ᵥ (∑ j, z j • w j) - φ (A *ᵥ (∑ j, z j • w j)) • (A *ᵥ x))) j.succ := by
      intro z
      funext j
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAw z, hAx, hφAu z]
      simp [Matrix.sub_mulVec, Matrix.mulVec, vecMulVec_apply, dotProduct]
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hEker : ∀ v, φ (v - φ v • (A *ᵥ x)) = 0 := by
      intro v; rw [map_sub, map_smul, hν]; simp
    refine ⟨?_, ?_⟩
    · intro lam hS
      set z3 : Fin m → K := fun j => (Bi *ᵥ w3) j.succ with hz3
      have hw3 : w3 = ∑ j, z3 j • w j := hcoord w3 h3
      have hS3 := hSz z3
      rw [hS, ← hw3] at hS3
      have hu3 : φ (A *ᵥ w3 - φ (A *ᵥ w3) • (A *ᵥ x)) = 0 := hEker _
      have heq : A *ᵥ w3 - φ (A *ᵥ w3) • (A *ᵥ x) = lam • w3 := by
        refine hkerinj _ _ hu3 (by rw [map_smul, h3]; simp) ?_
        rw [← hS3]
        simp [Matrix.smul_mulVec, hz3, Matrix.mulVec_smul, Matrix.mulVec_smul]
        funext j; simp
      have := LinearIndependent.pair_iff.1 hn (-lam) 1 (by rw [heq]; module)
      simp at this
    · set z1 : Fin m → K := fun j => (Bi *ᵥ w1) j.succ with hz1
      set z2 : Fin m → K := fun j => (Bi *ᵥ w2) j.succ with hz2
      have hw1 : w1 = ∑ j, z1 j • w j := hcoord w1 h1
      have hw2 : w2 = ∑ j, z2 j • w j := hcoord w2 h2
      set u1 : Fin (m+1) → K := A *ᵥ w1 - φ (A *ᵥ w1) • (A *ᵥ x) - w1 with hu1
      set u2 : Fin (m+1) → K := A *ᵥ w2 - φ (A *ᵥ w2) • (A *ᵥ x) - w2 with hu2
      have hu1k : φ u1 = 0 := by rw [hu1, map_sub, hEker, h1]; simp
      have hu2k : φ u2 = 0 := by rw [hu2, map_sub, hEker, h2]; simp
      have hS1 : (D - vecMulVec c r - 1) *ᵥ z1 = fun j : Fin m => (Bi *ᵥ u1) j.succ := by
        have h := hSz z1
        rw [← hw1] at h
        rw [Matrix.sub_mulVec, h, Matrix.one_mulVec]
        funext j
        simp only [Pi.sub_apply, hz1, hu1, Matrix.mulVec_sub]
      have hS2 : (D - vecMulVec c r - 1) *ᵥ z2 = fun j : Fin m => (Bi *ᵥ u2) j.succ := by
        have h := hSz z2
        rw [← hw2] at h
        rw [Matrix.sub_mulVec, h, Matrix.one_mulVec]
        funext j
        simp only [Pi.sub_apply, hz2, hu2, Matrix.mulVec_sub]
      have hli : LinearIndependent K ![fun j : Fin m => (Bi *ᵥ u1) j.succ, fun j : Fin m => (Bi *ᵥ u2) j.succ] := by
        rw [LinearIndependent.pair_iff]
        intro a b hab
        have hab' : (fun j : Fin m => (Bi *ᵥ (a • u1 + b • u2)) j.succ) =
            fun j : Fin m => (Bi *ᵥ (0 : Fin (m+1) → K)) j.succ := by
          funext j
          have := congrFun hab j
          simpa [Matrix.mulVec_add, Matrix.mulVec_smul] using this
        have hz := hkerinj _ _ (by rw [map_add, map_smul, map_smul, hu1k, hu2k]; simp) (by simp) hab'
        have key := Fintype.linearIndependent_iff.1 hi ![a, b, -(a * φ (A *ᵥ w1) + b * φ (A *ᵥ w2))]
          (by
            simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
            have e : a • (A *ᵥ w1 - w1) + b • (A *ᵥ w2 - w2) + (-(a * φ (A *ᵥ w1) + b * φ (A *ᵥ w2))) • (A *ᵥ x)
                = a • u1 + b • u2 := by simp only [hu1, hu2]; module
            rw [e]; exact hz)
        exact ⟨key 0, key 1⟩
      set M : Matrix (Fin m) (Fin m) K := D - vecMulVec c r - 1 with hM
      have hfam : LinearIndependent K (fun i : Fin 2 => M *ᵥ (![z1, z2] i)) := by
        have : (fun i : Fin 2 => M *ᵥ (![z1, z2] i)) =
            ![fun j : Fin m => (Bi *ᵥ u1) j.succ, fun j : Fin m => (Bi *ᵥ u2) j.succ] := by
          funext i; fin_cases i
          · simpa using hS1
          · simpa using hS2
        rw [this]; exact hli
      let f' : Fin 2 → LinearMap.range M.mulVecLin := fun i => ⟨M *ᵥ (![z1, z2] i), ⟨_, rfl⟩⟩
      have hf' : LinearIndependent K f' :=
        LinearIndependent.of_comp (LinearMap.range M.mulVecLin).subtype hfam
      have := hf'.fintype_card_le_finrank
      simpa [Matrix.rank] using this
  · show (ρ ᵥ* Bm) 0 ≠ 0
    simpa [Matrix.vecMul, dotProduct, Bm] using hρ
  · show (Bi *ᵥ κ) 0 ≠ 0
    rw [F3]; exact hκ

end CFSG.LeanEval.Ore
