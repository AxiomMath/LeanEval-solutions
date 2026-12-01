module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.C.Act
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.Sur
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.A.CoverUtil

/-!
# Node `lf-C4`: the Siegel radicals `P = {u(T)}`, `P⁻ = {l(T)}` are covered by one `sur_a`

`conj(d(λ·1)) * spStd μ σ` acts on `u(T)` by `T ↦ μ⁻¹ λ² σ(T)`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.C

open Matrix CFSG.Open NikolovSegal.Quasisimple.Width.Sp
open NikolovSegal.Quasisimple.LargeField.A (CoverSet)

variable {n : ℕ} {K : Type} [Field K]

theorem sp_prodFin_uSp {L : ℕ} (f : Fin L → Matrix (Fin n) (Fin n) K) (hf : ∀ i, (f i)ᵀ = f i) :
    prodFin (fun i => uSp (f i) (hf i)) = uSp (∑ i, f i)
      (by rw [transpose_sum]; exact Finset.sum_congr rfl fun i _ => hf i) := by
  induction L with
  | zero =>
    simp only [prodFin, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact uSp_zero.symm
  | succ L ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    rw [ih (fun i => f i.succ) (fun i => hf _), uSp_mul]
    apply mat_injective
    rw [mat_uSp, mat_uSp, Fin.sum_univ_succ]

theorem sp_prodFin_lSp {L : ℕ} (f : Fin L → Matrix (Fin n) (Fin n) K) (hf : ∀ i, (f i)ᵀ = f i) :
    prodFin (fun i => lSp (f i) (hf i)) = lSp (∑ i, f i)
      (by rw [transpose_sum]; exact Finset.sum_congr rfl fun i _ => hf i) := by
  induction L with
  | zero =>
    simp only [prodFin, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.sum_empty]
    exact lSp_zero.symm
  | succ L ih =>
    simp only [prodFin, List.ofFn_succ, List.prod_cons] at ih ⊢
    rw [ih (fun i => f i.succ) (fun i => hf _), lSp_mul]
    apply mat_injective
    rw [mat_lSp, mat_lSp, Fin.sum_univ_succ]

/-- Entrywise surjectivity for symmetric matrices, from `sur_a` with exponent `2`. -/
theorem sp_sur_sym [Finite K] (hK : 6 < Nat.card K) (e : Fin 4 → K) (he : ∀ i, e i ≠ 0)
    (σ : Fin 4 → (K ≃+* K)) :
    ∃ lam : Fin 4 → Kˣ, ∀ S : Matrix (Fin n) (Fin n) K, Sᵀ = S →
      ∃ t : Fin 4 → Matrix (Fin n) (Fin n) K, (∀ i, (t i)ᵀ = t i) ∧
        S = ∑ i, ((e i * (lam i : K) ^ 2) • (t i).map (σ i) - t i) := by
  obtain ⟨lam, hlam, hsur⟩ := sur_a (F := K) (M := 4) (c := 2) (by norm_num) (by omega) σ e he
    (fun _ => 2) (fun _ => ⟨by norm_num, le_rfl⟩)
  refine ⟨fun i => Units.mk0 (lam i) (hlam i), fun S hS => ?_⟩
  choose ch hch using fun p : Fin n × Fin n => hsur (S p.1 p.2)
  refine ⟨fun i => Matrix.of fun j k => if j ≤ k then ch (j, k) i else ch (k, j) i, fun i => ?_, ?_⟩
  · ext j k
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rcases lt_trichotomy j k with h | h | h
    · simp [h.le, not_le.mpr h]
    · subst h; rfl
    · simp [h.le, not_le.mpr h]
  · ext j k
    rw [Matrix.sum_apply]
    have key : ∀ j k : Fin n, j ≤ k → S j k = ∑ i, ((e i * (lam i) ^ 2) *
        σ i (ch (j, k) i) - ch (j, k) i) := fun j k _ => by
      rw [hch (j, k)]
    rcases le_total j k with h | h
    · rw [key j k h]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [h, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, mul_assoc]
    · have hS' : S j k = S k j := by
        have := congrFun (congrFun hS k) j
        simpa using this
      rw [hS', key k j h]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hjk : j ≤ k
      · have : j = k := le_antisymm hjk h
        subst this
        simp [Matrix.of_apply, smul_eq_mul, Matrix.map_apply, mul_assoc]
      · simp [hjk, Matrix.of_apply, smul_eq_mul, Matrix.map_apply, mul_assoc]

theorem sp_twComm_P (l μ : Kˣ) (σ : K ≃+* K) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    twComm (MulAut.conj (dSp (sclGL n K l)) * spStd n K μ σ) (uSp T h) =
      uSp (((l : K) ^ 2 * ((μ⁻¹ : Kˣ) : K)) • T.map σ - T)
        (by rw [transpose_sub, transpose_smul, ← transpose_map, h]) := by
  rw [twComm, MulAut.mul_apply, sp_spStd_uSp, sp_conj_scalar_uSp, uSp_inv, uSp_mul]
  congr 1
  rw [smul_smul]; abel

theorem sp_twComm_Pm (l μ : Kˣ) (σ : K ≃+* K) (T : Matrix (Fin n) (Fin n) K) (h : Tᵀ = T) :
    twComm (MulAut.conj (dSp (sclGL n K l)) * spStd n K μ σ) (lSp T h) =
      lSp ((((l : K) ^ 2)⁻¹ * (μ : K)) • T.map σ - T)
        (by rw [transpose_sub, transpose_smul, ← transpose_map, h]) := by
  rw [twComm, MulAut.mul_apply, sp_spStd_lSp, sp_conj_scalar_lSp, lSp_inv, lSp_mul]
  congr 1
  rw [smul_smul]; abel

theorem sp_coverP : ∃ K₀ L : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ (μ : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)), ∃ c : Fin L → StatedSp n K,
      CoverSet (Pset n K) Set.univ (fun i => MulAut.conj (c i) * spStd n K (μ i) (σ i)) := by
  refine ⟨6, 4, fun n K _ _ hK μ σ => ?_⟩
  obtain ⟨lam, hlam⟩ := sp_sur_sym (n := n) hK (fun i => ((μ i)⁻¹ : Kˣ)) (fun i => Units.ne_zero _) σ
  refine ⟨fun i => dSp (sclGL n K (lam i)), ?_⟩
  rintro g ⟨S, hS, rfl⟩
  obtain ⟨t, ht, hSt⟩ := hlam S hS
  refine ⟨fun i => uSp (t i) (ht i), fun _ => trivial, ?_⟩
  simp only [sp_twComm_P]
  rw [sp_prodFin_uSp]
  apply mat_injective
  rw [mat_uSp, mat_uSp]
  congr 2
  rw [hSt]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm ((μ i)⁻¹ : Kˣ).val]

theorem sp_coverPm : ∃ K₀ L : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Finite K], K₀ < Nat.card K →
    ∀ (μ : Fin L → Kˣ) (σ : Fin L → (K ≃+* K)), ∃ c : Fin L → StatedSp n K,
      CoverSet (Pmset n K) Set.univ (fun i => MulAut.conj (c i) * spStd n K (μ i) (σ i)) := by
  refine ⟨6, 4, fun n K _ _ hK μ σ => ?_⟩
  obtain ⟨lam, hlam⟩ := sp_sur_sym (n := n) hK (fun i => (μ i : K)) (fun i => Units.ne_zero _) σ
  refine ⟨fun i => dSp (sclGL n K (lam i)⁻¹), ?_⟩
  rintro g ⟨S, hS, rfl⟩
  obtain ⟨t, ht, hSt⟩ := hlam S hS
  refine ⟨fun i => lSp (t i) (ht i), fun _ => trivial, ?_⟩
  simp only [sp_twComm_Pm]
  rw [sp_prodFin_lSp]
  apply mat_injective
  rw [mat_lSp, mat_lSp]
  congr 2
  rw [hSt]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

end NikolovSegal.Quasisimple.LargeField.C
