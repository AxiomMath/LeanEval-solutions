module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelField
public import LeanEval.Ore.Lie.POmegaPlus.SiegelStep
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# `exists_siegelRegular`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

section field

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L]

theorem frob_pow_apply (i : ℕ) (x : L) :
    ((FiniteField.frobeniusAlgHom K L) ^ i) x = x ^ (Fintype.card K ^ i) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, AlgHom.mul_apply, ih, FiniteField.frobeniusAlgHom_apply, ← pow_mul, pow_succ']

theorem hneg_of_generator (n : ℕ) (hn : 3 ≤ n) (hrank : Module.finrank K L = n)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) :
    ∀ i < Module.finrank K L,
      ((FiniteField.frobeniusAlgHom K L) ^ i) (g : L) * (g : L) ≠ 1 := by
  intro i hi h
  rw [frob_pow_apply, ← pow_succ] at h
  have hq : 2 ≤ Fintype.card K := by
    have := Finite.one_lt_card (α := K); rwa [Nat.card_eq_fintype_card] at this
  have hcard : Nat.card L = Fintype.card K ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := L), hrank]; simp [Nat.card_eq_fintype_card]
  have hord : orderOf g = Fintype.card K ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hcard]
  have hdvd : orderOf g ∣ Fintype.card K ^ i + 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    ext; simpa using h
  have hpos : 0 < Fintype.card K ^ i + 1 := Nat.succ_pos _
  have hle := Nat.le_of_dvd hpos hdvd
  rw [hord] at hle
  have h2 : Fintype.card K ^ n = Fintype.card K ^ (n - 1) * Fintype.card K := by
    rw [← pow_succ]; congr 1; omega
  have h3 : 4 ≤ Fintype.card K ^ (n - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Fintype.card K ^ (n - 1) := Nat.pow_le_pow_left hq _
  have h4 : Fintype.card K ^ i ≤ Fintype.card K ^ (n - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 1 ≤ Fintype.card K ^ n := Nat.one_le_pow _ _ (by omega)
  have h6 : 2 * Fintype.card K ^ (n - 1) ≤ Fintype.card K ^ n := by
    rw [h2, mul_comm]; exact Nat.mul_le_mul_left _ hq
  omega

end field



section matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- Pure matrix lemma: from "no `X` with `M X M = X`" and a Gram twist `Mᵀ G = G M`. -/
theorem regular_of_twist (M G : Matrix (Fin n) (Fin n) K) (hG : IsUnit G.det)
    (hMG : Mᵀ * G = G * M) (hcore : ∀ X : Matrix (Fin n) (Fin n) K, M * X * M = X → X = 0) :
    (∀ B : Matrix (Fin n) (Fin n) K, Mᵀ * B * M = B → B = 0) ∧
    (∀ C : Matrix (Fin n) (Fin n) K, M * C * Mᵀ = C → C = 0) := by
  have h1 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hG
  have h2 : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hG
  constructor
  · intro B hB
    have hcomm : G⁻¹ * Mᵀ = M * G⁻¹ := by
      calc G⁻¹ * Mᵀ = G⁻¹ * Mᵀ * (G * G⁻¹) := by rw [h2, Matrix.mul_one]
        _ = G⁻¹ * (Mᵀ * G) * G⁻¹ := by simp only [Matrix.mul_assoc]
        _ = M * G⁻¹ := by rw [hMG]; simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
    have hX : M * (G⁻¹ * B) * M = G⁻¹ * B := by
      calc M * (G⁻¹ * B) * M = (M * G⁻¹) * B * M := by simp only [Matrix.mul_assoc]
        _ = (G⁻¹ * Mᵀ) * B * M := by rw [hcomm]
        _ = G⁻¹ * (Mᵀ * B * M) := by simp only [Matrix.mul_assoc]
        _ = G⁻¹ * B := by rw [hB]
    have := hcore _ hX
    calc B = G * (G⁻¹ * B) := by rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
      _ = 0 := by rw [this, Matrix.mul_zero]
  · intro C hC
    have hX : M * (C * G) * M = C * G := by
      calc M * (C * G) * M = M * C * (G * M) := by simp only [Matrix.mul_assoc]
        _ = M * C * (Mᵀ * G) := by rw [hMG]
        _ = (M * C * Mᵀ) * G := by simp only [Matrix.mul_assoc]
        _ = C * G := by rw [hC]
    have := hcore _ hX
    calc C = (C * G) * G⁻¹ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = 0 := by rw [this, Matrix.zero_mul]

end matrix



section bridge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L] {n : ℕ}

theorem core_matrix (b : Module.Basis (Fin n) K L) (g : Lˣ)
    (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (hneg : ∀ i < Module.finrank K L,
      ((FiniteField.frobeniusAlgHom K L) ^ i) (g : L) * (g : L) ≠ 1)
    (X : Matrix (Fin n) (Fin n) K)
    (hX : Algebra.leftMulMatrix b (g : L) * X * Algebra.leftMulMatrix b (g : L) = X) : X = 0 := by
  have hT : ∀ x, (g : L) * (Matrix.toLin b b X) ((g : L) * x) = (Matrix.toLin b b X) x := by
    intro x
    have h := congrArg (Matrix.toLin b b) hX
    rw [Matrix.toLin_mul b b b, Matrix.toLin_mul b b b] at h
    have hm : Matrix.toLin b b (Algebra.leftMulMatrix b (g : L)) = LinearMap.mulLeft K (g : L) := by
      rw [← Algebra.toMatrix_lmul_eq]; exact Matrix.toLin_toMatrix b b _
    rw [hm] at h
    have := LinearMap.congr_fun h x
    simpa using this
  have := no_intertwiner g hg hneg _ hT
  apply (Matrix.toLin b b).injective
  rw [this, map_zero]

theorem trace_sum_repr (b : Module.Basis (Fin n) K L) (y z : L) :
    ∑ k, b.repr y k • Algebra.trace K L (b k * z) = Algebra.trace K L (y * z) := by
  calc ∑ k, b.repr y k • Algebra.trace K L (b k * z)
      = Algebra.trace K L ((∑ k, b.repr y k • b k) * z) := by
        rw [Finset.sum_mul, map_sum]
        simp only [smul_mul_assoc, map_smul]
    _ = Algebra.trace K L (y * z) := by rw [b.sum_repr]

theorem gram_twist (b : Module.Basis (Fin n) K L) (y : L) :
    (Algebra.leftMulMatrix b y)ᵀ * Algebra.traceMatrix K b =
      Algebra.traceMatrix K b * Algebra.leftMulMatrix b y := by
  ext i j
  have e1 : ((Algebra.leftMulMatrix b y)ᵀ * Algebra.traceMatrix K b) i j =
      Algebra.trace K L (y * b i * b j) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Algebra.leftMulMatrix_eq_repr_mul, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply]
    rw [← trace_sum_repr b (y * b i) (b j)]
    simp [smul_eq_mul]
  have e2 : (Algebra.traceMatrix K b * Algebra.leftMulMatrix b y) i j =
      Algebra.trace K L (b i * (y * b j)) := by
    rw [Matrix.mul_apply]
    simp only [Algebra.leftMulMatrix_eq_repr_mul, Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    rw [mul_comm (b i) (y * b j), ← trace_sum_repr b (y * b j) (b i)]
    simp only [smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (b i) (b k), mul_comm]
  rw [e1, e2]; congr 1; ring

end bridge



/-- (R1) Existence of a Singer-type Siegel-regular `s` over every finite field, `n ≥ 3`. -/
theorem exists_siegelRegular (n : ℕ) (hn : 3 ≤ n) (K : Type) [Field K] [Finite K] :
    ∃ s : GL (Fin n) K, SiegelRegular s := by
  classical
  haveI : Fintype K := Fintype.ofFinite K
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  haveI : NeZero n := ⟨by omega⟩
  let L := FiniteField.Extension K p n
  have hrank : Module.finrank K L = n := FiniteField.finrank_extension K p n
  haveI : Finite L := inferInstance
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  let b : Module.Basis (Fin n) K L := Module.finBasisOfFinrankEq K L hrank
  have hneg := hneg_of_generator (K := K) (L := L) n hn hrank g hg
  have hcore := core_matrix b g hg hneg
  let M := Algebra.leftMulMatrix b (g : L)
  have hinv : M * Algebra.leftMulMatrix b ((g⁻¹ : Lˣ) : L) = 1 := by
    rw [← map_mul]; simp
  have hinv' : Algebra.leftMulMatrix b ((g⁻¹ : Lˣ) : L) * M = 1 := by
    rw [← map_mul]; simp
  let s : GL (Fin n) K := ⟨M, Algebra.leftMulMatrix b ((g⁻¹ : Lˣ) : L), hinv, hinv'⟩
  haveI : Algebra.IsSeparable K L := inferInstance
  have hG : IsUnit (Algebra.traceMatrix K b).det := by
    rw [isUnit_iff_ne_zero, Algebra.traceMatrix_of_basis]
    exact det_traceForm_ne_zero b
  obtain ⟨h1, h2⟩ := regular_of_twist M _ hG (gram_twist b (g : L)) hcore
  exact ⟨s, fun B _ h => h1 B h, fun C _ h => h2 C h⟩

end CFSG.LeanEval.Ore
