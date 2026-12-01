module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.GaloisField

public section

namespace CFSG.LeanEval.Ore.F2

open Matrix Module

universe u

variable {K : Type u} [Field K] [Fintype K]

theorem scalar01 (hK : Fintype.card K = 2) (s : K) : s = 0 ∨ s = 1 := by
  classical
  by_contra h
  rw [not_or] at h
  have h3 : ({0, 1, s} : Finset K).card = 3 := by
    rw [Finset.card_eq_three]
    exact ⟨0, 1, s, zero_ne_one, Ne.symm h.1, Ne.symm h.2, rfl⟩
  have := Finset.card_le_univ ({0, 1, s} : Finset K)
  omega

theorem two_eq_zero (hK : Fintype.card K = 2) : (2 : K) = 0 := by
  have := FiniteField.cast_card_eq_zero K
  rw [hK] at this
  simpa using this

theorem add_self_eq_zero (hK : Fintype.card K = 2) (a : K) : a + a = 0 := by
  rw [← two_mul, two_eq_zero hK, zero_mul]


/-- Solvability of a linear system `x ⬝ᵥ v i = b i` (duality criterion). -/
theorem exists_dot_eq {n m : ℕ} (v : Fin m → Fin n → K) (b : Fin m → K)
    (h : ∀ s : Fin m → K, ∑ i, s i • v i = 0 → ∑ i, s i * b i = 0) :
    ∃ x : Fin n → K, ∀ i, x ⬝ᵥ v i = b i := by
  classical
  let W : Matrix (Fin m) (Fin n) K := Matrix.of v
  by_contra hno
  have hb : b ∉ LinearMap.range W.mulVecLin := by
    rintro ⟨x, hx⟩
    apply hno
    refine ⟨x, fun i => ?_⟩
    have := congrFun hx i
    simpa [W, Matrix.mulVec, dotProduct, mul_comm] using this
  obtain ⟨ψ, hψb, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hb inferInstance
  set s : Fin m → K := fun i => ψ (Pi.single i 1) with hs
  have hψy : ∀ y : Fin m → K, ψ y = ∑ i, y i * s i := by
    intro y
    have := LinearMap.pi_apply_eq_sum_univ ψ y
    have e : ∀ i, (Pi.single i (1 : K) : Fin m → K) = fun j => if i = j then 1 else 0 := by
      intro i; ext j; simp [Pi.single_apply, eq_comm]
    simp only [hs, e]
    simpa [smul_eq_mul] using this
  have hsum : ∑ i, s i • v i = 0 := by
    ext j
    have h1 : ψ (W.mulVecLin (Pi.single j 1)) = 0 := by
      have : W.mulVecLin (Pi.single j 1) ∈ LinearMap.range W.mulVecLin := ⟨_, rfl⟩
      have h2 : ψ (W.mulVecLin (Pi.single j 1)) ∈ (LinearMap.range W.mulVecLin).map ψ :=
        Submodule.mem_map_of_mem this
      rw [hψ] at h2
      simpa using h2
    rw [hψy] at h1
    simpa [W, Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.single_apply] using h1
  have := h s hsum
  apply hψb
  rw [hψy]
  simpa [mul_comm] using this


theorem natCard_eq_two_pow (hK : Fintype.card K = 2) (V : Type*) [AddCommGroup V] [Module K V]
    [Module.Finite K V] : Nat.card V = 2 ^ finrank K V := by
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, hK]

open scoped Classical in
/-- A consistent system of `m` equations in `Fin n → K` has at least `2^(n-m)` solutions. -/
theorem card_solset_ge (hK : Fintype.card K = 2) {n m : ℕ} (v : Fin m → Fin n → K) (b : Fin m → K)
    (x0 : Fin n → K) (hx0 : ∀ i, x0 ⬝ᵥ v i = b i) :
    2 ^ (n - m) ≤ (Finset.univ.filter fun x : Fin n → K => ∀ i, x ⬝ᵥ v i = b i).card := by
  classical
  let W : Matrix (Fin m) (Fin n) K := Matrix.of v
  have hker : 2 ^ (n - m) ≤ Nat.card (LinearMap.ker W.mulVecLin) := by
    rw [natCard_eq_two_pow hK]
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    have h2 : finrank K (LinearMap.range W.mulVecLin) ≤ m := by
      calc finrank K (LinearMap.range W.mulVecLin) ≤ finrank K (Fin m → K) :=
            Submodule.finrank_le _
        _ = m := by simp
    simp only [finrank_fin_fun] at h1
    omega
  refine hker.trans ?_
  have : Nat.card (LinearMap.ker W.mulVecLin) ≤
      Nat.card {x : Fin n → K // ∀ i, x ⬝ᵥ v i = b i} := by
    refine Nat.card_le_card_of_injective
      (fun y => ⟨y.1 + x0, fun i => ?_⟩) ?_
    · have hy := y.2
      rw [LinearMap.mem_ker] at hy
      have := congrFun hy i
      simp only [W, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.zero_apply] at this
      rw [add_dotProduct, hx0 i]
      have h2 : y.1 ⬝ᵥ v i = 0 := by simpa [dotProduct, mul_comm] using this
      rw [h2, zero_add]
    · intro y1 y2 h
      apply Subtype.ext
      have := congrArg Subtype.val h
      simpa using this
  refine this.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]


open scoped Classical in
theorem half_card (hK : Fintype.card K = 2) {n : ℕ} (S : Submodule K (Fin n → K))
    (c : Fin n → K) :
    2 * (Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 1).card ≤
      (Finset.univ.filter fun x : Fin n → K => x ∈ S).card := by
  set F1 := Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 1 with hF1
  set F0 := Finset.univ.filter fun x : Fin n → K => x ∈ S ∧ c ⬝ᵥ x = 0 with hF0
  have hsplit : (Finset.univ.filter fun x : Fin n → K => x ∈ S).card = F1.card + F0.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [hF1, hF0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hx
        rcases scalar01 hK (c ⬝ᵥ x) with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl ⟨hx, h⟩
      · rintro (h | h) <;> exact h.1
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact zero_ne_one (h2.2.symm.trans h1.2)
  have hle : F1.card ≤ F0.card := by
    rcases F1.eq_empty_or_nonempty with h | ⟨s0, hs0⟩
    · rw [h]; simp
    · refine Finset.card_le_card_of_injOn (fun x => x - s0) ?_ ?_
      · intro x hx
        simp only [hF1, hF0, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
          Finset.mem_filter] at hx hs0 ⊢
        refine ⟨S.sub_mem hx.1 hs0.1, ?_⟩
        rw [dotProduct_sub, hx.2, hs0.2, sub_self]
      · intro x _ y _ h
        simpa using h
  omega


/-- left kernel of a matrix has dimension `n - rank`. -/
theorem finrank_ker_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    finrank K (LinearMap.ker (Matrix.vecMulLinear M)) + M.rank = n := by
  have h : Matrix.vecMulLinear M = Mᵀ.mulVecLin := by
    ext l i
    simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply]
  rw [h, ← Matrix.rank_transpose M]
  have := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
  simp only [finrank_fin_fun] at this
  rw [Matrix.rank]
  omega

/-- the subspace `{l | l M ∈ span r0}`. -/
@[expose] def S12 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (r0 : Fin n → K) :
    Submodule K (Fin n → K) :=
  Submodule.comap (Matrix.vecMulLinear M) (Submodule.span K {r0})

theorem finrank_S12 {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (r0 : Fin n → K) :
    finrank K (S12 M r0) + M.rank ≤ n + 1 := by
  have h1 := LinearMap.lift_rank_comap_le (f := Matrix.vecMulLinear M) (Submodule.span K {r0})
  simp only [Cardinal.lift_id] at h1
  have h2 := finrank_ker_vecMul M
  have h3 : finrank K (Submodule.span K {r0}) ≤ 1 := by
    simpa using finrank_span_le_card (R := K) ({r0} : Set (Fin n → K))
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  have h4 : finrank K (S12 M r0) ≤ finrank K (Submodule.span K {r0}) +
      finrank K (LinearMap.ker (Matrix.vecMulLinear M)) := by exact_mod_cast h1
  omega


theorem finrank_ker_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    finrank K (LinearMap.ker M.mulVecLin) + M.rank = n := by
  have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  simp only [finrank_fin_fun] at this
  rw [Matrix.rank]
  omega

theorem vec_eq_of_add_eq_zero (hK : Fintype.card K = 2) {n : ℕ} {a b : Fin n → K}
    (h : a + b = 0) : a = b := by
  ext i
  have h1 := congrFun h i
  simp only [Pi.add_apply, Pi.zero_apply] at h1
  rcases scalar01 hK (a i) with ha | ha <;> rcases scalar01 hK (b i) with hb | hb <;>
    simp_all [add_self_eq_zero hK]


theorem finrank_le_map_add_inf_ker {V W : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (p : Submodule K V) :
    finrank K p ≤ finrank K (p.map f) + finrank K (p ⊓ LinearMap.ker f : Submodule K V) := by
  have h := LinearMap.finrank_range_add_finrank_ker (f.domRestrict p)
  rw [LinearMap.range_domRestrict] at h
  have h2 : finrank K ((LinearMap.ker (f.domRestrict p)).map p.subtype) ≤
      finrank K (p ⊓ LinearMap.ker f : Submodule K V) := by
    apply Submodule.finrank_mono
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, ?_⟩
    simpa [LinearMap.mem_ker] using hx
  rw [Submodule.finrank_map_subtype_eq] at h2
  omega

open scoped Classical in
theorem exists_two_nonzero (hK : Fintype.card K = 2) {n : ℕ} (W : Submodule K (Fin n → K))
    (h : 2 ≤ finrank K W) : ∃ a ∈ W, ∃ b ∈ W, a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  have hc : (Finset.univ.filter fun x : Fin n → K => x ∈ W).card = 2 ^ finrank K W := by
    rw [← natCard_eq_two_pow hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h4 : 4 ≤ (Finset.univ.filter fun x : Fin n → K => x ∈ W).card := by
    rw [hc]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ finrank K W := Nat.pow_le_pow_right (by norm_num) h
  by_contra hno
  push Not at hno
  by_cases h1 : ∃ a ∈ W, a ≠ 0
  · obtain ⟨a, ha, ha0⟩ := h1
    have : (Finset.univ.filter fun x : Fin n → K => x ∈ W) ⊆ {0, a} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have := hno x hx a ha hx0 ha0
        simp [this]
    have := Finset.card_le_card this
    have h2 : ({0, a} : Finset (Fin n → K)).card ≤ 2 := Finset.card_le_two
    omega
  · push Not at h1
    have : (Finset.univ.filter fun x : Fin n → K => x ∈ W) ⊆ {0} := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp [h1 x hx]
    have := Finset.card_le_card this
    simp at this
    omega

end CFSG.LeanEval.Ore.F2