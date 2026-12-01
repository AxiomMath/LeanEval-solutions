module

public import LeanEval.Ore.Lie.PSL.SmallField.Ge4.XPhiDef
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# `XPhiData` for `A = α • 1 + ψ(·) u` (rank-one perturbation of a scalar), `N = 3`
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

theorem rank_le_one_of_range {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (w : Fin n → K) (h : ∀ v, B *ᵥ v ∈ Submodule.span K {w}) : B.rank ≤ 1 := by
  unfold Matrix.rank
  calc Module.finrank K (LinearMap.range B.mulVecLin)
      ≤ Module.finrank K (Submodule.span K {w}) := by
        apply Submodule.finrank_mono
        rintro _ ⟨v, rfl⟩
        exact h v
    _ ≤ 1 := by
        have := finrank_span_finset_le_card (R := K) ({w} : Finset (Fin n → K))
        rw [Finset.coe_singleton] at this
        exact le_trans this (by simp)

theorem apply_eq_sum3 {K : Type*} [Field K] (ψ : (Fin 3 → K) →ₗ[K] K) (v : Fin 3 → K) :
    ψ v = v 0 * ψ (Pi.single 0 1) + v 1 * ψ (Pi.single 1 1) + v 2 * ψ (Pi.single 2 1) := by
  have : v = v 0 • (Pi.single 0 1 : Fin 3 → K) + v 1 • (Pi.single 1 1 : Fin 3 → K)
      + v 2 • (Pi.single 2 1 : Fin 3 → K) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [this]
  simp [map_add, map_smul]

theorem det_rankone {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) (α : K)
    (u : Fin 3 → K) (ψ : (Fin 3 → K) →ₗ[K] K) (h : ∀ v, A *ᵥ v = α • v + ψ v • u) :
    A.det = α ^ 2 * (α + ψ u) := by
  have hA : A = Matrix.of fun i j => (if i = j then α else 0) + u i * ψ (Pi.single j 1) := by
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.of_apply]
    rw [show A i j = A.col j i from rfl, this]
    by_cases hij : i = j <;> simp [hij, Pi.single_apply, mul_comm]
  rw [hA, apply_eq_sum3 ψ u, Matrix.det_fin_three]
  simp
  ring

/-- the facts about `(α, u, ψ)` coming from `GoodMat` and the determinant -/
theorem rankone_basic {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) (hA : GoodMat A)
    (hdet : A.det = 1) (α : K) (u : Fin 3 → K) (ψ : (Fin 3 → K) →ₗ[K] K)
    (h : ∀ v, A *ᵥ v = α • v + ψ v • u) :
    α ≠ 0 ∧ α ≠ 1 ∧ α ^ 2 * (α + ψ u) = 1 ∧ ψ ≠ 0 ∧ u ≠ 0 := by
  have hd := det_rankone A α u ψ h
  have hsq : α ^ 2 * (α + ψ u) = 1 := by rw [← hd]; exact hdet
  refine ⟨?_, ?_, hsq, ?_, ?_⟩
  · rintro rfl; simp at hsq
  · rintro rfl
    have := rank_le_one_of_range (A - 1) u (fun v => by
      rw [Matrix.sub_mulVec, h v]
      simp only [one_smul, Matrix.one_mulVec, add_sub_cancel_left]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))
    exact absurd hA.2 (by omega)
  · rintro rfl
    apply hA.1 α
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply] using this
  · rintro rfl
    apply hA.1 α
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simp [Matrix.mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply] using this

/-- the linear functional `v ↦ ρ ⬝ᵥ v` -/
def dotL {K : Type*} [Field K] (ρ : Fin 3 → K) : (Fin 3 → K) →ₗ[K] K where
  toFun v := ρ ⬝ᵥ v
  map_add' a b := dotProduct_add _ _ _
  map_smul' c a := by simp

theorem exists_good_x_rankone {K : Type*} [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix (Fin 3) (Fin 3) K) (hA : GoodMat A) (hdet : A.det = 1) (α : K)
    (u : Fin 3 → K) (ψ : (Fin 3 → K) →ₗ[K] K) (h : ∀ v, A *ᵥ v = α • v + ψ v • u)
    (ρ κ : Fin 3 → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) :
    ∃ x : Fin 3 → K, ψ x = 1 ∧ x ∉ Submodule.span K {u} ∧ ρ ⬝ᵥ x ≠ 0 ∧
      (A - 1) *ᵥ x ∉ Submodule.span K {κ} := by
  obtain ⟨hα0, hα1, hsq, hψ, hu⟩ := rankone_basic A hA hdet α u ψ h
  classical
  let TL : (Fin 3 → K) →ₗ[K] (Fin 3 → K) := (A - 1).mulVecLin
  let p : Fin 4 → Submodule K (Fin 3 → K) :=
    ![LinearMap.ker ψ, Submodule.span K {u}, LinearMap.ker (dotL ρ),
      Submodule.comap TL (Submodule.span K {κ})]
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i
    fin_cases i
    · show LinearMap.ker ψ ≠ ⊤
      intro hk
      apply hψ
      refine LinearMap.ext fun v => ?_
      have : v ∈ LinearMap.ker ψ := hk ▸ Submodule.mem_top
      simpa using this
    · show Submodule.span K {u} ≠ ⊤
      intro hk
      have h1 : Module.finrank K (Submodule.span K {u}) ≤ 1 := by
        have := finrank_span_finset_le_card (R := K) ({u} : Finset (Fin 3 → K))
        rw [Finset.coe_singleton] at this
        exact le_trans this (by simp)
      rw [hk, finrank_top] at h1
      simp at h1
    · show LinearMap.ker (dotL ρ) ≠ ⊤
      intro hk
      obtain ⟨i, hi⟩ : ∃ i, ρ i ≠ 0 := by
        by_contra hcon
        exact hρ (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
      have : Pi.single i (1 : K) ∈ LinearMap.ker (dotL ρ) := hk ▸ Submodule.mem_top
      simp [dotL] at this
      exact hi this
    · show Submodule.comap TL (Submodule.span K {κ}) ≠ ⊤
      intro hk
      have := rank_le_one_of_range (A - 1) κ (fun v => by
        have : v ∈ Submodule.comap TL (Submodule.span K {κ}) := hk ▸ Submodule.mem_top
        exact this)
      exact absurd hA.2 (by omega)
  have hcard : ∀ n : ℕ, n < Nat.card K → (n : ℕ∞) < ENat.card K := by
    intro n hn
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hn
  have key : ∃ x : Fin 3 → K, x ∉ p 0 ∧ x ∉ p 1 ∧ x ∉ p 2 ∧ x ∉ p 3 := by
    by_cases hs : ψ u = 0
    · have h1 : p 1 ≤ p 0 := by
        show Submodule.span K {u} ≤ LinearMap.ker ψ
        rw [Submodule.span_le]
        intro w hw
        rw [Set.mem_singleton_iff] at hw
        simp [hw, hs]
      have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt ({0, 2, 3} : Finset (Fin 4)) p hp
        (by simpa using hcard 3 (by omega))
      obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset this
      simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iUnion, SetLike.mem_coe,
        exists_prop, not_exists, not_and] at hx
      exact ⟨x, hx 0 (Or.inl rfl), fun h' => hx 0 (Or.inl rfl) (h1 h'), hx 2 (by simp),
        hx 3 (by simp)⟩
    · have h5 : 5 ≤ Nat.card K := by
        by_contra hlt
        have h44 : Nat.card K = 4 := by omega
        have : Fintype K := Fintype.ofFinite K
        have hq : Fintype.card K = 4 := by rw [← Nat.card_eq_fintype_card]; exact h44
        have h3 : α ^ 3 = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one α hα0
          rwa [hq] at this
        apply hs
        have : α ^ 2 * ψ u = 0 := by linear_combination hsq - h3
        simpa [hα0] using this
      have := Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (Finset.univ : Finset (Fin 4)) p
        hp (by simpa using hcard 4 (by omega))
      obtain ⟨x, -, hx⟩ := Set.exists_of_ssubset this
      simp only [Finset.mem_univ, Set.mem_iUnion, SetLike.mem_coe, exists_prop, true_and,
        not_exists] at hx
      exact ⟨x, hx 0, hx 1, hx 2, hx 3⟩
  obtain ⟨x0, h0, h1, h2, h3⟩ := key
  have hm : ψ x0 ≠ 0 := h0
  refine ⟨(ψ x0)⁻¹ • x0, by simp [hm], ?_, ?_, ?_⟩
  · intro hmem
    apply h1
    have := Submodule.smul_mem _ (ψ x0) hmem
    rwa [smul_smul, mul_inv_cancel₀ hm, one_smul] at this
  · simp only [dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hm) h2
  · intro hmem
    apply h3
    have := Submodule.smul_mem _ (ψ x0) hmem
    rw [← Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hm, one_smul] at this
    exact this

theorem xphi_of_rankone {K : Type*} [Field K] [Finite K] (h4 : 4 ≤ Nat.card K)
    (A : Matrix (Fin 3) (Fin 3) K) (hA : GoodMat A) (hdet : A.det = 1) (α : K)
    (u : Fin 3 → K) (ψ : (Fin 3 → K) →ₗ[K] K) (h : ∀ v, A *ᵥ v = α • v + ψ v • u)
    (ρ κ : Fin 3 → K) (hρ : ρ ≠ 0) (hκ : κ ≠ 0) : XPhiData A ρ κ := by
  classical
  obtain ⟨hα0, hα1, hsq, hψ, hu⟩ := rankone_basic A hA hdet α u ψ h
  obtain ⟨x, hψx, hxu, hρx, hTx⟩ := exists_good_x_rankone h4 A hA hdet α u ψ h ρ κ hρ hκ
  set s := ψ u with hs
  have ha : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have hAx : A *ᵥ x = α • x + u := by rw [h x, hψx, one_smul]
  have hTxe : (A - 1) *ᵥ x = (α - 1) • x + u := by
    rw [Matrix.sub_mulVec, hAx, Matrix.one_mulVec]; module
  -- linear independence of `x, u`
  have hxu' : ∀ c d : K, c • x + d • u = 0 → c = 0 ∧ d = 0 := by
    intro c d hcd
    have hc : c = 0 := by
      by_contra hc
      apply hxu
      have : x = (-(d / c)) • u := by
        have h2 : c • x = -(d • u) := eq_neg_of_add_eq_zero_left hcd
        calc x = c⁻¹ • (c • x) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • (-(d • u)) := by rw [h2]
          _ = (-(d / c)) • u := by rw [smul_neg, smul_smul, ← neg_smul, div_eq_inv_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
    subst hc
    simp only [zero_smul, zero_add] at hcd
    exact ⟨rfl, (smul_eq_zero.mp hcd).resolve_right hu⟩
  have hli2 : LinearIndependent K ![x, u] := by
    rw [LinearIndependent.pair_iff]; exact hxu'
  obtain ⟨z, hz3⟩ := exists_linearIndependent_cons_of_lt_finrank hli2
    (by simp : 2 < Module.finrank K (Fin 3 → K))
  have hfam : (Fin.cons z ![x, u] : Fin 3 → (Fin 3 → K)) = ![z, x, u] := by
    ext i; fin_cases i <;> rfl
  rw [hfam] at hz3
  have hz : ∀ cz cx cu : K, cz • z + cx • x + cu • u = 0 → cz = 0 ∧ cx = 0 ∧ cu = 0 := by
    intro cz cx cu hc
    have := Fintype.linearIndependent_iff.mp hz3 ![cz, cx, cu]
      (by simpa [Fin.sum_univ_three] using hc)
    exact ⟨this 0, this 1, this 2⟩
  let b : Module.Basis (Fin 3) K (Fin 3 → K) :=
    basisOfLinearIndependentOfCardEqFinrank hz3 (by simp)
  have hb : ⇑b = ![z, x, u] := by simp [b]
  -- coordinates of κ
  obtain ⟨η, ξ, ζ, hκc⟩ : ∃ η ξ ζ : K, κ = η • z + ξ • x + ζ • u := by
    refine ⟨b.repr κ 0, b.repr κ 1, b.repr κ 2, ?_⟩
    conv_lhs => rw [← b.sum_repr κ]
    simp [Fin.sum_univ_three, hb]
  have hne : ¬ (η = 0 ∧ ξ + ζ * (1 - α) = 0) := by
    rintro ⟨h1, h2⟩
    apply hTx
    have hζ : ζ ≠ 0 := by
      rintro rfl
      apply hκ
      have : ξ = 0 := by simpa using h2
      rw [hκc, h1, this]; simp
    have : κ = ζ • ((A - 1) *ᵥ x) := by
      rw [hTxe, hκc, h1]
      have : ξ = ζ * (α - 1) := by linear_combination h2
      rw [this]; module
    have h3 : (A - 1) *ᵥ x = ζ⁻¹ • κ := by
      rw [this, smul_smul, inv_mul_cancel₀ hζ, one_smul]
    rw [h3]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self κ)
  -- choose `t`
  obtain ⟨t, htz, htκ⟩ : ∃ t : K, t ≠ ψ z ∧ η * t + (ξ + ζ * (1 - α)) ≠ 0 := by
    by_cases hη : η = 0
    · have hc : ξ + ζ * (1 - α) ≠ 0 := fun hc => hne ⟨hη, hc⟩
      obtain ⟨t, ht⟩ := exists_ne (ψ z)
      exact ⟨t, ht, by simpa [hη] using hc⟩
    · by_contra hcon
      have : Fintype K := Fintype.ofFinite K
      have hsub : (Finset.univ : Finset K) ⊆ {ψ z, -(ξ + ζ * (1 - α)) / η} := by
        intro t _
        by_cases ht : t = ψ z
        · simp [ht]
        · have : η * t + (ξ + ζ * (1 - α)) = 0 := by
            by_contra hh; exact hcon ⟨t, ht, hh⟩
          have : t = -(ξ + ζ * (1 - α)) / η := by field_simp; linear_combination this
          simp [this]
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_le_two (a := ψ z) (b := -(ξ + ζ * (1 - α)) / η)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
      omega
  -- the functional
  obtain ⟨φ, hφb⟩ : ∃ φ : (Fin 3 → K) →ₗ[K] K, ∀ i, φ (b i) = ![t, 1, 1 - α] i :=
    ⟨b.constr K ![t, 1, 1 - α], fun i => b.constr_basis K _ i⟩
  have hφz : φ z = t := by
    have := hφb 0
    simpa [hb] using this
  have hφx : φ x = 1 := by
    have := hφb 1
    simpa [hb] using this
  have hφu : φ u = 1 - α := by
    have := hφb 2
    simpa [hb] using this
  have hφκ : φ κ = η * t + (ξ + ζ * (1 - α)) := by
    rw [hκc]; simp [map_add, map_smul, hφz, hφx, hφu]; ring
  set m1 := ψ z - t with hm1
  have hm1ne : m1 ≠ 0 := sub_ne_zero.mpr (Ne.symm htz)
  set w1 : Fin 3 → K := z - t • x with hw1
  have hψw1 : ψ w1 = m1 := by simp [hw1, map_sub, map_smul, hψx, hm1]
  have hφw1 : φ w1 = 0 := by simp [hw1, map_sub, map_smul, hφz, hφx]
  have hAw1 : A *ᵥ w1 = α • w1 + m1 • u := by rw [h w1, hψw1]
  have hφAw1 : φ (A *ᵥ w1) = m1 * (1 - α) := by
    rw [hAw1]; simp [map_add, map_smul, hφw1, hφu]
  set w2 : Fin 3 → K := (α - 1) • x + u with hw2
  have hφw2 : φ w2 = 0 := by simp [hw2, map_add, map_smul, hφx, hφu]
  have hψw2 : ψ w2 = (α - 1) + s := by simp [hw2, map_add, map_smul, hψx, hs]
  have hAw2 : A *ᵥ w2 = α • w2 + ((α - 1) + s) • u := by rw [h w2, hψw2]
  refine ⟨x, φ, w1, w2, w1, hφx, ?_, ?_, ⟨w1, hφw1, ?_⟩, hρx, ?_, hφw1, hφw2, hφw1, ?_, ?_⟩
  · rw [hAx]; simp [map_add, map_smul, hφx, hφu]
  · rw [LinearIndependent.pair_iff]
    intro c d hcd
    rw [hAx] at hcd
    have : (c + d * α) • x + d • u = 0 := by rw [← hcd]; module
    obtain ⟨e1, e2⟩ := hxu' _ _ this
    have : d = 0 := e2
    refine ⟨?_, this⟩
    rw [this] at e1; simpa using e1
  · rw [hφAw1]; exact mul_ne_zero hm1ne (sub_ne_zero.mpr (Ne.symm hα1))
  · simpa [hφκ] using htκ
  · -- independence of `A w1 - w1, A w2 - w2, A x`
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have e1 : A *ᵥ w1 - w1 = (α - 1) • z + (-((α - 1) * t)) • x + m1 • u := by
      rw [hAw1, hw1]; module
    have e2 : A *ᵥ w2 - w2 = (0 : K) • z + (α - 1) ^ 2 • x + (2 * (α - 1) + s) • u := by
      rw [hAw2, hw2]; module
    have e3 : A *ᵥ x = (0 : K) • z + α • x + (1 : K) • u := by rw [hAx]; module
    rw [e1, e2, e3] at hg
    have hg' : ((α - 1) * g 0) • z + (-((α - 1) * t) * g 0 + (α - 1) ^ 2 * g 1 + α * g 2) • x
        + (m1 * g 0 + (2 * (α - 1) + s) * g 1 + g 2) • u = 0 := by
      rw [← hg]; module
    obtain ⟨c1, c2, c3⟩ := hz _ _ _ hg'
    have g0 : g 0 = 0 := by
      rcases mul_eq_zero.mp c1 with h' | h'
      · exact absurd h' ha
      · exact h'
    rw [g0] at c2 c3
    have hD : α * ((α - 1) ^ 2 - α * (2 * (α - 1) + s)) = α - 1 := by
      linear_combination (-1 : K) * hsq
    have g1 : g 1 = 0 := by
      have : ((α - 1) ^ 2 - α * (2 * (α - 1) + s)) * g 1 = 0 := by
        linear_combination c2 - α * c3
      rcases mul_eq_zero.mp this with h' | h'
      · exfalso; rw [h', mul_zero] at hD; exact ha (by linear_combination -hD)
      · exact h'
    have g2 : g 2 = 0 := by
      rw [g1] at c3; linear_combination c3
    intro i; fin_cases i <;> assumption
  · -- independence of `w3, A w3 - φ(A w3) • A x`
    rw [LinearIndependent.pair_iff]
    intro c d hcd
    rw [hφAw1, hAw1, hAx] at hcd
    have h5 : (c + d * α) • z + (-(t * c) + d * (-(α * t) - m1 * (1 - α) * α)) • x
        + (d * (m1 - m1 * (1 - α))) • u = 0 := by
      rw [← hcd, hw1]; module
    obtain ⟨k1, -, k3⟩ := hz _ _ _ h5
    have hd : d = 0 := by
      have : d * (m1 * α) = 0 := by linear_combination k3
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' (mul_ne_zero hm1ne hα0)
    refine ⟨?_, hd⟩
    rw [hd] at k1; simpa using k1

end CFSG.LeanEval.Ore
