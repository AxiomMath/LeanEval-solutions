module

public import LeanEval.Ore.Lie.PSL.SmallField.F3.SplitFourHiPair

/-!
`n = 4`, `rank (A - 1) = 4`, `rank (A + 1) = 2`: choice of `l` (with the extra coset
`l - r0 ∈ ker (· ᵥ* N)` excluded) and of `u ∉ Im N`.
-/

public section

namespace CFSG.LeanEval.Ore.F3

open Matrix Module CFSG.LeanEval.Ore.F2

universe u

variable {K : Type u} [Field K] [Fintype K]

open scoped Classical in
theorem exists_l4 (hK : Fintype.card K = 3) (M N : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (r0 c0 : Fin (2 + 2) → K) (hc : c0 ≠ 0)
    (hρ : M.rank = 4) (hA : (M + 1).rank = 4) (hNN : N = M - 1) (hN : N.rank = 2) :
    ∃ l : Fin (2 + 2) → K, l ⬝ᵥ c0 = 1 ∧ l ∉ S12 1 r0 ∧ (∀ c : K, l ∉ S12 (M + c • 1) r0) ∧
      l ∉ LinearMap.range (Matrix.vecMulLinear N) ∧
      (l - r0) ᵥ* N ≠ 0 := by
  by_contra hno0
  set S1 : Submodule K (Fin (2 + 2) → K) := S12 1 r0 with hS1
  set S2 : Submodule K (Fin (2 + 2) → K) := S12 M r0 with hS2
  set S3 : Submodule K (Fin (2 + 2) → K) := S12 (M + 1) r0 with hS3
  set S4 : Submodule K (Fin (2 + 2) → K) := S12 (M - 1) r0 with hS4
  set S6 : Submodule K (Fin (2 + 2) → K) := LinearMap.range (Matrix.vecMulLinear N) with hS6
  set Z : Submodule K (Fin (2 + 2) → K) := LinearMap.ker (Matrix.vecMulLinear N) with hZ
  have hno : ∀ l : Fin (2 + 2) → K, c0 ⬝ᵥ l = 1 →
      l ∈ S1 ∨ l ∈ S2 ∨ l ∈ S3 ∨ l ∈ S4 ∨ l ∈ S6 ∨ (l - r0) ∈ Z := by
    intro l hl
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2, c3, c4, c6, cz⟩ := hcon
    apply hno0
    refine ⟨l, by rw [dotProduct_comm]; exact hl, c1, ?_, c6, ?_⟩
    · intro c
      rcases hi_scalar3 hK c with rfl | rfl | rfl
      · simpa using c2
      · simpa using c3
      · have e : M + (-1 : K) • (1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) = M - 1 := by
          simp [sub_eq_add_neg]
        rw [e]; exact c4
    · intro h
      exact cz (by rw [hZ, LinearMap.mem_ker]; exact h)
  have hLcard : 3 ^ (2 + 2 - 1) ≤
      (Finset.univ.filter fun l : Fin (2 + 2) → K => c0 ⬝ᵥ l = 1).card := by
    obtain ⟨i, hi⟩ : ∃ i, c0 i ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (funext h)
    have hx0 : ∀ j : Fin 1, (Pi.single i (c0 i)⁻¹ : Fin (2 + 2) → K) ⬝ᵥ c0 = 1 := by
      intro j
      simp [hi]
    have := card_solset_ge3 hK (fun _ : Fin 1 => c0) (fun _ => 1) _ hx0
    refine le_trans (by simpa using this) (Finset.card_le_card ?_)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [dotProduct_comm]; exact hx
  have hsub : (Finset.univ.filter fun l : Fin (2 + 2) → K => c0 ⬝ᵥ l = 1) ⊆
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S6 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => (x - r0) ∈ Z) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hl ⊢
    rcases hno l hl with h | h | h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h, hl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hl⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h, hl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨h, hl⟩))
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr h
  have hcard := Finset.card_le_card hsub
  have hu : ∀ (A B : Finset (Fin (2 + 2) → K)), (A ∪ B).card ≤ A.card + B.card :=
    fun A B => Finset.card_union_le A B
  have e1 := third_card hK S1 c0
  have e2 := third_card hK S2 c0
  have e3 := third_card hK S3 c0
  have e4 := third_card hK S4 c0
  have e6 := third_card hK S6 c0
  -- the coset
  have eZ : (Finset.univ.filter fun x : Fin (2 + 2) → K => (x - r0) ∈ Z).card ≤
      3 ^ finrank K Z := by
    have hc : (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ Z).card = 3 ^ finrank K Z := by
      rw [← natCard_eq_three_pow hK, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← hc]
    refine Finset.card_le_card_of_injOn (fun x => x - r0) ?_ ?_
    · intro x hx
      simpa using hx
    · intro x _ y _ h
      simpa using h
  have u2 := hu ((Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S6 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin (2 + 2) → K => (x - r0) ∈ Z)
  have u3 := hu ((Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S6 ∧ c0 ⬝ᵥ x = 1)
  have u4 := hu ((Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S4 ∧ c0 ⬝ᵥ x = 1)
  have u5 := hu ((Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1) ∪
      (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1))
    (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S3 ∧ c0 ⬝ᵥ x = 1)
  have u6 := hu (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S1 ∧ c0 ⬝ᵥ x = 1)
    (Finset.univ.filter fun x : Fin (2 + 2) → K => x ∈ S2 ∧ c0 ⬝ᵥ x = 1)
  -- dimensions
  have d1 : finrank K S1 ≤ 1 := by
    have := finrank_S12_le (1 : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K) r0
    rw [← hS1, Matrix.rank_one] at this
    simp at this
    omega
  have d2 : finrank K S2 ≤ 1 := by
    have := finrank_S12_le M r0; rw [← hS2] at this; omega
  have d3 : finrank K S3 ≤ 1 := by
    have := finrank_S12_le (M + 1) r0; rw [← hS3] at this; omega
  have d4 : finrank K S4 ≤ 3 := by
    have := finrank_S12_le (M - 1) r0; rw [← hS4, ← hNN] at this; omega
  have d6 : finrank K S6 = 2 := by
    rw [hS6, finrank_range_vecMul]; exact hN
  have dZ : finrank K Z = 2 := by
    have := finrank_ker_vecMul N
    rw [hZ]; omega
  have p1 : 3 ^ finrank K S1 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) d1
  have p2 : 3 ^ finrank K S2 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) d2
  have p3 : 3 ^ finrank K S3 ≤ 3 ^ 1 := Nat.pow_le_pow_right (by norm_num) d3
  have p4 : 3 ^ finrank K S4 ≤ 3 ^ 3 := Nat.pow_le_pow_right (by norm_num) d4
  rw [d6] at e6
  rw [dZ] at eZ
  norm_num at p1 p2 p3 p4 e6 eZ hLcard
  omega


open scoped Classical in
theorem exists_u4 (hK : Fintype.card K = 3) (M N : Matrix (Fin (2 + 2)) (Fin (2 + 2)) K)
    (r0 l : Fin (2 + 2) → K)
    (hind : ∀ s0 s1 s2 : K, s0 • r0 + s1 • l + s2 • (l ᵥ* M) = 0 → s0 = 0 ∧ s1 = 0 ∧ s2 = 0)
    (hρ : M.rank = 4) (hN : N.rank = 2) (hbad : (l - r0) ᵥ* N ≠ 0) :
    ∃ u : Fin (2 + 2) → K, r0 ⬝ᵥ u = 1 ∧ l ⬝ᵥ u = 1 ∧ (l ᵥ* M) ⬝ᵥ u = 0 ∧ M *ᵥ u ≠ 0 ∧
      u ∉ LinearMap.range N.mulVecLin := by
  by_contra hno0
  have hker : ∀ u, M *ᵥ u = 0 → u = 0 := by
    intro u hu
    have h1 := finrank_ker_mulVec M
    have h2 : finrank K (LinearMap.ker M.mulVecLin) = 0 := by omega
    have h3 : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 h2
    have : u ∈ LinearMap.ker M.mulVecLin := by simpa using hu
    rw [h3] at this
    simpa using this
  have hno : ∀ u : Fin (2 + 2) → K, u ⬝ᵥ r0 = 1 → u ⬝ᵥ l = 1 → u ⬝ᵥ (l ᵥ* M) = 0 →
      u ∈ LinearMap.range N.mulVecLin := by
    intro u h1 h2 h3
    by_contra h
    rw [dotProduct_comm] at h1 h2 h3
    by_cases hMu : M *ᵥ u = 0
    · have := hker u hMu
      subst this
      simp at h1
    · exact hno0 ⟨u, h1, h2, h3, hMu, h⟩
  obtain ⟨x0, hx0⟩ : ∃ x : Fin (2 + 2) → K, ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i := by
    apply exists_dot_eq
    intro s hs
    have hs' : s 0 • r0 + s 1 • l + s 2 • (l ᵥ* M) = 0 := by simpa [Fin.sum_univ_three] using hs
    obtain ⟨h0, h1, h2⟩ := hind _ _ _ hs'
    simp [Fin.sum_univ_three, h0, h1, h2]
  have hcard := card_solset_ge3 hK ![r0, l, l ᵥ* M] ![1, 1, 0] x0 hx0
  norm_num at hcard
  have hmemU : ∀ x, x ∈ (Finset.univ.filter fun x : Fin (2 + 2) → K =>
      ∀ i, x ⬝ᵥ ![r0, l, l ᵥ* M] i = ![1, 1, 0] i) ↔
      (x ⬝ᵥ r0 = 1 ∧ x ⬝ᵥ l = 1 ∧ x ⬝ᵥ (l ᵥ* M) = 0) := by
    intro x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨by simpa using hx 0, by simpa using hx 1, by simpa using hx 2⟩
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i
      · simpa using h1
      · simpa using h2
      · simpa using h3
  obtain ⟨u0, hu0, u1, hu1, hne⟩ := Finset.one_lt_card.1 (lt_of_lt_of_le (by norm_num) hcard)
  rw [hmemU] at hu0 hu1
  have hP0 := hno u0 hu0.1 hu0.2.1 hu0.2.2
  have hP1 := hno u1 hu1.1 hu1.2.1 hu1.2.2
  set P := LinearMap.range N.mulVecLin with hP
  set d := u1 - u0 with hd
  have hdP : d ∈ P := P.sub_mem hP1 hP0
  have hr0d : r0 ⬝ᵥ d = 0 := by
    rw [hd, dotProduct_sub, dotProduct_comm r0 u1, dotProduct_comm r0 u0, hu1.1, hu0.1, sub_self]
  have hld : l ⬝ᵥ d = 0 := by
    rw [hd, dotProduct_sub, dotProduct_comm l u1, dotProduct_comm l u0, hu1.2.1, hu0.2.1, sub_self]
  have hr0u : r0 ⬝ᵥ u0 = 1 := by rw [dotProduct_comm]; exact hu0.1
  have hlu : l ⬝ᵥ u0 = 1 := by rw [dotProduct_comm]; exact hu0.2.1
  have hli : LinearIndependent K ![u0, d] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun v => r0 ⬝ᵥ v) hst
    simp only [dotProduct_add, dotProduct_smul, hr0u, hr0d, dotProduct_zero, smul_eq_mul] at h1
    have hs : s = 0 := by simpa using h1
    subst hs
    simp only [zero_smul, zero_add] at hst
    refine ⟨rfl, ?_⟩
    rcases smul_eq_zero.1 hst with h | h
    · exact h
    · exfalso
      apply hne
      have : u1 - u0 = 0 := h
      exact (sub_eq_zero.1 this).symm
  have hspan : Submodule.span K {u0, d} = P := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | hx
      · exact hP0
      · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hdP
    · have h1 := finrank_span_eq_card hli
      simp only [Fintype.card_fin] at h1
      have h2 : Submodule.span K (Set.range ![u0, d]) = Submodule.span K {u0, d} := by
        congr 1
        ext x; simp [Fin.exists_fin_two, eq_comm]; tauto
      rw [h2] at h1
      rw [h1]
      show 2 = finrank K P
      rw [hP]; exact hN.symm
  apply hbad
  have hall : ∀ x, ((l - r0) ᵥ* N) ⬝ᵥ x = 0 := by
    intro x
    rw [← Matrix.dotProduct_mulVec]
    have hx : N *ᵥ x ∈ Submodule.span K {u0, d} := by
      rw [hspan]; exact ⟨x, rfl⟩
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hx
    have e0 : (l - r0) ⬝ᵥ u0 = 0 := by rw [sub_dotProduct, hlu, hr0u, sub_self]
    have e1 : (l - r0) ⬝ᵥ d = 0 := by rw [sub_dotProduct, hld, hr0d, sub_self]
    rw [← hab, dotProduct_add, dotProduct_smul, dotProduct_smul, e0, e1]
    simp
  ext j
  have := hall (Pi.single j 1)
  simpa using this

end CFSG.LeanEval.Ore.F3
