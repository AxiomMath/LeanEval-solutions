module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.Width.SU.Levi

/-! # TwoGen: rank-one skew-hermitian matrices span all skew-hermitian matrices -/

@[expose] public section

namespace NikolovSegal.TwoGen.LieU

open Matrix NikolovSegal.Quasisimple.Width.SU CFSG.ClassicalGroups.Unitary

variable {F : Type*} [Field F] {σ : F ≃+* F} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank-one skew-hermitian matrix `τ v v*` (`σ τ = -τ`). -/
noncomputable def rk (hσ : IsUnitaryInvolution σ) (τ : F) (hτ : σ τ = -τ) (v : ι → F) :
    skew σ ι :=
  ⟨τ • vecMulVec v (fun i => σ (v i)), by
    rw [mem_skew]; ext i j
    simp only [cj_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Matrix.neg_apply, map_mul, hτ,
      hσ.invol]
    ring⟩

theorem rk_apply (hσ : IsUnitaryInvolution σ) (τ : F) (hτ : σ τ = -τ) (v : ι → F) (x y : ι) :
    ((rk hσ τ hτ v : skew σ ι) : Matrix ι ι F) x y = τ * (v x * σ (v y)) := rfl

theorem skewConj_rk (hσ : IsUnitaryInvolution σ) (τ : F) (hτ : σ τ = -τ) (a : Matrix ι ι F)
    (v : ι → F) : skewConj hσ a (rk hσ τ hτ v) = rk hσ τ hτ (a *ᵥ v) := by
  apply Subtype.ext
  ext x y
  rw [skewConj_coe, rk_apply]
  simp only [rk, Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, cj_apply,
    Matrix.mulVec, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem skew_diag_neg (hσ : IsUnitaryInvolution σ) (S : skew σ ι) (i : ι) :
    σ ((S : Matrix ι ι F) i i) = -(S : Matrix ι ι F) i i := by
  have h := congrFun (congrFun ((mem_skew σ).1 S.2) i) i
  simpa using h

theorem skew_apply_swap (hσ : IsUnitaryInvolution σ) (S : skew σ ι) (i j : ι) :
    (S : Matrix ι ι F) j i = -σ ((S : Matrix ι ι F) i j) := by
  have h := congrFun (congrFun ((mem_skew σ).1 S.2) j) i
  simp only [cj_apply, Matrix.neg_apply] at h
  rw [h, neg_neg]

theorem rk_pair_apply (hσ : IsUnitaryInvolution σ) (τ : F) (hτ : σ τ = -τ) {i j : ι}
    (hij : i ≠ j) (c : F) (x y : ι) :
    ((rk hσ τ hτ (Pi.single j 1 + c • Pi.single i 1) - rk hσ τ hτ (Pi.single j 1)
      - rk hσ τ hτ (c • Pi.single i 1) : skew σ ι) : Matrix ι ι F) x y =
    τ * (c * (if x = i then 1 else 0) * (if y = j then 1 else 0) +
      σ c * (if x = j then 1 else 0) * (if y = i then 1 else 0)) := by
  simp only [AddSubgroup.coe_sub, Matrix.sub_apply, rk_apply, Pi.add_apply, Pi.smul_apply,
    Pi.single_apply, smul_eq_mul, map_add, map_mul, map_one, map_zero]
  by_cases hx : x = i <;> by_cases hx' : x = j <;> by_cases hy : y = i <;> by_cases hy' : y = j <;>
    first
      | (exfalso; exact hij (hx.symm.trans hx'))
      | (exfalso; exact hij (hy.symm.trans hy'))
      | (simp [*, hij, hij.symm]; try ring)

open scoped Classical in
theorem card_filter_lt {S S' : skew σ ι} {i j : ι}
    (hsub : ∀ x y, (S' : Matrix ι ι F) x y ≠ 0 → (S : Matrix ι ι F) x y ≠ 0)
    (hS : (S : Matrix ι ι F) i j ≠ 0) (hS' : (S' : Matrix ι ι F) i j = 0) :
    (Finset.univ.filter fun p : ι × ι => (S' : Matrix ι ι F) p.1 p.2 ≠ 0).card <
      (Finset.univ.filter fun p : ι × ι => (S : Matrix ι ι F) p.1 p.2 ≠ 0).card := by
  classical
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2 ⟨(i, j), ?_, ?_⟩)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hsub _ _ hp
  · simpa using hS
  · simpa using hS'

/-- The rank-one matrices `τ v v*` additively span all skew-hermitian matrices. -/
theorem mem_of_forall_rk (hσ : IsUnitaryInvolution σ) {τ : F} (hτ : σ τ = -τ) (hτ0 : τ ≠ 0)
    (A : AddSubgroup (skew σ ι)) (hA1 : ∀ (i : ι) (μ : F), rk hσ τ hτ (μ • Pi.single i 1) ∈ A)
    (hA2 : ∀ i j : ι, i ≠ j → ∀ c : F,
      rk hσ τ hτ (Pi.single j 1 + c • Pi.single i 1) ∈ A) (S : skew σ ι) : S ∈ A := by
  classical
  have hA : ∀ (i : ι), rk hσ τ hτ (Pi.single i 1) ∈ A := fun i => by simpa using hA1 i 1
  suffices h : ∀ n : ℕ, ∀ S : skew σ ι,
      (Finset.univ.filter fun p : ι × ι => (S : Matrix ι ι F) p.1 p.2 ≠ 0).card = n → S ∈ A from
    h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hn
  by_cases h0 : ∀ i j, (S : Matrix ι ι F) i j = 0
  · have : S = 0 := Subtype.ext (by ext i j; simpa using h0 i j)
    rw [this]; exact A.zero_mem
  push Not at h0
  obtain ⟨i, j, hij0⟩ := h0
  have hτσ : σ τ ≠ 0 := by rw [hτ]; exact neg_ne_zero.2 hτ0
  by_cases hij : i = j
  · subst hij
    set s := (S : Matrix ι ι F) i i with hs
    have hr : σ (s / τ) = s / τ := by
      rw [map_div₀, skew_diag_neg hσ S i, hτ, neg_div_neg_eq]
    obtain ⟨μ, hμ⟩ := hσ.exists_norm hr
    have hD : ∀ x y, ((rk hσ τ hτ (μ • Pi.single i 1) : skew σ ι) : Matrix ι ι F) x y =
        if x = i then (if y = i then s else 0) else 0 := by
      intro x y
      rw [rk_apply]
      by_cases hx : x = i <;> by_cases hy : y = i <;>
        simp [Pi.single_apply, hx, hy]
      have : s = τ * (σ μ * μ) := by rw [hμ]; field_simp
      rw [this]; ring
    have hsub : ∀ x y, ((S - rk hσ τ hτ (μ • Pi.single i 1) : skew σ ι) : Matrix ι ι F) x y ≠ 0 →
        (S : Matrix ι ι F) x y ≠ 0 := by
      intro x y hxy h
      apply hxy
      simp only [AddSubgroup.coe_sub, Matrix.sub_apply, hD, h]
      split_ifs <;> simp_all
    have hz : ((S - rk hσ τ hτ (μ • Pi.single i 1) : skew σ ι) : Matrix ι ι F) i i = 0 := by
      simp only [AddSubgroup.coe_sub, Matrix.sub_apply, hD, if_true]
      exact sub_self _
    have hlt := ih _ (hn ▸ card_filter_lt hsub hij0 hz)
      (S - rk hσ τ hτ (μ • Pi.single i 1)) rfl
    have := A.add_mem hlt (hA1 i μ)
    simpa using this
  · set c := (S : Matrix ι ι F) i j / τ with hc
    set P : skew σ ι := rk hσ τ hτ (Pi.single j 1 + c • Pi.single i 1) - rk hσ τ hτ (Pi.single j 1)
      - rk hσ τ hτ (c • Pi.single i 1) with hP
    have hPA : P ∈ A := A.sub_mem (A.sub_mem (hA2 i j hij c) (hA j)) (hA1 i c)
    have hPe := rk_pair_apply hσ τ hτ hij c
    have hSji := skew_apply_swap hσ S i j
    have hcτ : τ * c = (S : Matrix ι ι F) i j := by rw [hc]; field_simp
    have hsub : ∀ x y, ((S - P : skew σ ι) : Matrix ι ι F) x y ≠ 0 →
        (S : Matrix ι ι F) x y ≠ 0 := by
      intro x y hxy h
      apply hxy
      have hP' := hPe x y
      rw [← hP] at hP'
      by_cases h1 : x = i ∧ y = j
      · obtain ⟨rfl, rfl⟩ := h1; exact absurd h hij0
      by_cases h2 : x = j ∧ y = i
      · obtain ⟨rfl, rfl⟩ := h2
        exact absurd ((map_eq_zero σ).1 (neg_eq_zero.1 (hSji ▸ h))) hij0
      simp only [AddSubgroup.coe_sub, Matrix.sub_apply, hP', h]
      split_ifs <;> simp_all
    have hz : ((S - P : skew σ ι) : Matrix ι ι F) i j = 0 := by
      have hP' := hPe i j
      rw [← hP] at hP'
      simp only [AddSubgroup.coe_sub, Matrix.sub_apply, hP']
      simp [hij, Ne.symm hij, hcτ]
    have hlt := ih _ (hn ▸ card_filter_lt hsub hij0 hz) (S - P) rfl
    have := A.add_mem hlt hPA
    simpa using this

/-- Moving a basis vector to a multiple of another one inside `SL`. -/
theorem exists_sl_move [Finite F] {i j : ι} (hij : i ≠ j) {l : F} (hl : l ≠ 0) :
    ∃ a : SpecialLinearGroup ι F, (a : Matrix ι ι F) *ᵥ (Pi.single i 1 : ι → F) =
      l • Pi.single j 1 := by
  refine ⟨SpecialLinearGroup.transvection hij (-l⁻¹) * SpecialLinearGroup.transvection (Ne.symm hij) l, ?_⟩
  ext x
  simp [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.mul_add, Matrix.add_mul,
    Matrix.single_mul_single_of_ne, Matrix.mulVec_single, Pi.single_apply, hij, Ne.symm hij, hl]
  by_cases hx : x = i
  · subst hx; simp [Matrix.one_apply, Matrix.single_apply, hij, Ne.symm hij]
  · by_cases hx' : x = j
    · subst hx'; simp [Matrix.one_apply, Matrix.single_apply, hij, Ne.symm hij, hx]
    · simp [Matrix.one_apply, Matrix.single_apply, hx, hx', Ne.symm hx, Ne.symm hx']

theorem rk_zero (hσ : IsUnitaryInvolution σ) (τ : F) (hτ : σ τ = -τ) :
    rk hσ τ hτ (0 : ι → F) = 0 := by
  apply Subtype.ext; ext x y; simp [rk_apply]

/-- If `A` is an additive subgroup of skew-hermitian matrices, stable under `SL`-conjugation and
containing one rank-one matrix `τ e e*`, then `A` is everything. -/
theorem mem_of_base [Finite F] (hσ : IsUnitaryInvolution σ) {τ : F} (hτ : σ τ = -τ) (hτ0 : τ ≠ 0)
    (A : AddSubgroup (skew σ ι))
    (hcl : ∀ a : SpecialLinearGroup ι F, ∀ S ∈ A, skewConj hσ (a : Matrix ι ι F) S ∈ A)
    (i0 k : ι) (hk : k ≠ i0) (hbase : rk hσ τ hτ (Pi.single i0 1) ∈ A) (S : skew σ ι) :
    S ∈ A := by
  have hmove : ∀ i j : ι, i ≠ j → rk hσ τ hτ (Pi.single i 1) ∈ A →
      ∀ l : F, rk hσ τ hτ (l • Pi.single j 1) ∈ A := by
    intro i j hij hi l
    by_cases hl : l = 0
    · subst hl; simpa [rk_zero] using A.zero_mem
    obtain ⟨a, ha⟩ := exists_sl_move hij hl
    have := hcl a _ hi
    rwa [skewConj_rk, ha] at this
  have hall : ∀ i, rk hσ τ hτ (Pi.single i 1) ∈ A := by
    intro i
    by_cases hi : i = i0
    · subst hi; exact hbase
    · simpa using hmove i0 i (Ne.symm hi) hbase 1
  have hdiag : ∀ (i : ι) (μ : F), rk hσ τ hτ (μ • Pi.single i 1) ∈ A := by
    intro i μ
    by_cases hi : i = i0
    · subst hi; exact hmove k i hk (hall k) μ
    · exact hmove i0 i (Ne.symm hi) hbase μ
  refine mem_of_forall_rk hσ hτ hτ0 A hdiag (fun i j hij c => ?_) S
  have := hcl (SpecialLinearGroup.transvection hij c) _ (hall j)
  rw [skewConj_rk] at this
  have e : (SpecialLinearGroup.transvection hij c : Matrix ι ι F) *ᵥ (Pi.single j 1 : ι → F) =
      Pi.single j 1 + c • Pi.single i 1 := by
    ext x
    by_cases hx : x = i
    · subst hx; simp [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.single_apply,
        Pi.single_apply, hij, Ne.symm hij]
    · by_cases hx' : x = j
      · subst hx'
        simp [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.single_apply,
          Pi.single_apply, hij, Ne.symm hij, hx]
      · simp [SpecialLinearGroup.transvection_coe, Matrix.add_mulVec, Matrix.single_apply,
          Pi.single_apply, hx, hx', Ne.symm hx, Ne.symm hx']
  rwa [e] at this

end NikolovSegal.TwoGen.LieU
