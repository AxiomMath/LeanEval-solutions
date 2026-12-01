module

public import LeanEval.Ore.Lie.GLCore.PhiOne
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Finite

/-!
All transvections of `K^n` are conjugate; rank-one matrices are `vecMulVec`.
-/

public section

namespace CFSG.LeanEval.Ore.GLCore

open Module Matrix

variable {K : Type*} [Field K]

theorem exists_equiv_single {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hfin : Module.finrank K V = Module.finrank K W) {u : V} {w : W} (hu : u ≠ 0) (hw : w ≠ 0) :
    ∃ Q : V ≃ₗ[K] W, Q u = w := by
  have hu' : LinearIndependent K (fun _ : Unit => u) := linearIndependent_unique_iff.2 hu
  have hw' : LinearIndependent K (fun _ : Unit => w) := linearIndependent_unique_iff.2 hw
  let b1 := Basis.sumExtend hu'
  let b2 := Basis.sumExtend hw'
  haveI : Finite (Unit ⊕ ↑(Basis.sumExtendIndex hu')) := Module.Finite.finite_basis b1
  haveI : Finite (Unit ⊕ ↑(Basis.sumExtendIndex hw')) := Module.Finite.finite_basis b2
  haveI : Finite ↑(Basis.sumExtendIndex hu') := Finite.of_injective (Sum.inr (α := Unit)) Sum.inr_injective
  haveI : Finite ↑(Basis.sumExtendIndex hw') := Finite.of_injective (Sum.inr (α := Unit)) Sum.inr_injective
  have hc : Nat.card ↑(Basis.sumExtendIndex hu') = Nat.card ↑(Basis.sumExtendIndex hw') := by
    have e1 := Module.finrank_eq_nat_card_basis b1
    have e2 := Module.finrank_eq_nat_card_basis b2
    rw [Nat.card_sum] at e1 e2
    omega
  obtain ⟨eκ⟩ := Finite.card_eq.mp hc
  refine ⟨b1.equiv b2 (Equiv.sumCongr (Equiv.refl _) eκ), ?_⟩
  have := Basis.equiv_apply b1 (Sum.inl ()) b2 (Equiv.sumCongr (Equiv.refl _) eκ)
  have h1 : b1 (Sum.inl ()) = u := by simpa using sumExtend_inl' _ hu' ()
  have h2 : b2 (Sum.inl ()) = w := by simpa using sumExtend_inl' _ hw' ()
  simpa [h1, h2] using this


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The functional `v ↦ w ⬝ᵥ v`. -/
@[expose] def dotL (w : ι → K) : (ι → K) →ₗ[K] K where
  toFun v := w ⬝ᵥ v
  map_add' x y := dotProduct_add w x y
  map_smul' c x := by simp [dotProduct_smul]

@[simp] theorem dotL_apply (w v : ι → K) : dotL w v = w ⬝ᵥ v := rfl

theorem exists_dot_one (φ : ι → K) (hφ : φ ≠ 0) : ∃ x : ι → K, φ ⬝ᵥ x = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h; push Not at h; exact hφ (funext h)
  exact ⟨(φ i)⁻¹ • Pi.single i 1, by simp [dotProduct_smul, hi]⟩

theorem finrank_ker_dotL_add_one (φ : ι → K) (hφ : φ ≠ 0) :
    Module.finrank K (LinearMap.ker (dotL φ)) + 1 = Fintype.card ι := by
  obtain ⟨x, hx⟩ := exists_dot_one φ hφ
  have hsurj : Function.Surjective (dotL φ) := fun c =>
    ⟨c • x, by simp [dotProduct_smul, hx]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (dotL φ)
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

theorem exists_conj_pair (a φ a0 φ0 : ι → K) (ha : a ≠ 0) (hφ : φ ≠ 0) (ha0 : a0 ≠ 0)
    (hφ0 : φ0 ≠ 0) (h : φ ⬝ᵥ a = 0) (h0 : φ0 ⬝ᵥ a0 = 0) :
    ∃ P Pi : Matrix ι ι K, P * Pi = 1 ∧ Pi * P = 1 ∧ P *ᵥ a = a0 ∧ φ0 ᵥ* P = φ := by
  obtain ⟨x, hx⟩ := exists_dot_one φ hφ
  obtain ⟨x0, hx0⟩ := exists_dot_one φ0 hφ0
  have hfin : Module.finrank K (LinearMap.ker (dotL φ)) =
      Module.finrank K (LinearMap.ker (dotL φ0)) := by
    have e1 := finrank_ker_dotL_add_one φ hφ
    have e2 := finrank_ker_dotL_add_one φ0 hφ0
    omega
  have haW : a ∈ LinearMap.ker (dotL φ) := by simpa using h
  have ha0W : a0 ∈ LinearMap.ker (dotL φ0) := by simpa using h0
  obtain ⟨Q, hQ⟩ := exists_equiv_single hfin (u := (⟨a, haW⟩ : LinearMap.ker (dotL φ)))
    (w := (⟨a0, ha0W⟩ : LinearMap.ker (dotL φ0))) (fun h' => ha (congrArg Subtype.val h'))
    (fun h' => ha0 (congrArg Subtype.val h'))
  let proj : (ι → K) →ₗ[K] LinearMap.ker (dotL φ) :=
    LinearMap.codRestrict (LinearMap.ker (dotL φ))
      (LinearMap.id - (dotL φ).smulRight x) (fun y => by
        simp [dotProduct_sub, dotProduct_smul, hx])
  let Pl : (ι → K) →ₗ[K] (ι → K) :=
    (dotL φ).smulRight x0 + (LinearMap.ker (dotL φ0)).subtype ∘ₗ Q.toLinearMap ∘ₗ proj
  have hproj : ∀ y, ((proj y : LinearMap.ker (dotL φ)) : ι → K) = y - (φ ⬝ᵥ y) • x := fun y => rfl
  have hdot : ∀ y, φ0 ⬝ᵥ Pl y = φ ⬝ᵥ y := by
    intro y
    have hmem : ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) ∈ LinearMap.ker (dotL φ0) :=
      (Q (proj y)).2
    have : φ0 ⬝ᵥ ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) = 0 := hmem
    simp [Pl, dotProduct_add, dotProduct_smul, hx0, this]
  have hinj : Function.Injective Pl := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : φ ⬝ᵥ y = 0 := by rw [← hdot, hy, dotProduct_zero]
    have h2 : proj y = ⟨y, h1⟩ := by
      apply Subtype.ext
      rw [hproj]; simp [h1]
    have h3 : ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) = 0 := by
      have : Pl y = (dotL φ y) • x0 + ((Q (proj y) : LinearMap.ker (dotL φ0)) : ι → K) := rfl
      rw [hy] at this
      simpa [h1] using this.symm
    have h4 : proj y = 0 := by
      apply Q.injective
      apply Subtype.ext
      simpa using h3
    rw [h2] at h4
    exact congrArg Subtype.val h4
  let Pe : (ι → K) ≃ₗ[K] (ι → K) := LinearEquiv.ofInjectiveEndo Pl hinj
  have hPe : ∀ y, Pe y = Pl y := fun y => rfl
  refine ⟨LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K)),
    LinearMap.toMatrix' (Pe.symm : (ι → K) →ₗ[K] (ι → K)), ?_, ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (Pe : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (Pe.symm : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp]
    have : (Pe.symm : (ι → K) →ₗ[K] (ι → K)) ∘ₗ (Pe : (ι → K) →ₗ[K] (ι → K)) = LinearMap.id := by
      ext v; simp
    rw [this, LinearMap.toMatrix'_id]
  · rw [LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, hPe]
    have hpa : proj a = ⟨a, haW⟩ := by
      apply Subtype.ext; rw [hproj]; simp [h]
    have : Pl a = (dotL φ a) • x0 + ((Q (proj a) : LinearMap.ker (dotL φ0)) : ι → K) := rfl
    rw [this, hpa, hQ]
    simp [h]
  · funext j
    calc (φ0 ᵥ* LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K))) j
        = (φ0 ᵥ* LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K))) ⬝ᵥ Pi.single j 1 := by simp
      _ = φ0 ⬝ᵥ (LinearMap.toMatrix' (Pe : (ι → K) →ₗ[K] (ι → K)) *ᵥ Pi.single j 1) :=
          (Matrix.dotProduct_mulVec _ _ _).symm
      _ = φ0 ⬝ᵥ Pl (Pi.single j 1) := by rw [LinearMap.toMatrix'_mulVec]; rfl
      _ = φ ⬝ᵥ Pi.single j 1 := hdot _
      _ = φ j := by simp


theorem exists_vecMulVec_of_rank_eq_one (M : Matrix ι ι K) (h : M.rank = 1) :
    ∃ a c : ι → K, a ≠ 0 ∧ c ≠ 0 ∧ M = vecMulVec a c := by
  have h1 : Module.finrank K (LinearMap.range M.mulVecLin) = 1 := h
  obtain ⟨⟨a, haR⟩, hne, hspan⟩ := finrank_eq_one_iff'.1 h1
  have ha : a ≠ 0 := fun h' => hne (Subtype.ext h')
  have hcol : ∀ j, ∃ c : K, c • a = M *ᵥ Pi.single j 1 := by
    intro j
    obtain ⟨c, hc⟩ := hspan ⟨M *ᵥ Pi.single j 1, ⟨Pi.single j 1, rfl⟩⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose c hc using hcol
  have hM : M = vecMulVec a c := by
    ext i j
    have := congrFun (hc j) i
    simp only [Matrix.mulVec_single_one, Pi.smul_apply, smul_eq_mul] at this
    rw [vecMulVec_apply, mul_comm, this]; rfl
  refine ⟨a, c, ha, ?_, hM⟩
  rintro rfl
  have : M = 0 := by rw [hM]; ext i j; simp [vecMulVec_apply]
  rw [this, Matrix.rank_zero] at h
  exact zero_ne_one h

theorem transvection_conj {A A0 : Matrix ι ι K} (hA : (A - 1).rank = 1)
    (hA2 : (A - 1) * (A - 1) = 0) (hA0 : (A0 - 1).rank = 1) (hA02 : (A0 - 1) * (A0 - 1) = 0) :
    ∃ P Pi : Matrix ι ι K, P * Pi = 1 ∧ Pi * P = 1 ∧ A0 = P * A * Pi := by
  obtain ⟨a, φ, ha, hφ, hAe⟩ := exists_vecMulVec_of_rank_eq_one _ hA
  obtain ⟨a0, φ0, ha0, hφ0, hAe0⟩ := exists_vecMulVec_of_rank_eq_one _ hA0
  have key : ∀ (a φ : ι → K), a ≠ 0 → φ ≠ 0 → vecMulVec a φ * vecMulVec a φ = 0 → φ ⬝ᵥ a = 0 := by
    intro a φ ha hφ h
    rw [Matrix.vecMulVec_mul_vecMulVec] at h
    have hne : vecMulVec a φ ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h'; push Not at h'; exact ha (funext h')
      obtain ⟨j, hj⟩ : ∃ j, φ j ≠ 0 := by
        by_contra h'; push Not at h'; exact hφ (funext h')
      have := congrFun (congrFun h0 i) j
      simp [vecMulVec_apply] at this
      tauto
    by_contra hc
    exact hne (by
      have := congrArg (fun M => (φ ⬝ᵥ a)⁻¹ • M) h
      simpa [smul_smul, hc] using this)
  rw [hAe] at hA2
  rw [hAe0] at hA02
  obtain ⟨P, Pi, h1, h2, hPa, hPφ⟩ := exists_conj_pair a φ a0 φ0 ha hφ ha0 hφ0
    (key a φ ha hφ hA2) (key a0 φ0 ha0 hφ0 hA02)
  refine ⟨P, Pi, h1, h2, ?_⟩
  have hA' : A = 1 + vecMulVec a φ := by rw [← hAe]; abel
  have hA0' : A0 = 1 + vecMulVec a0 φ0 := by rw [← hAe0]; abel
  have hφPi : φ ᵥ* Pi = φ0 := by
    rw [← hPφ, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  rw [hA0', hA', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPa, hφPi]


theorem transvection_conj_vec {A : Matrix ι ι K} (hA : (A - 1).rank = 1)
    (hA2 : (A - 1) * (A - 1) = 0) (a0 φ0 : ι → K) (ha0 : a0 ≠ 0) (hφ0 : φ0 ≠ 0)
    (h0 : φ0 ⬝ᵥ a0 = 0) :
    ∃ P Pi : Matrix ι ι K, P * Pi = 1 ∧ Pi * P = 1 ∧ 1 + vecMulVec a0 φ0 = P * A * Pi := by
  obtain ⟨a, φ, ha, hφ, hAe⟩ := exists_vecMulVec_of_rank_eq_one _ hA
  have key : φ ⬝ᵥ a = 0 := by
    rw [hAe, Matrix.vecMulVec_mul_vecMulVec] at hA2
    have hne : vecMulVec a φ ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
        by_contra h'; push Not at h'; exact ha (funext h')
      obtain ⟨j, hj⟩ : ∃ j, φ j ≠ 0 := by
        by_contra h'; push Not at h'; exact hφ (funext h')
      have := congrFun (congrFun h0 i) j
      simp [vecMulVec_apply] at this
      tauto
    by_contra hc
    exact hne (by
      have := congrArg (fun M => (φ ⬝ᵥ a)⁻¹ • M) hA2
      simpa [smul_smul, hc] using this)
  obtain ⟨P, Pi, h1, h2, hPa, hPφ⟩ := exists_conj_pair a φ a0 φ0 ha hφ ha0 hφ0 key h0
  refine ⟨P, Pi, h1, h2, ?_⟩
  have hA' : A = 1 + vecMulVec a φ := by rw [← hAe]; abel
  have hφPi : φ ᵥ* Pi = φ0 := by
    rw [← hPφ, Matrix.vecMul_vecMul, h1, Matrix.vecMul_one]
  rw [hA', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h1,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hPa, hφPi]

end CFSG.LeanEval.Ore.GLCore
