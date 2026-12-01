module
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.StructureConstants
public import LeanEval.AbsoluteProfiniteRigidity.D1.Descent.MatrixUnits

/-!
# F56, global part: a `2×2`-matrix-algebra form with a nilpotent `K`-rational element is `M₂(K)`

Matrix units `e_ab` are built from a rational nilpotent `n` and a rational `m` with
`tr (n m) = 1`; they form a `K`-basis of the `K`-span of the `Xᵢ`, whose coordinates give the
`2×2` matrices `qᵢ` over `K`.

Blueprint node D1.c (Example 4.12), global step of the splitting argument. Paper: Bridson–McReynolds–Reid–Spitler, *Absolute profinite rigidity and
hyperbolic geometry*, Ann. of Math. 192 (2020).
-/

@[expose] public section
set_option autoImplicit false
namespace AbsoluteProfiniteRigidity.Submission.D1
open Matrix

section Glob
variable {K F : Type} [Field K] [Field F] (τ : K →+* F) (s : Fin 4 → Fin 4 → Fin 4 → K)
  (X : Fin 4 → Matrix (Fin 2) (Fin 2) F)

/-- The `K`-rational combination `Σ τ(tᵢ) Xᵢ`. -/
def comb (t : Fin 4 → K) : Matrix (Fin 2) (Fin 2) F := ∑ i, τ (t i) • X i

/-- `comb` is additive in the coefficients. -/
theorem comb_add (a b : Fin 4 → K) : comb τ X (a + b) = comb τ X a + comb τ X b := by
  simp [comb, add_smul, Finset.sum_add_distrib]

/-- `comb` is homogeneous: scalars act through `τ`. -/
theorem comb_smul (c : K) (a : Fin 4 → K) : comb τ X (c • a) = τ c • comb τ X a := by
  simp [comb, Finset.smul_sum, smul_smul]

/-- `comb` commutes with negation. -/
theorem comb_neg (a : Fin 4 → K) : comb τ X (-a) = - comb τ X a := by
  simp [comb, Finset.sum_neg_distrib]

/-- `comb` of a standard basis vector is the corresponding `Xⱼ`. -/
theorem comb_single (j : Fin 4) : comb τ X (Pi.single j 1) = X j := by
  simp [comb, Pi.single_apply]

/-- `comb` is multiplicative, with product coefficients given by the structure constants `s`. -/
theorem comb_mul (hrel : ∀ i j, X i * X j = ∑ k, τ (s i j k) • X k) (a b : Fin 4 → K) :
    comb τ X a * comb τ X b = comb τ X (fun k => ∑ i, ∑ j, a i * b j * s i j k) := by
  have h : comb τ X a * comb τ X b = ∑ i, ∑ j, (τ (a i) * τ (b j)) • (X i * X j) := by
    simp only [comb, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [h]
  simp only [hrel, Finset.smul_sum, smul_smul, comb, map_sum, map_mul, Finset.sum_smul]
  exact (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm

/-- Elements of the `K`-span of the `Xᵢ`. -/
def InS (x : Matrix (Fin 2) (Fin 2) F) : Prop := ∃ t, x = comb τ X t

variable {τ s X}

/-- Each generator `Xⱼ` lies in the `K`-span. -/
theorem inS_X (j : Fin 4) : InS τ X (X j) := ⟨Pi.single j 1, (comb_single τ X j).symm⟩

/-- The identity lies in the `K`-span if it is a `K`-combination of the `Xᵢ`. -/
theorem inS_one {u : Fin 4 → K} (hu : 1 = comb τ X u) : InS τ X 1 := ⟨u, hu⟩

/-- The `K`-span is closed under addition. -/
theorem InS.add {x y : Matrix (Fin 2) (Fin 2) F} (hx : InS τ X x) (hy : InS τ X y) :
    InS τ X (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨a + b, (comb_add τ X a b).symm⟩

/-- The `K`-span is closed under negation. -/
theorem InS.neg {x : Matrix (Fin 2) (Fin 2) F} (hx : InS τ X x) : InS τ X (-x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨-a, (comb_neg τ X a).symm⟩

/-- The `K`-span is closed under subtraction. -/
theorem InS.sub {x y : Matrix (Fin 2) (Fin 2) F} (hx : InS τ X x) (hy : InS τ X y) :
    InS τ X (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

/-- The `K`-span is closed under scalar multiplication by `τ c`. -/
theorem InS.smul {x : Matrix (Fin 2) (Fin 2) F} (c : K) (hx : InS τ X x) :
    InS τ X (τ c • x) := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨c • a, (comb_smul τ X c a).symm⟩

/-- The `K`-span is closed under multiplication (given the structure constants). -/
theorem InS.mul (hrel : ∀ i j, X i * X j = ∑ k, τ (s i j k) • X k)
    {x y : Matrix (Fin 2) (Fin 2) F} (hx : InS τ X x) (hy : InS τ X y) : InS τ X (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy
  exact ⟨_, comb_mul τ s X hrel a b⟩

/-- Linear independence of the `Xᵢ` over `F` makes `comb τ X` injective (on zero). -/
theorem comb_eq_zero (hX : LinearIndependent F X) {t : Fin 4 → K} (h : comb τ X t = 0) :
    t = 0 := by
  rw [Fintype.linearIndependent_iff] at hX
  funext i
  have := hX (fun i => τ (t i)) h i
  simpa using this

/-- Elements of the `K`-span have trace in `τ K`. -/
theorem InS.trace (htr : ∀ k, (X k).trace = τ (thetaK s k)) {x : Matrix (Fin 2) (Fin 2) F}
    (hx : InS τ X x) : ∃ k : K, x.trace = τ k := by
  obtain ⟨a, rfl⟩ := hx
  refine ⟨∑ i, a i * thetaK s i, ?_⟩
  simp [comb, Matrix.trace_sum, htr]

end Glob

/-- Polarisation identity for `2×2` matrices: for trace-zero `n`, `n m + m n = tr m • n + tr (n m) •
  1`. -/
theorem polar_ch {F : Type} [Field F] (n m : Matrix (Fin 2) (Fin 2) F) (hn : n.trace = 0) :
    n * m + m * n = m.trace • n + (n * m).trace • 1 := by
  rw [Matrix.trace_fin_two] at hn
  have hd : n 1 1 = - n 0 0 := by linear_combination hn
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, hd] <;> ring

/-- A nonzero matrix `n` has `tr (n Xⱼ) ≠ 0` for some `j`, since the `Xⱼ` span `M₂(F)`. -/
theorem exists_trace_ne {F : Type} [Field F] (X : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (hX : LinearIndependent F X) (n : Matrix (Fin 2) (Fin 2) F) (hn : n ≠ 0) :
    ∃ j, (n * X j).trace ≠ 0 := by
  by_contra h
  push Not at h
  have hcard : Fintype.card (Fin 4) = Module.finrank F (Matrix (Fin 2) (Fin 2) F) := by
    simp [Module.finrank_matrix]
  let b := basisOfLinearIndependentOfCardEqFinrank hX hcard
  have hb : ∀ i, b i = X i := fun i => by simp [b]
  have hall : ∀ M : Matrix (Fin 2) (Fin 2) F, (n * M).trace = 0 := by
    intro M
    conv_lhs => rw [← b.sum_repr M]
    simp [Finset.mul_sum, Matrix.trace_sum, hb, h]
  apply hn
  ext i j
  have := hall (Matrix.single j i 1)
  fin_cases i <;> fin_cases j <;>
    simpa [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using this


/-- Product formula for matrix-unit expansions: `(Σ A_ab e_ab)(Σ B_cd e_cd) = Σ (AB)_ad e_ad`. -/
theorem mu_prod {F : Type} [Field F] {R : Type} [Ring R] [Algebra F R] (n m : R) (z : F)
    (h0 : n * n = 0) (hH : n * m + m * n = z • n + 1) (A B : Fin 2 → Fin 2 → F) :
    (∑ a, ∑ b, A a b • mu n m a b) * (∑ c, ∑ d, B c d • mu n m c d) =
      ∑ a, ∑ d, (∑ b, A a b * B b d) • mu n m a d := by
  have hm := mu_mul n m z h0 hH
  simp only [Fin.sum_univ_two, add_mul, mul_add, smul_mul_smul_comm, hm]
  simp
  module

/-- Global splitting: a `K`-form `X` of `M₂(F)` containing a nonzero rational nilpotent is
  isomorphic to `M₂(K)`, i.e. there are linearly independent `qᵢ` over `K` with structure constants
  `s`. -/
theorem global_split {K F : Type} [Field K] [Field F] (τ : K →+* F)
    (s : Fin 4 → Fin 4 → Fin 4 → K) (X : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (hX : LinearIndependent F X) (hrel : ∀ i j, X i * X j = ∑ k, τ (s i j k) • X k)
    {u : Fin 4 → K} (hu : 1 = comb τ X u) (htr : ∀ k, (X k).trace = τ (thetaK s k))
    {t0 : Fin 4 → K} (ht0 : t0 ≠ 0) (hn0 : (comb τ X t0).trace = 0)
    (hn2 : comb τ X t0 * comb τ X t0 = 0) :
    ∃ q : Fin 4 → Matrix (Fin 2) (Fin 2) K, LinearIndependent K q ∧
      ∀ i j, q i * q j = ∑ k, s i j k • q k := by
  set n := comb τ X t0 with hn
  have hn_ne : n ≠ 0 := fun h => ht0 (comb_eq_zero hX h)
  obtain ⟨j, hj⟩ := exists_trace_ne X hX n hn_ne
  have hnS : InS τ X n := ⟨t0, rfl⟩
  obtain ⟨κ, hκ⟩ := (hnS.mul hrel (inS_X j)).trace htr
  have hκ0 : κ ≠ 0 := by
    rintro rfl
    apply hj; rw [hκ]; simp
  set m := τ κ⁻¹ • X j with hm
  have hmS : InS τ X m := (inS_X j).smul κ⁻¹
  have htnm : (n * m).trace = 1 := by
    rw [hm, Matrix.mul_smul, Matrix.trace_smul, hκ, smul_eq_mul, map_inv₀, inv_mul_cancel₀]
    exact (map_ne_zero τ).2 hκ0
  have hH : n * m + m * n = m.trace • n + (1 : Matrix (Fin 2) (Fin 2) F) := by
    have := polar_ch n m hn0
    rwa [htnm, one_smul] at this
  have hpS : InS τ X (n * m) := hnS.mul hrel hmS
  have h1S : InS τ X (1 : Matrix (Fin 2) (Fin 2) F) := ⟨u, hu⟩
  have heS : ∀ a b, InS τ X (mu n m a b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp only [mu, Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact hpS
    · exact hnS
    · exact ((h1S.sub hpS).mul hrel hmS).mul hrel hpS
    · exact h1S.sub hpS
  choose ε hε using heS
  have hindε := fun c : Fin 2 → Fin 2 → F => mu_indep n m (m.trace) hn2 hH hn_ne c
  -- the `ε a b` are `K`-linearly independent
  let combHom : (Fin 4 → K) →+ Matrix (Fin 2) (Fin 2) F :=
    { toFun := comb τ X, map_zero' := by simp [comb], map_add' := comb_add τ X }
  have hcombsum : ∀ g : Fin 2 × Fin 2 → K,
      comb τ X (∑ ab, g ab • ε ab.1 ab.2) = ∑ ab, τ (g ab) • mu n m ab.1 ab.2 := by
    intro g
    have := map_sum combHom (fun ab : Fin 2 × Fin 2 => g ab • ε ab.1 ab.2) Finset.univ
    simp only [combHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, comb_smul] at this
    rw [this]
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [← hε]
  have hind : LinearIndependent K (fun ab : Fin 2 × Fin 2 => ε ab.1 ab.2) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : ∑ ab, τ (g ab) • mu n m ab.1 ab.2 = 0 := by
      rw [← hcombsum, hg]; simp [comb]
    rw [Fintype.sum_prod_type] at h0
    rintro ⟨a, b⟩
    have := hindε (fun a b => τ (g (a, b))) h0 a b
    exact (map_eq_zero τ).1 this
  have hcard : Fintype.card (Fin 2 × Fin 2) = Module.finrank K (Fin 4 → K) := by simp
  let bε := basisOfLinearIndependentOfCardEqFinrank hind hcard
  have hbε : ∀ ab, bε ab = ε ab.1 ab.2 := fun ab => by simp [bε]
  let γ : Fin 4 → Fin 2 × Fin 2 → K := fun i ab => bε.repr (Pi.single i 1) ab
  have hγ : ∀ i, (Pi.single i 1 : Fin 4 → K) = ∑ ab, γ i ab • ε ab.1 ab.2 := by
    intro i
    conv_lhs => rw [← bε.sum_repr (Pi.single i 1)]
    simp [γ, hbε]
  have hXi : ∀ i, X i = ∑ ab, τ (γ i ab) • mu n m ab.1 ab.2 := by
    intro i
    rw [← comb_single τ X i, hγ i, hcombsum]
  have hXi' : ∀ i, X i = ∑ a, ∑ b, τ (γ i (a, b)) • mu n m a b := by
    intro i; rw [hXi i, Fintype.sum_prod_type]
  refine ⟨fun i => Matrix.of fun a b => γ i (a, b), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∀ a b, ∑ i, g i * γ i (a, b) = 0 := by
      intro a b
      have := congrFun (congrFun hg a) b
      simpa [Matrix.sum_apply] using this
    have hz : ∀ a b, ∑ i, τ (g i) * τ (γ i (a, b)) = 0 := by
      intro a b
      simp only [← map_mul, ← map_sum, hg' a b, map_zero]
    have h0 : ∑ i, τ (g i) • X i = 0 := by
      simp only [hXi', Finset.smul_sum, smul_smul]
      calc ∑ i, ∑ a, ∑ b, (τ (g i) * τ (γ i (a, b))) • mu n m a b
          = ∑ a, ∑ b, ∑ i, (τ (g i) * τ (γ i (a, b))) • mu n m a b := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = 0 := by
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
            rw [← Finset.sum_smul, hz a b, zero_smul]
    rw [Fintype.linearIndependent_iff] at hX
    intro i
    exact (map_eq_zero τ).1 (hX (fun i => τ (g i)) h0 i)
  · intro i j
    have key := hrel i j
    simp only [hXi'] at key
    rw [mu_prod n m (m.trace) hn2 hH] at key
    have key2 : ∑ a, ∑ d, (∑ b, τ (γ i (a, b)) * τ (γ j (b, d)) -
        ∑ k, τ (s i j k) * τ (γ k (a, d))) • mu n m a d = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [key]
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [sub_eq_zero]
      calc ∑ k, ∑ a, ∑ b, (τ (s i j k) * τ (γ k (a, b))) • mu n m a b
          = ∑ a, ∑ b, ∑ k, (τ (s i j k) * τ (γ k (a, b))) • mu n m a b := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = _ := rfl
    have hcoef := hindε _ key2
    ext a d
    have := hcoef a d
    rw [sub_eq_zero] at this
    simp only [← map_mul, ← map_sum] at this
    have h' := τ.injective this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact h'

end AbsoluteProfiniteRigidity.Submission.D1
