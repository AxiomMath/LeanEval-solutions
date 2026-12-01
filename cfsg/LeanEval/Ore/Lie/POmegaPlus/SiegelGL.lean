module

public import LeanEval.Ore.Lie.POmegaPlus.SiegelStep
public import LeanEval.Ore.Lie.POmegaOdd.Compound
public import LeanEval.Ore.Lie.GLFactor.WeakReg
public import LeanEval.Ore.Lie.GLFactor.WeakSmall

/-!
# The GL_n layer `siegel_R3a_gen` for `Ω⁺`: from `WeakReg` factorisations

`WeakReg` implies `SiegelRegular` (two-sided, alternating).  For `q ≥ 7` or (`q ≥ 5`, `n` odd) the
factorisation is `GLF.weak_factor_rep` (c-omega-odd-small).  The remaining fields are the single sorried
`siegel_R3a_core`.
-/

public section

namespace CFSG.LeanEval.Ore

open Matrix

variable {n : ℕ} {K : Type} [Field K]

theorem eq_zero_of_rank_zero {A : Matrix (Fin n) (Fin n) K} (h : A.rank = 0) : A = 0 := by
  rw [Matrix.rank] at h
  have h2 := Submodule.finrank_eq_zero.1 h
  rw [LinearMap.range_eq_bot] at h2
  ext i j
  have := congrFun (LinearMap.congr_fun h2 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using this

theorem alt_antisym {B : Matrix (Fin n) (Fin n) K} (hB : Alt B) :
    (∀ i j, B i j = - B j i) ∧ ∀ i, B i i = 0 := by
  have hT := hB.transpose_eq_neg
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have := congrFun (congrFun hT i) j
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    rw [this]; ring
  · have h := hB (Pi.single i 1)
    simpa [Matrix.mulVec_single_one, dotProduct_single] using h

theorem siegelRegular_of_weak (s : GL (Fin n) K) (h : WeakReg (s : Matrix (Fin n) (Fin n) K)) :
    SiegelRegular s := by
  refine ⟨fun B hB hfix => ?_, fun C hC hfix => ?_⟩
  · obtain ⟨h1, h2⟩ := alt_antisym hB
    refine alt_fixed_zero (s : Matrix (Fin n) (Fin n) K)ᵀ B (weak_transpose h.2) h1 h2 ?_
    simpa using hfix
  · obtain ⟨h1, h2⟩ := alt_antisym hC
    exact alt_fixed_zero (s : Matrix (Fin n) (Fin n) K) C h.2 h1 h2 hfix

open Polynomial in
theorem aeval_transpose_pl {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι K) (p : K[X]) :
    aeval Bᵀ p = (aeval B p)ᵀ := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]

open Polynomial in
theorem isCyc_transpose_pl {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι K} {f : K[X]}
    (h : GLCore.IsCyc B f) : GLCore.IsCyc Bᵀ f := by
  refine ⟨by rw [Matrix.charpoly_transpose]; exact h.1, ?_⟩
  have hint : IsIntegral K Bᵀ := Algebra.IsIntegral.isIntegral _
  have d1 : minpoly K Bᵀ ∣ f := by
    apply minpoly.dvd
    rw [aeval_transpose_pl, h.aeval_eq_zero, Matrix.transpose_zero]
  have d2 : f ∣ minpoly K Bᵀ := by
    apply h.dvd
    have := minpoly.aeval K Bᵀ
    rw [aeval_transpose_pl] at this
    simpa using congrArg Matrix.transpose this
  exact eq_of_monic_of_associated (minpoly.monic hint) h.monic (associated_of_dvd_dvd d1 d2)

open Polynomial in
/-- A cyclic `s` with `charpoly s = (X + 1) g`, `g` coprime to its reverse, fixes no nonzero alternating `Y`
under `Y ↦ s Y sᵀ` (one eigenvalue `±1` is allowed).  Characteristic free. -/
theorem altfree_cyc_plus_one (s : Matrix (Fin n) (Fin n) K) (hs : IsUnit s.det) {g : K[X]}
    (hC : GLCore.IsCyc s ((X + 1) * g)) (hg : IsCoprime g g.reverse)
    (Y : Matrix (Fin n) (Fin n) K) (hY : Alt Y) (hfix : s * Y * sᵀ = Y) : Y = 0 := by
  obtain ⟨hYa, hYd⟩ := alt_antisym hY
  have h0 := plus_one_mul_eq_zero s hs hC hg Y hfix
  obtain ⟨e, he⟩ := eigen_line s hC
  refine alt_rank_one_zero e Y (fun j => he _ ?_) hYa hYd
  funext i
  have := congrFun (congrFun h0 i) j
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this

open Polynomial in
theorem siegelRegular_cyc_plus_one (s : GL (Fin n) K) {g : K[X]}
    (hC : GLCore.IsCyc (s : Matrix (Fin n) (Fin n) K) ((X + 1) * g)) (hg : IsCoprime g g.reverse) :
    SiegelRegular s := by
  refine ⟨fun B hB hfix => ?_, fun C hC' hfix => ?_⟩
  · refine altfree_cyc_plus_one (s : Matrix (Fin n) (Fin n) K)ᵀ ?_ (isCyc_transpose_pl hC) hg B hB ?_
    · rw [Matrix.det_transpose]; exact Matrix.isUnits_det_units s
    · simpa using hfix
  · exact altfree_cyc_plus_one (s : Matrix (Fin n) (Fin n) K) (Matrix.isUnits_det_units s) hC hg C hC' hfix

open Polynomial in
/-- adapter: a `CycFact` for `P` gives `P = s (g₀ s g₀⁻¹)⁻¹` with `s` cyclic of charpoly `f`
(all elements of `K` are squares). -/
theorem cycfact_split_pl (P : GL (Fin n) K) (f : K[X])
    (hf : GLCore.CycFact f (P : Matrix (Fin n) (Fin n) K))
    (Q : GL (Fin n) K → Prop)
    (hW : ∀ s : GL (Fin n) K, GLCore.IsCyc (s : Matrix (Fin n) (Fin n) K) f → Q s)
    (hall : ∀ x : K, IsSquare x) :
    ∃ s g₀ : GL (Fin n) K, Q s ∧ IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧
      IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧ P = s * (g₀ * s * g₀⁻¹)⁻¹ := by
  obtain ⟨s, g, hsC, hP⟩ := GLCore.cycFact_conj_form (Matrix.isUnits_det_units P) hf
  exact ⟨s, g, hW s hsC, hall _, hall _, Units.ext hP⟩

theorem nonscalar_of_rank_one (hn : 2 ≤ n) (c : K) (P : Matrix (Fin n) (Fin n) K)
    (hr : (P - c • 1).rank = 1) : ∀ d : K, P ≠ d • 1 := by
  intro d hd
  obtain ⟨a, v, -, -, hM⟩ := GLCore.exists_vecMulVec_of_rank_eq_one _ hr
  have hM' : (d - c) • (1 : Matrix (Fin n) (Fin n) K) = vecMulVec a v := by
    rw [← hM, hd, sub_smul]
  by_cases hdc : d - c = 0
  · rw [hdc, zero_smul] at hM'
    rw [hd, ← sub_smul, hdc, zero_smul] at hr
    simp at hr
  · have hdiag : ∀ i, (d - c) = a i * v i := fun i => by
      have := congrFun (congrFun hM' i) i
      simpa [vecMulVec_apply] using this
    have hoff : ∀ i j, i ≠ j → a i * v j = 0 := fun i j hij => by
      have := congrFun (congrFun hM' i) j
      simpa [vecMulVec_apply, Matrix.one_apply_ne hij] using this.symm
    let i0 : Fin n := ⟨0, by omega⟩
    let j0 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ j0 := fun h => by simpa [i0, j0] using congrArg Fin.val h
    have h1 : a i0 * v i0 ≠ 0 := by rw [← hdiag]; exact hdc
    have h2 : a j0 * v j0 ≠ 0 := by rw [← hdiag]; exact hdc
    have h3 := hoff i0 j0 hne
    rcases mul_eq_zero.1 h3 with h | h
    · exact h1 (by rw [h, zero_mul])
    · exact h2 (by rw [h, mul_zero])

open Polynomial in
/-- `q = 2`, transvections, `n ≥ 4`: `f = (X + 1) · g` with `g = (X³+X+1)^a · r` coprime to its reverse
(the families of `weak_factor_two_good`); `cycFact_transvection_gen` + alternating regularity with one
eigenvalue `1` allowed. -/
theorem siegel_transv_two (hn : 4 ≤ n) [Finite K] (hK : Nat.card K = 2) (P : GL (Fin n) K)
    (hdet : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hr : ((P : Matrix (Fin n) (Fin n) K) - 1).rank = 1) :
    ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
      IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
  have h2 : (2 : K) = 0 := GLCore.two_eq_zero_of_card_two hK
  have h2' : ((2 : ℕ) : K[X]) = 0 := by
    have := GLCore.polyC_two_zero (K := K) h2
    simpa using this
  have h2'' : (2 : K[X]) = 0 := by exact_mod_cast h2'
  have hall := isSquare_of_card_two hK
  have hsq0 := sq_zero_of_rank_one_det _ hr hdet
  have hX1 : (X + 1 : K[X]).Monic := by monicity!
  have hX1d : (X + 1 : K[X]).natDegree = 1 := by compute_degree!
  have key : ∀ g : K[X], g.Monic → g.natDegree + 1 = n → g.coeff 0 ≠ 0 → 3 ≤ g.natDegree →
      IsCoprime g g.reverse →
      ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
        IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
    intro g hg hgd hg0 hg3 hcop
    have hmon : ((X + 1) * g : K[X]).Monic := hX1.mul hg
    have hdeg : ((X + 1) * g : K[X]).natDegree = n := by
      rw [natDegree_mul hX1.ne_zero hg.ne_zero, hX1d]; omega
    have h0 : ((X + 1) * g : K[X]).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_mul]
      simp only [eval_add, eval_X, eval_one, zero_add, one_mul]
      rwa [← coeff_zero_eq_eval_zero]
    have hirr : ¬ Irreducible ((X + 1) * g : K[X]) := by
      intro hi
      rcases hi.isUnit_or_isUnit rfl with hu | hu
      · have := natDegree_eq_zero_of_isUnit hu; omega
      · have := natDegree_eq_zero_of_isUnit hu; omega
    have hcf := GLCore.cycFact_transvection_gen hmon hdeg h0 hirr (Or.inr (by omega))
      (P : Matrix (Fin n) (Fin n) K) hr hsq0
    obtain ⟨s, g₀, hs, hsq, hgsq, e⟩ := cycfact_split_pl P ((X + 1) * g) hcf SiegelRegular
      (fun s hs => siegelRegular_cyc_plus_one s hs hcop) hall
    refine ⟨1, s, g₀, hs, hsq, hgsq, ?_⟩
    rw [e]; group
  have hA : (X ^ 3 + X + 1 : K[X]).Monic := by monicity!
  have hAd : (X ^ 3 + X + 1 : K[X]).natDegree = 3 := by compute_degree!
  have key2 : ∀ (a e : ℕ) (r : K[X]), r.Monic → r.natDegree = e → r.coeff 0 ≠ 0 →
      3 * a + e + 1 = n → 3 ≤ 3 * a + e →
      IsCoprime ((X ^ 3 + X + 1) ^ a * r : K[X]) ((X ^ 3 + X + 1) ^ a * r : K[X]).reverse →
      ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
        IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
    intro a e r hr1 hre hr0 hne h3 hcop
    refine key _ ((hA.pow a).mul hr1) ?_ ?_ (by
      rw [natDegree_mul (pow_ne_zero a hA.ne_zero) hr1.ne_zero, natDegree_pow, hAd, hre]; omega) hcop
    · rw [natDegree_mul (pow_ne_zero a hA.ne_zero) hr1.ne_zero, natDegree_pow, hAd, hre]; omega
    · rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow]
      simp only [eval_add, eval_pow, eval_X, eval_one]
      norm_num
      rwa [← coeff_zero_eq_eval_zero]
  rcases Nat.lt_or_ge (n % 3) 1 with h0 | h0
  · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 6 := ⟨(n - 6) / 3, by omega⟩
    refine key2 a 5 (X ^ 5 + X ^ 2 + 1) (by monicity!) (by compute_degree!)
      (by rw [coeff_zero_eq_eval_zero]; simp) (by omega) (by omega) (WF.cop_rev_2_A_C h2'' a)
  · rcases Nat.lt_or_ge (n % 3) 2 with h1 | h1
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 1 := ⟨(n - 1) / 3, by omega⟩
      refine key2 a 0 1 monic_one (by simp) (by simp) (by omega) (by omega) ?_
      exact WF.cop_rev_2_A_one h2'' a
    · obtain ⟨a, rfl⟩ : ∃ a, n = 3 * a + 5 := ⟨(n - 5) / 3, by omega⟩
      refine key2 a 4 (X ^ 4 + X + 1) (by monicity!) (by compute_degree!)
        (by rw [coeff_zero_eq_eval_zero]; simp) (by omega) (by omega) (WF.cop_rev_2_A_B h2'' a)

/-- **Explicit witnesses** (`q = 2, 3`, all `n ≥ 4`): transvections (`rank (P - 1) = 1`) for `q ∈ {2,3}` and
`-`transvections (`rank (P + 1) = 1`) for `q = 3`.  `q = 2`: `siegel_transv_two`; `q = 3`: `GLF.weak_factor`. -/
theorem siegel_R3a_transv (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : Nat.card K = 2 ∨ Nat.card K = 3)
    (P : GL (Fin n) K) (hP : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hT : Matrix.rank ((P : Matrix (Fin n) (Fin n) K) - 1) = 1 ∨
      (Nat.card K = 3 ∧ Matrix.rank ((P : Matrix (Fin n) (Fin n) K) + 1) = 1)) :
    ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
      IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
  rcases hq with hK | hK
  · have hr : Matrix.rank ((P : Matrix (Fin n) (Fin n) K) - 1) = 1 := by
      rcases hT with h | ⟨h3, _⟩
      · exact h
      · omega
    exact siegel_transv_two hn hK P hP hr
  · have hP' : P = 1 ∨ ∀ d : K, (P : Matrix (Fin n) (Fin n) K) ≠ d • 1 := by
      right
      rcases hT with h | ⟨_, h⟩
      · exact nonscalar_of_rank_one (by omega) 1 _ (by simpa using h)
      · exact nonscalar_of_rank_one (by omega) (-1) _ (by simpa [neg_smul, sub_neg_eq_add] using h)
    obtain ⟨h, s, g₀, hs, -, hsq, hgq, e⟩ := GLF.weak_factor n (by omega) K P hP hP'
      (fun h2' => absurd h2' (by omega))
    refine ⟨h, s, g₀, siegelRegular_of_weak s hs, hsq, hgq, ?_⟩
    rw [e]; group

/-- **Open core** (non-transvection part): `q ∈ {2,3,4}`, or `q = 5` with `n` even; for `q ≤ 3`, `P` is neither a
transvection nor (`q = 3`) a `-`transvection; `P` is `1` or non-scalar.  This is glcore's `master_*`. -/
theorem siegel_R3a_core (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (hq : ¬ ((Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K))
    (P : GL (Fin n) K) (hP : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP' : P = 1 ∨ ∀ d : K, (P : Matrix (Fin n) (Fin n) K) ≠ d • 1)
    (hT1 : Nat.card K ≤ 3 → Matrix.rank ((P : Matrix (Fin n) (Fin n) K) - 1) ≠ 1)
    (hT2 : Nat.card K = 3 → Matrix.rank ((P : Matrix (Fin n) (Fin n) K) + 1) ≠ 1) :
    ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
      IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
  have h2 : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨h, s, g₀, hs, -, hsq, hgq, e⟩ : ∃ h s g₀ : GL (Fin n) K,
      WeakReg (s : Matrix (Fin n) (Fin n) K) ∧
      WeakReg ((g₀ * s * g₀⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) ∧
      IsSquare ((s : Matrix (Fin n) (Fin n) K).det) ∧ IsSquare ((g₀ : Matrix (Fin n) (Fin n) K).det) ∧
      h * P * h⁻¹ = s * (g₀ * s * g₀⁻¹)⁻¹ := by
    exact GLF.weak_factor n (by omega) K P hP hP' (fun h2' => hT1 (by omega))
  refine ⟨h, s, g₀, siegelRegular_of_weak s hs, hsq, hgq, ?_⟩
  rw [e]; group


/-- (R3a, general `q`) **GL_n layer** for `Ω⁺`: for `n ≥ 4`, every `P ∈ SL_n(K)` that is `1` or non-scalar
is `GL_n`-conjugate to `s · (t s⁻¹ t⁻¹)` with `s` Siegel-regular in the alternating two-sided sense (one eigenvalue
`±1` allowed) and `det s`, `det t` squares.  (Scalar `P ≠ 1` is not covered and is avoided in the big cell.) -/
theorem siegel_R3a_gen (n : ℕ) (hn : 4 ≤ n) (K : Type) [Field K] [Finite K]
    (P : GL (Fin n) K) (hP : (P : Matrix (Fin n) (Fin n) K).det = 1)
    (hP' : P = 1 ∨ ∀ d : K, (P : Matrix (Fin n) (Fin n) K) ≠ d • 1) :
    ∃ h s t : GL (Fin n) K, SiegelRegular s ∧ IsSquare (s : Matrix (Fin n) (Fin n) K).det ∧
      IsSquare (t : Matrix (Fin n) (Fin n) K).det ∧ h * P * h⁻¹ = s * (t * s⁻¹ * t⁻¹) := by
  by_cases hq : (Odd n ∧ 5 ≤ Nat.card K) ∨ 7 ≤ Nat.card K
  · obtain ⟨h, s, g₀, hs, -, hsq, hgq, e⟩ := weak_factor_rep n (by omega) hq P hP hP'
    refine ⟨h, s, g₀, siegelRegular_of_weak s hs, hsq, hgq, ?_⟩
    rw [e]; group
  · by_cases hq23 : Nat.card K = 2 ∨ Nat.card K = 3
    · by_cases hT : Matrix.rank ((P : Matrix (Fin n) (Fin n) K) - 1) = 1 ∨
          (Nat.card K = 3 ∧ Matrix.rank ((P : Matrix (Fin n) (Fin n) K) + 1) = 1)
      · exact siegel_R3a_transv n hn K hq23 P hP hT
      · push Not at hT
        exact siegel_R3a_core n hn K hq P hP hP' (fun _ => hT.1) (fun h3 => hT.2 h3)
    · have h2 : 1 < Nat.card K := Finite.one_lt_card
      exact siegel_R3a_core n hn K hq P hP hP' (fun h3 => absurd h3 (by omega)) (fun h3 => absurd h3 (by tauto))

end CFSG.LeanEval.Ore
