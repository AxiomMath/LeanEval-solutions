module

public import LeanEval.DirichletWeyl.WeylBoundDraft.LocalZAllCharacters
public import LeanEval.DirichletWeyl.WeylBoundDraft.CubeFreeCharacterSum

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.LocalZProduct

open Complex LocalZAllCharacters

/-- Prime factors, used only as a finite index set; q=1 gives the empty product. -/
abbrev Factor (q : ℕ) := {p : ℕ // p ∈ q.primeFactors}

instance factor_prime {q : ℕ} (r : Factor q) : Fact r.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors r.property⟩

abbrev Family (q : ℕ) := (r : Factor q) → DirichletCharacter ℂ (r.val ^ q.factorization r.val)

/-- The genuine finite product of the local Hhat Dirichlet series. -/
def product {q : ℕ} (ψ χ : Family q) (η : Factor q → Fin 4 → ℕ → ℂ)
    (s : Fin 4 → ℂ) : ℂ := ∏ r : Factor q,
      LocalZ.series (q.factorization r.val) (ψ r) (χ r) (η r) s

theorem factor_exponent {q : ℕ} (hq : q.IsCubeFree') (r : Factor q) :
    q.factorization r.val = 1 ∨ q.factorization r.val = 2 := by
  have hp := Nat.prime_of_mem_primeFactors r.property
  have hpos := hp.factorization_pos_of_dvd hq.ne_zero (Nat.dvd_of_mem_primeFactors r.property)
  have hlt := hq.factorization_lt_three hp
  omega

/-- Exact local prime cancellation adapter without dependent-modulus simplification. -/
theorem prime_bound_at_level {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    {p q : ℕ} [Fact p.Prime] [NeZero q] (hq : q = p)
    (χ ψ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ‖localCharacterSum χ ψ‖ ≤ A * (p : ℝ) := by
  subst q
  exact norm_prime_localCharacterSum_le hA hprime p χ ψ hχ

/-- Uniform local bound with precisely the remaining prime-field estimate as premise. -/
theorem norm_local_le {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k = 1 ∨ k = 2)
    {A σ : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A) (hσ : 1/2 < σ)
    (ψ χ : DirichletCharacter ℂ (p^k)) (hχ : χ.IsPrimitive)
    (η : Fin 4 → ℕ → ℂ) (hη0 : ∀ i, η i 0 = 1) (hη : ∀ i n, ‖η i n‖ ≤ 1)
    (s : Fin 4 → ℂ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖LocalZ.series k ψ χ η s‖ ≤ (squareConstant σ + A) * ((p^k : ℕ) : ℝ)^(3/2 : ℝ) := by
  have hA0 : 0 ≤ A := by linarith
  rcases hk with rfl | rfl
  · simpa using norm_prime_series_le_of_local_bound ψ χ hχ η hη0 hη s hσ hA0 hs
      (fun ξ _ => prime_bound_at_level hA hprime (pow_one p) χ ξ hχ)
  · have h := norm_square_series_le ψ χ hχ η hη0 hη s hσ hs
    have he : ((p^2 : ℕ) : ℝ)^(3/2 : ℝ) = (p : ℝ)^3 := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      norm_num
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Joint holomorphy of the actual finite local product needs no cancellation estimate. -/
theorem differentiableAt_product {q : ℕ} (hq : q.IsCubeFree')
    (ψ χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, 1/2 < (s i).re) :
    DifferentiableAt ℂ (product ψ χ η) s := by
  unfold product
  exact (HasFDerivAt.finsetProd (fun r _ =>
    (differentiableAt_series _ (factor_exponent hq r) (ψ r) (χ r) (hχ r) (η r) (hη0 r) (hη r) s hs).hasFDerivAt)).differentiableAt

/-- Prime-power sizes multiply to q, with the exact real exponent. -/
theorem prod_level_rpow (q : ℕ) (hq : q ≠ 0) (a : ℝ) :
    (∏ r : Factor q, ((r.val ^ q.factorization r.val : ℕ) : ℝ)^a) = (q : ℝ)^a := by
  rw [Real.finsetProd_rpow _ _ (fun r _ => Nat.cast_nonneg _), ← Nat.cast_prod]
  congr 2
  exact (Nat.prod_primeFactors_coe_pow_factorization hq).symm

/-- All local q^(3/2) factors and per-prime constants multiply exactly. -/
theorem norm_product_le {q : ℕ} (hq : q.IsCubeFree')
    {A σ : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A) (hσ : 1/2 < σ)
    (ψ χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖product ψ χ η s‖ ≤ (squareConstant σ + A)^q.primeFactors.card * (q : ℝ)^(3/2 : ℝ) := by
  rw [product, norm_prod]
  calc
    _ ≤ ∏ r : Factor q, (squareConstant σ + A) * ((r.val ^ q.factorization r.val : ℕ) : ℝ)^(3/2 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro r _; positivity
      · intro r _; exact norm_local_le _ (factor_exponent hq r) hA hprime hσ (ψ r) (χ r) (hχ r) (η r) (hη0 r) (hη r) s hs
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, prod_level_rpow q hq.ne_zero]; simp

/-- Uniform finite Euler-factor bound: every per-prime constant is absorbed in q^ε. -/
theorem exists_product_bound {A : ℝ} (hA : 2 ≤ A) (hprime : PrimeFieldCharacterSumBound A)
    (σ ε : ℝ) (hσ : 1/2 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), q.IsCubeFree' →
      ∀ (ψ χ : Family q), (∀ r, (χ r).IsPrimitive) →
      ∀ η : Factor q → Fin 4 → ℕ → ℂ, (∀ r i, η r i 0 = 1) →
      (∀ r i n, ‖η r i n‖ ≤ 1) → ∀ s : Fin 4 → ℂ, (∀ i, σ ≤ (s i).re) →
      ‖product ψ χ η s‖ ≤ C * (q : ℝ)^(3/2 + ε) := by
  have hK : 1 ≤ squareConstant σ + A := by linarith [squareConstant_pos σ hσ]
  obtain ⟨C,hC,hbound⟩ := exists_primeFactor_loss (squareConstant σ+A) ε hK hε
  refine ⟨C,hC,?_⟩
  intro q hq ψ χ hχ η hη0 hη s hs
  apply (norm_product_le hq hA hprime hσ ψ χ hχ η hη0 hη s hs).trans
  calc
    _ ≤ (C * (q : ℝ)^ε) * (q : ℝ)^(3/2 : ℝ) := mul_le_mul_of_nonneg_right (hbound q hq.ne_zero) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero))]; congr 2; ring

/-- Strong-half-plane principal local constant, independent of the prime. -/
def principalConstant (σ : ℝ) : ℝ :=
  LocalGeometricSeries.geometricConstant (σ-1)^3 + LocalGeometricSeries.geometricConstant (σ-1)

theorem principalConstant_pos {σ : ℝ} (hσ : 1 < σ) : 0 < principalConstant σ := by
  have h := LocalGeometricSeries.geometricConstant_pos (sub_pos.mpr hσ)
  unfold principalConstant
  positivity

/-- The principal local product loses only q and a fixed factor for each prime. -/
theorem norm_principal_product_le {q : ℕ} (hq : q.IsCubeFree')
    {σ : ℝ} (hσ : 1 < σ) (χ : Family q) (hχ : ∀ r, (χ r).IsPrimitive)
    (η : Factor q → Fin 4 → ℕ → ℂ) (hη0 : ∀ r i, η r i 0 = 1)
    (hη : ∀ r i n, ‖η r i n‖ ≤ 1) (s : Fin 4 → ℂ) (hs : ∀ i, σ ≤ (s i).re) :
    ‖product (fun _ => 1) χ η s‖ ≤ (principalConstant σ)^q.primeFactors.card * (q : ℝ) := by
  rw [product, norm_prod]
  calc
    _ ≤ ∏ r : Factor q, principalConstant σ * ((r.val ^ q.factorization r.val : ℕ) : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro r _; positivity
      · intro r _
        simpa [principalConstant] using LocalZPrincipal.norm_series_strong_bound _
          (factor_exponent hq r) (χ r) (hχ r) (η r) (hη0 r) (hη r) s hσ hs
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, ← Nat.cast_prod,
        ← Nat.prod_primeFactors_coe_pow_factorization hq.ne_zero]
      simp

/-- No finite-field cancellation premise is needed for the principal product. -/
theorem exists_principal_product_bound (σ ε : ℝ) (hσ : 1 < σ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), q.IsCubeFree' →
      ∀ χ : Family q, (∀ r, (χ r).IsPrimitive) →
      ∀ η : Factor q → Fin 4 → ℕ → ℂ, (∀ r i, η r i 0 = 1) →
      (∀ r i n, ‖η r i n‖ ≤ 1) → ∀ s : Fin 4 → ℂ, (∀ i, σ ≤ (s i).re) →
      ‖product (fun _ => 1) χ η s‖ ≤ C * (q : ℝ)^(1 + ε) := by
  obtain ⟨C,hC,hbound⟩ := exists_primeFactor_loss (principalConstant σ+1) ε
    (by linarith [principalConstant_pos hσ]) hε
  refine ⟨C,hC,?_⟩
  intro q hq χ hχ η hη0 hη s hs
  have hpow : (principalConstant σ)^q.primeFactors.card ≤ (principalConstant σ+1)^q.primeFactors.card :=
    pow_le_pow_left₀ (principalConstant_pos hσ).le (by linarith) _
  apply (norm_principal_product_le hq hσ χ hχ η hη0 hη s hs).trans
  calc
    _ ≤ (C * (q : ℝ)^ε) * (q : ℝ) :=
      mul_le_mul_of_nonneg_right (hpow.trans (hbound q hq.ne_zero)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq.ne_zero)), Real.rpow_one]
      ring

end DirichletWeylBound.LocalZProduct
