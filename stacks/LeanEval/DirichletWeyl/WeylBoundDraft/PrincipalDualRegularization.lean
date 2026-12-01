module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalDualRegularization

open Complex Filter Set GlobalZAllPrimes
open scoped Topology

/-- The actual residue of the principal Dirichlet L-function. -/
def residue (q : ℕ) : ℂ := (q.totient : ℂ) / (q : ℂ)

theorem residue_eq_primeFactors (q : ℕ) [NeZero q] :
    residue q = ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
  have h := congrArg (fun x : ℚ => (x : ℂ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  rw [residue,h,mul_div_cancel_left₀ _ (show (q : ℂ) ≠ 0 by exact_mod_cast NeZero.ne q)]

theorem residue_ne_zero (q : ℕ) [NeZero q] : residue q ≠ 0 := by
  apply div_ne_zero
  · exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  · exact_mod_cast NeZero.ne q

/-- The pole is filled by its residue, rather than the raw totalized value zero. -/
def regL (q : ℕ) [NeZero q] : ℂ → ℂ :=
  Function.update (fun z => (z-1)*(1 : DirichletCharacter ℂ q).LFunction z) 1 (residue q)

theorem regL_eq_mathlib (q : ℕ) [NeZero q] : regL q = DirichletCharacter.LFunctionTrivChar₁ q := by
  rw [regL,residue_eq_primeFactors]

theorem regL_one (q : ℕ) [NeZero q] : regL q 1 = residue q := Function.update_self ..

theorem regL_of_ne_one (q : ℕ) [NeZero q] {z : ℂ} (hz : z ≠ 1) :
    regL q z = (z-1)*(1 : DirichletCharacter ℂ q).LFunction z := Function.update_of_ne hz ..

/-- The existing removable-singularity proof gives an entire filled function. -/
theorem differentiable_regL (q : ℕ) [NeZero q] : Differentiable ℂ (regL q) := by
  rw [regL_eq_mathlib]
  exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q

theorem analyticAt_regL (q : ℕ) [NeZero q] (z : ℂ) : AnalyticAt ℂ (regL q) z :=
  (differentiable_regL q).analyticAt z

/-- Residue normalization for the actual continued L-function, along the punctured neighborhood. -/
theorem principal_residue (q : ℕ) [NeZero q] :
    Tendsto (fun z => (z-1)*(1 : DirichletCharacter ℂ q).LFunction z) (𝓝[≠] 1) (𝓝 (residue q)) := by
  rw [residue_eq_primeFactors]
  exact DirichletCharacter.LFunctionTrivChar_residue_one

/-- The unfilled totalized product is not continuous at the pole. -/
theorem not_continuousAt_raw (q : ℕ) [NeZero q] :
    ¬ ContinuousAt (fun z => (z-1)*(1 : DirichletCharacter ℂ q).LFunction z) 1 := by
  intro h
  have he := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) (principal_residue q)
  have hz : residue q = 0 := by simpa using he.symm
  exact residue_ne_zero q hz

/-- The four regularizing linear factors, including the original coordinate order. -/
def polarFactor (s : Fin 4 → ℂ) : ℂ := ∏ i, (s i-1)

/-- All four filled principal numerator factors. -/
def numerator (q : ℕ) [NeZero q] (s : Fin 4 → ℂ) : ℂ := ∏ i, regL q (s i)

/-- The genuine principal dual coefficient with every possible simple pole removed. -/
def regularized {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * naturalSeries 1 χ s * numerator q s /
    (1 : DirichletCharacter ℂ q).LFunction (s 0+s 3)

theorem numerator_eq (q : ℕ) [NeZero q] (s : Fin 4 → ℂ) (hs : ∀ i, s i ≠ 1) :
    numerator q s = polarFactor s * DualLProduct.product (1 : DirichletCharacter ℂ q) s := by
  simp only [numerator,regL_of_ne_one q (hs _),Finset.prod_mul_distrib,polarFactor]
  congr 1
  simp [DualLProduct.product,Fin.prod_univ_succ]
  ring

/-- Off the pole planes, the filled expression equals the original principal term times its four linear factors. -/
theorem regularized_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hs : ∀ i, s i ≠ 1) :
    regularized χ s = polarFactor s * DualAllPrimes.principal χ s := by
  rw [regularized,numerator_eq q s hs,DualAllPrimes.principal,DualLRatio.ratio]
  ring

theorem differentiable_numerator (q : ℕ) [NeZero q] : Differentiable ℂ (numerator q) := by
  have hL := differentiable_regL q
  unfold numerator
  simp only [Fin.prod_univ_succ]
  fun_prop

/-- Joint complex differentiability includes every pole plane throughout the product half-plane. -/
theorem differentiableAt_regularized {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) : DifferentiableAt ℂ (regularized χ) s := by
  have hd : 1 < (s 0+s 3).re := by simp only [Complex.add_re]; linarith [hs 0,hs 3]
  have hne : s 0+s 3 ≠ 1 := by intro h; rw [h] at hd; norm_num at hd
  have hden : DifferentiableAt ℂ (fun z : Fin 4 → ℂ =>
      (1 : DirichletCharacter ℂ q).LFunction (z 0+z 3)) s :=
    (DirichletCharacter.differentiableAt_LFunction _ _ (.inl hne)).comp s (by fun_prop)
  have hi := (differentiableAt_inv (𝕜 := ℂ) (DualLRatio.denominator_ne_zero hd)).comp s hden
  change DifferentiableAt ℂ (fun z => (q.totient : ℂ)⁻¹ * naturalSeries 1 χ z * numerator q z /
    (1 : DirichletCharacter ℂ q).LFunction (z 0+z 3)) s
  simp only [div_eq_mul_inv]
  exact (((differentiableAt_naturalSeries hq 1 χ hχ s hs).const_mul _).mul
    (differentiable_numerator q s)).mul hi

/-- The complete regularized function is holomorphic on the open product half-plane. -/
theorem differentiableOn_regularized {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    DifferentiableOn ℂ (regularized χ) {s | ∀ i, 1/2 < (s i).re} :=
  fun s hs => (differentiableAt_regularized hq χ hχ s hs).differentiableWithinAt

/-- A single pole plane replaces exactly its numerator factor by the actual residue. -/
theorem numerator_on_pole (q : ℕ) [NeZero q] (s : Fin 4 → ℂ) (i : Fin 4) (hi : s i = 1) :
    numerator q s = residue q * ∏ j ∈ Finset.univ.erase i, regL q (s j) := by
  classical
  have h := Finset.mul_prod_erase Finset.univ (fun j => regL q (s j)) (Finset.mem_univ i)
  rw [hi,regL_one] at h
  exact h.symm

/-- Cancellation of phi(q) against the residue leaves exactly 1/q on each filled pole plane. -/
theorem regularized_on_pole {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : Fin 4 → ℂ) (i : Fin 4) (hi : s i = 1) :
    regularized χ s = (q : ℂ)⁻¹ * naturalSeries 1 χ s *
      (∏ j ∈ Finset.univ.erase i, regL q (s j)) /
        (1 : DirichletCharacter ℂ q).LFunction (s 0+s 3) := by
  classical
  rw [regularized,numerator_on_pole q s i hi,residue,div_eq_mul_inv]
  congr 1
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  calc
    _ = ((q.totient : ℂ)⁻¹ * (q.totient : ℂ)) * (q : ℂ)⁻¹ * naturalSeries 1 χ s *
      (∏ j ∈ Finset.univ.erase i, regL q (s j)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hφ,one_mul]

theorem numerator_all_one (q : ℕ) [NeZero q] : numerator q (fun _ => 1) = (residue q)^4 := by
  simp [numerator,regL_one]

/-- The complete intersection of all four possible polar planes. -/
theorem regularized_all_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    regularized χ (fun _ => 1) = (q.totient : ℂ)⁻¹ * naturalSeries 1 χ (fun _ => 1) *
      (residue q)^4 / (1 : DirichletCharacter ℂ q).LFunction 2 := by
  simp only [regularized,numerator_all_one,one_add_one_eq_two]

/-- Away from the planes the original principal term is recovered by division. -/
theorem principal_eq_div {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : Fin 4 → ℂ) (hs : ∀ i, s i ≠ 1) :
    DualAllPrimes.principal χ s = regularized χ s / polarFactor s := by
  have hne : polarFactor s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => sub_ne_zero.mpr (hs i))
  rw [regularized_eq χ s hs,mul_div_cancel_left₀ _ hne]

/-- Conductor one retains the correctly filled Riemann-zeta regularization. -/
theorem regL_modOne : regL 1 = Function.update (fun z => (z-1)*riemannZeta z) 1 1 := by
  simp [regL,residue,DirichletCharacter.LFunction_modOne_eq]

/-- The actual q=1 supported series is one, so the regularized term has no hidden local factor. -/
theorem regularized_modOne (χ : DirichletCharacter ℂ 1) (s : Fin 4 → ℂ) :
    regularized χ s = numerator 1 s / riemannZeta (s 0+s 3) := by
  simp [regularized,naturalSeries_one,DirichletCharacter.LFunction_modOne_eq]

theorem regularized_modOne_all_one (χ : DirichletCharacter ℂ 1) :
    regularized χ (fun _ => 1) = (riemannZeta 2)⁻¹ := by
  norm_num [regularized_modOne,numerator_all_one,residue]

/-- The actual principal expression has the filled limit at every intersection of the possible pole planes. -/
theorem tendsto_polarFactor_mul_principal {q : ℕ} [NeZero q] (hq : q.IsCubeFree')
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1/2 < (s i).re) :
    Tendsto (fun z => polarFactor z * DualAllPrimes.principal χ z)
      (𝓝[{z : Fin 4 → ℂ | ∀ i, z i ≠ 1}] s) (𝓝 (regularized χ s)) := by
  apply ((differentiableAt_regularized hq χ hχ s hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact regularized_eq χ z hz

end DirichletWeylBound.PrincipalDualRegularization
