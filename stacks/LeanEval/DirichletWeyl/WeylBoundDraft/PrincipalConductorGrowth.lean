module

public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalLocalProduct
public import LeanEval.DirichletWeyl.WeylBoundDraft.PrincipalCoarseGrowth

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.PrincipalConductorGrowth
open Complex Real PrincipalDualRegularization GlobalZAllPrimes

/-- Uniform principal natural-series bound, with the exact genuine CRT phase and local characters. -/
theorem exists_naturalSeries_bound (a ε : ℝ) (ha : 1/2 < a) (ha1 : a ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ s : Fin 4 → ℂ,
      (∀ i, a ≤ (s i).re) → ‖naturalSeries 1 χ s‖ ≤ C*(q : ℝ)^(2-a+ε) := by
  obtain ⟨C,hC,hprod⟩ := PrincipalLocalProduct.exists_product_bound a ε ha ha1 hε
  refine ⟨C,hC,?_⟩
  intro q _ hq χ hχ s hs
  rw [naturalSeries_eq hq 1 χ hχ s (fun i => ha.trans_le (hs i)),globalPhase_one,one_mul]
  have hf : localFamily (1 : DirichletCharacter ℂ q) = fun _ => 1 := funext localFamily_one
  rw [hf]
  exact hprod q hq (localFamily χ) (localFamily_primitive χ hχ)
    (localTwist (1 : DirichletCharacter ℂ q)) (localTwist_zero 1)
    (fun r i n => (norm_localTwist 1 r i n).le) s hs

/-- All four missing Euler products together contribute only an arbitrarily small conductor power. -/
theorem exists_numerator_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ s : Fin 4 → ℂ,
      (∀ i, 1/2 ≤ (s i).re) → ‖numerator q s‖ ≤ C*(q : ℝ)^ε*(1+‖s‖)^8 := by
  obtain ⟨E,hE,hbound⟩ := exists_primeFactor_loss 16 ε (by norm_num) hε
  refine ⟨81*E,by positivity,?_⟩
  intro q _ s hs
  have he : (3*(2 : ℝ)^q.primeFactors.card)^4 = 81*(16 : ℝ)^q.primeFactors.card := by
    rw [mul_pow,← pow_mul,Nat.mul_comm q.primeFactors.card 4,pow_mul]
    norm_num
  calc
    _ ≤ (3*(2 : ℝ)^q.primeFactors.card)^4*(1+‖s‖)^8 := PrincipalCoarseGrowth.norm_numerator_le s hs
    _ = (81*(16 : ℝ)^q.primeFactors.card)*(1+‖s‖)^8 := by rw [he]
    _ ≤ (81*(E*(q : ℝ)^ε))*(1+‖s‖)^8 := by gcongr; exact hbound q (NeZero.ne q)
    _ = _ := by ring

/-- Unconditional uniform conductor growth of the genuine filled principal term through every pole plane. -/
theorem exists_regularized_bound (a ε : ℝ) (ha : 1/2 < a) (ha1 : a ≤ 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], q.IsCubeFree' →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ s : Fin 4 → ℂ,
      (∀ i, a ≤ (s i).re) → ‖regularized χ s‖ ≤ C*(q : ℝ)^(1-a+ε)*(1+‖s‖)^8 := by
  obtain ⟨D,hD,hnatural⟩ := exists_naturalSeries_bound a (ε/3) ha ha1 (by positivity)
  obtain ⟨E,hE,htot⟩ := TotientLoss.exists_reciprocal_totient_bound (ε/3) (by positivity)
  obtain ⟨N,hN,hnumerator⟩ := exists_numerator_bound (ε/3) (by positivity)
  let M := rightLineMajorant (2*a)
  have hM : 0 ≤ M := rightLineMajorant_nonneg _
  refine ⟨E*D*N*(M+1),by positivity,?_⟩
  intro q _ hq χ hχ s hs
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have he : (q : ℝ)^(ε/3-1)*(q : ℝ)^(2-a+ε/3)*(q : ℝ)^(ε/3) = (q : ℝ)^(1-a+ε) := by
    rw [← Real.rpow_add hq0,← Real.rpow_add hq0]
    congr 1
    ring
  have hden : ‖((1 : DirichletCharacter ℂ q).LFunction (s 0+s 3))⁻¹‖ ≤ M :=
    ReciprocalL.norm_inv_LFunction_le (by linarith) 1 (by simp only [Complex.add_re]; linarith [hs 0,hs 3])
  rw [regularized,div_eq_mul_inv,norm_mul,norm_mul,norm_mul,norm_inv,Complex.norm_natCast]
  calc
    _ ≤ (E*(q : ℝ)^(ε/3-1))*(D*(q : ℝ)^(2-a+ε/3))*
        (N*(q : ℝ)^(ε/3)*(1+‖s‖)^8)*M := by
      gcongr
      · exact htot q (NeZero.ne q)
      · exact hnatural q hq χ hχ s hs
      · exact hnumerator q s (fun i => ha.le.trans (hs i))
    _ = (E*D*N*M)*((q : ℝ)^(ε/3-1)*(q : ℝ)^(2-a+ε/3)*(q : ℝ)^(ε/3))*(1+‖s‖)^8 := by ring
    _ = (E*D*N*M)*(q : ℝ)^(1-a+ε)*(1+‖s‖)^8 := by rw [he]
    _ ≤ _ := by gcongr; linarith

end DirichletWeylBound.PrincipalConductorGrowth
