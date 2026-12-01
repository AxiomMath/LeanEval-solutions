module

public import LeanEval.DirichletWeyl.WeylBoundDraft.GlobalHSeries
public import LeanEval.DirichletWeyl.WeylBoundDraft.CompleteCharacterSumCRT

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.SignedHSeries

open Complex MeasureTheory GlobalHSeries GlobalZAllPrimes
open CompleteCharacterSumH CompleteCharacterSumFourier CompleteCharacterSumCRT

variable {q : ℕ} [NeZero q]

/-- Exact unit twist; signs are carried by units, not by complex powers of negative numbers. -/
def term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) (v : Index) : ℂ :=
  if v.1.1.val.Coprime v.2.2.val then
    H χ v.1.1.val v.1.2.val ((v.2.1.val : ZMod q)*(w : ZMod q)) v.2.2.val * powerWeight s v else 0

def Z (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) : ℂ := ∑' v, term χ w s v

def expression (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) : ℂ :=
  (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
    ψ (w : ZMod q) * naturalSeries ψ χ s * DualLRatio.ratio ψ s

/-- All three signs combine into their product, without primitivity assumptions. -/
theorem H_units (χ : DirichletCharacter ℂ q) (m₁ m₂ m₃ : ZMod q) (r : ℕ)
    (a b c : (ZMod q)ˣ) :
    H χ (m₁*(a : ZMod q)) (m₂*(b : ZMod q)) (m₃*(c : ZMod q)) r =
      H χ m₁ m₂ (m₃*(↑(a*b*c) : ZMod q)) r := by
  simpa only [inv_one,mul_one,Units.val_one] using
    H_rescale χ m₁ m₂ m₃ r r a b c 1 (by simp)

theorem norm_term_le (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ) (v : Index) :
    ‖term χ w s v‖ ≤ (q : ℝ)^2 * realWeight s v := by
  unfold term
  split_ifs
  · rw [norm_mul,norm_powerWeight]
    exact mul_le_mul_of_nonneg_right (norm_H_le χ _ _ _ _) (realWeight_nonneg s v)
  · simpa only [norm_zero] using mul_nonneg (sq_nonneg (q:ℝ)) (realWeight_nonneg s v)

theorem summable_norm_term (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) : Summable (fun v => ‖term χ w s v‖) :=
  ((summable_realWeight s hs).mul_left ((q:ℝ)^2)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (norm_term_le χ w s)

/-- Fourier coefficient factorization retains the exact sign character. -/
theorem H_split (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (a : NaturalIndex q) (v : GoodIndex q) :
    H χ (a.1.1.val*v.1.1.val) (a.1.2.val*v.1.2.val)
      ((a.2.1.val*v.2.1.val)*(w : ZMod q)) (a.2.2.val*v.2.2.val) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        ψ (w : ZMod q)*Hhat ψ χ a.1.1.val a.1.2.val a.2.1.val a.2.2.val * goodCharacter ψ v := by
  have hs := H_rescale χ a.1.1.val a.1.2.val a.2.1.val a.2.2.val (a.2.2.val*v.2.2.val)
    (ZMod.unitOfCoprime v.1.1.val v.1.1.property.2) (ZMod.unitOfCoprime v.1.2.val v.1.2.property.2)
    (ZMod.unitOfCoprime v.2.1.val v.2.1.property.2*w) (ZMod.unitOfCoprime v.2.2.val v.2.2.property.2)
    (by simp only [Nat.cast_mul,ZMod.coe_unitOfCoprime])
  have hu : ZMod.unitOfCoprime v.1.1.val v.1.1.property.2 * ZMod.unitOfCoprime v.1.2.val v.1.2.property.2 *
      (ZMod.unitOfCoprime v.2.1.val v.2.1.property.2*w) * (ZMod.unitOfCoprime v.2.2.val v.2.2.property.2)⁻¹ = goodUnit v*w := by
    dsimp [goodUnit]; ac_rfl
  simp only [Units.val_mul,ZMod.coe_unitOfCoprime] at hs
  rw [mul_assoc] 
  rw [hs]
  have hi := Hhat_inversion χ (a.1.1.val : ZMod q) (a.1.2.val : ZMod q) (a.2.1.val : ZMod q) a.2.2.val (goodUnit v*w)
  rw [← hu] at hi
  simp only [Units.val_mul,ZMod.coe_unitOfCoprime] at hi
  rw [hi]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  have hh : ψ ((v.1.1.val : ZMod q)*(v.1.2.val : ZMod q)*((v.2.1.val : ZMod q)*(w : ZMod q))*↑((ZMod.unitOfCoprime v.2.2.val v.2.2.property.2)⁻¹)) = goodCharacter ψ v * ψ (w : ZMod q) := by
    simpa only [← hu,Units.val_mul,ZMod.coe_unitOfCoprime] using
      (show ψ (↑(goodUnit v*w) : ZMod q) = goodCharacter ψ v * ψ (w : ZMod q) by rw [Units.val_mul,map_mul,character_goodUnit])
  rw [hh]; ring

/-- Actual four-variable coefficient identity, including both coprimality conditions. -/
theorem term_split (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ) (s : Fin 4 → ℂ)
    (a : NaturalIndex q) (v : GoodIndex q) :
    term χ w s (indexEquiv.symm (a,v)) = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, ψ (w : ZMod q)*naturalTerm ψ χ s a*CoprimeLSeries.goodTerm ψ s v := by
  classical
  change (if (a.1.1.val*v.1.1.val).Coprime (a.2.2.val*v.2.2.val) then
    H χ ((a.1.1.val*v.1.1.val : ℕ) : ZMod q) ((a.1.2.val*v.1.2.val : ℕ) : ZMod q)
      (((a.2.1.val*v.2.1.val : ℕ) : ZMod q)*(w : ZMod q)) (a.2.2.val*v.2.2.val) *
      powerWeight s (indexEquiv.symm (a,v)) else 0) = _
  simp only [split_coprime_iff a.1.1.property a.2.2.property v.1.1.property.2 v.2.2.property.2]
  simp only [Nat.cast_mul,powerWeight_split,H_split,goodTerm_eq]
  by_cases ha : a.1.1.val.Coprime a.2.2.val <;> by_cases hv : v.1.1.val.Coprime v.2.2.val
  · simp only [naturalTerm,ite_eq_left ha,ite_eq_left hv,ite_eq_left (And.intro ha hv)]
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro ψ _
    change _ = ψ (w : ZMod q)*(Hhat ψ χ _ _ _ _*powerWeight s (badMap a)) *
      (goodCharacter ψ v*powerWeight s (goodMap v))
    ring
  · simp [hv,naturalTerm]
  · simp [ha,naturalTerm]
  · simp [ha,hv,naturalTerm]

/-- Literal signed-unit H Dirichlet series equals the continued finite character expression. -/
theorem Z_eq_expression (χ : DirichletCharacter ℂ q) (w : (ZMod q)ˣ)
    (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) : Z χ w s = expression χ w s := by
  classical
  have hm (ψ : DirichletCharacter ℂ q) : Summable
      (fun p : NaturalIndex q × GoodIndex q => ψ (w : ZMod q)*naturalTerm ψ χ s p.1*CoprimeLSeries.goodTerm ψ s p.2) := by
    simpa only [mul_assoc] using
      (summable_mul_of_summable_norm (summable_norm_bad ψ χ s hs) (CoprimeLSeries.summable_norm_goodTerm ψ hs)).mul_left (ψ (w : ZMod q))
  rw [Z,← (indexEquiv (q := q)).symm.tsum_eq (term χ w s)]
  have ht (p : NaturalIndex q × GoodIndex q) : term χ w s (indexEquiv.symm p) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        ψ (w : ZMod q)*naturalTerm ψ χ s p.1*CoprimeLSeries.goodTerm ψ s p.2 := term_split χ w s p.1 p.2
  simp only [ht,tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun ψ _ => hm ψ)]
  unfold expression
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  simp_rw [mul_assoc]
  rw [tsum_mul_left,← tsum_mul_tsum_of_summable_norm (summable_norm_bad ψ χ s hs) (CoprimeLSeries.summable_norm_goodTerm ψ hs)]
  change ψ (w : ZMod q)*(naturalSeries ψ χ s*CoprimeLSeries.goodSeries ψ s) = _
  rw [CoprimeLSeries.goodSeries_eq ψ hs]

theorem Z_one (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : Z χ 1 s = GlobalHSeries.Z χ s := by
  simp only [Z,term,Units.val_one,mul_one,GlobalHSeries.Z,GlobalHSeries.term]

end DirichletWeylBound.SignedHSeries
