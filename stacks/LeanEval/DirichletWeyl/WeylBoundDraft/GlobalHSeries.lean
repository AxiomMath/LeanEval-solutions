module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DualAllPrimes
public import LeanEval.DirichletWeyl.WeylBoundDraft.CoprimeLSeries
public import Mathlib.Analysis.PSeries

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section
namespace DirichletWeylBound.GlobalHSeries

open Complex MeasureTheory Set Filter
open GlobalZAllPrimes CompleteCharacterSumH CompleteCharacterSumFourier CompleteCharacterSumCRT

abbrev Good (q : ℕ) := {n : ℕ // n ≠ 0 ∧ n.Coprime q}
abbrev Index := (ℕ+ × ℕ+) × (ℕ+ × ℕ+)
abbrev GoodIndex (q : ℕ) := (Good q × Good q) × (Good q × Good q)

variable {q : ℕ} [NeZero q]

/-- The canonical q-supported part of a positive integer. -/
def badPart (q : ℕ) (n : ℕ) : ℕ :=
  parameter (fun r : LocalZProduct.Factor q => n.factorization r.val)

omit [NeZero q] in
theorem badPart_supported (n : ℕ) : Supported q (badPart q n) := parameter_supported _

omit [NeZero q] in
theorem badPart_pos (n : ℕ) : 0 < badPart q n := parameter_pos _

theorem badPart_factorization (n p : ℕ) :
    (badPart q n).factorization p = if p ∈ q.primeFactors then n.factorization p else 0 := by
  split_ifs with hp
  · exact parameter_factorization _ ⟨p,hp⟩
  · exact supported_factorization_zero (badPart_supported n) hp

theorem badPart_dvd {n : ℕ} (hn : n ≠ 0) : badPart q n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (badPart_pos n).ne' hn).mp
  intro p
  rw [badPart_factorization]
  split_ifs <;> omega

/-- The complementary factor is the actual natural quotient. -/
def goodPart (q n : ℕ) : ℕ := n / badPart q n

theorem goodPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < goodPart q n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (badPart_dvd hn)) (badPart_pos n)

theorem bad_mul_good {n : ℕ} (hn : n ≠ 0) : badPart q n * goodPart q n = n :=
  Nat.mul_div_cancel' (badPart_dvd hn)

theorem goodPart_coprime {n : ℕ} (hn : n ≠ 0) : (goodPart q n).Coprime q := by
  apply Nat.coprime_of_dvd
  intro p hp hpn hpq
  have hmem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hpq,NeZero.ne q⟩
  have he : (goodPart q n).factorization p = 0 := by
    rw [goodPart,Nat.factorization_div (badPart_dvd hn),Finsupp.tsub_apply,badPart_factorization,ite_eq_left hmem,Nat.sub_self]
  have h := (hp.dvd_iff_one_le_factorization (goodPart_pos hn).ne').mp hpn
  omega

omit [NeZero q] in
theorem supported_coprime {a b : ℕ} (ha : Supported q a) (hb : b.Coprime q) : a.Coprime b := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpb (ha.2 p hp hpa) hb

theorem badPart_mul_good {a b : ℕ} (ha : Supported q a) (hb0 : b ≠ 0) (hb : b.Coprime q) :
    badPart q (a*b) = a := by
  apply Nat.factorization_inj (badPart_pos _).ne' ha.1
  ext p
  rw [badPart_factorization]
  split_ifs with hp
  · rw [Nat.factorization_mul ha.1 hb0,Finsupp.add_apply]
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hpq := Nat.dvd_of_mem_primeFactors hp
    have hbn : ¬p ∣ b := fun hpb => Nat.not_coprime_of_dvd_of_dvd hpprime.one_lt hpb hpq hb
    rw [Nat.factorization_eq_zero_of_not_dvd hbn,add_zero]
  · exact (supported_factorization_zero ha hp).symm

theorem goodPart_mul_good {a b : ℕ} (ha : Supported q a) (hb0 : b ≠ 0) (hb : b.Coprime q) :
    goodPart q (a*b) = b := by
  rw [goodPart,badPart_mul_good ha hb0 hb,Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero ha.1)]

/-- Canonical bijection underlying the four-variable decomposition in Annals5.10. -/
def splitEquiv (q : ℕ) [NeZero q] : ℕ+ ≃ ({n : ℕ // Supported q n} × Good q) where
  toFun n := ⟨⟨badPart q n,badPart_supported n⟩,
    ⟨goodPart q n,(goodPart_pos n.ne_zero).ne',goodPart_coprime n.ne_zero⟩⟩
  invFun p := ⟨p.1.val*p.2.val,mul_pos (Nat.pos_of_ne_zero p.1.property.1) (Nat.pos_of_ne_zero p.2.property.1)⟩
  left_inv n := Subtype.ext (bad_mul_good (q := q) n.ne_zero)
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact badPart_mul_good p.1.property p.2.property.1 p.2.property.2
    · exact goodPart_mul_good p.1.property p.2.property.1 p.2.property.2

omit [NeZero q] in
/-- The two gcd conditions separate because every cross supported/coprime factor is coprime. -/
theorem split_coprime_iff {a d b e : ℕ} (ha : Supported q a) (hd : Supported q d)
    (hb : b.Coprime q) (he : e.Coprime q) :
    (a*b).Coprime (d*e) ↔ a.Coprime d ∧ b.Coprime e := by
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,(supported_coprime hd hb).symm⟩,supported_coprime ha he,h.2⟩⟩

/-- The exact inverse-fourth-coordinate auxiliary character factor. -/
def goodCharacter (ψ : DirichletCharacter ℂ q) (v : GoodIndex q) : ℂ :=
  ψ (v.1.1.val : ZMod q) * ψ (v.1.2.val : ZMod q) * ψ (v.2.1.val : ZMod q) * ψ⁻¹ (v.2.2.val : ZMod q)

def goodUnit (v : GoodIndex q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime v.1.1.val v.1.1.property.2 * ZMod.unitOfCoprime v.1.2.val v.1.2.property.2 *
    ZMod.unitOfCoprime v.2.1.val v.2.1.property.2 * (ZMod.unitOfCoprime v.2.2.val v.2.2.property.2)⁻¹

omit [NeZero q] in
theorem character_goodUnit (ψ : DirichletCharacter ℂ q) (v : GoodIndex q) :
    ψ (goodUnit v : ZMod q) = goodCharacter ψ v := by
  simp only [goodUnit,Units.val_mul,map_mul,ZMod.coe_unitOfCoprime,goodCharacter]
  rw [map_units_inv, ZMod.coe_unitOfCoprime, MulChar.inv_apply_eq_inv' ψ]

/-- The genuine H coefficient splits by existing unit rescaling and exact Fourier inversion. -/
theorem H_split_fourier (χ : DirichletCharacter ℂ q) (a : NaturalIndex q) (v : GoodIndex q) :
    H χ (a.1.1.val*v.1.1.val) (a.1.2.val*v.1.2.val) (a.2.1.val*v.2.1.val) (a.2.2.val*v.2.2.val) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        Hhat ψ χ a.1.1.val a.1.2.val a.2.1.val a.2.2.val * goodCharacter ψ v := by
  have hs := H_rescale χ a.1.1.val a.1.2.val a.2.1.val a.2.2.val (a.2.2.val*v.2.2.val)
    (ZMod.unitOfCoprime v.1.1.val v.1.1.property.2) (ZMod.unitOfCoprime v.1.2.val v.1.2.property.2)
    (ZMod.unitOfCoprime v.2.1.val v.2.1.property.2) (ZMod.unitOfCoprime v.2.2.val v.2.2.property.2)
    (by simp only [Nat.cast_mul,ZMod.coe_unitOfCoprime])
  simp only [ZMod.coe_unitOfCoprime] at hs
  rw [hs]
  change H χ _ _ (_ * (goodUnit v : ZMod q)) _ = _
  rw [Hhat_inversion]
  simp only [character_goodUnit]

/-- Uniform elementary bound for the literal finite H double sum. -/
theorem norm_H_le (χ : DirichletCharacter ℂ q) (m1 m2 m3 : ZMod q) (r : ℕ) :
    ‖H χ m1 m2 m3 r‖ ≤ (q : ℝ)^2 := by
  unfold H
  calc
    _ ≤ ∑ u : ZMod q, ∑ t : ZMod q,
      ‖χ t * χ⁻¹ u * χ⁻¹ (-m2+(r : ZMod q)*t) * χ (-m1+(r : ZMod q)*u) *
        ZMod.stdAddChar (m3*(-m1*t-m2*u+(r : ZMod q)*u*t))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun _ _ => norm_sum_le _ _))
    _ ≤ ∑ _u : ZMod q, ∑ _t : ZMod q, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro t _
      simp only [norm_mul,AddChar.norm_apply,mul_one]
      have h1 := DirichletCharacter.norm_le_one χ t
      have h2 := DirichletCharacter.norm_le_one χ⁻¹ u
      have h3 := DirichletCharacter.norm_le_one χ⁻¹ (-m2+(r : ZMod q)*t)
      have h4 := DirichletCharacter.norm_le_one χ (-m1+(r : ZMod q)*u)
      calc
        ‖χ t‖ * ‖χ⁻¹ u‖ * ‖χ⁻¹ (-m2+(r : ZMod q)*t)‖ * ‖χ (-m1+(r : ZMod q)*u)‖ ≤ (1:ℝ)*1*1*1 := by gcongr
        _ = 1 := by norm_num
    _ = _ := by simp [ZMod.card,pow_two]

/-- Simultaneous split with the original order ((m1,m2),(m3,r)). -/
def indexEquiv : Index ≃ NaturalIndex q × GoodIndex q :=
  (Equiv.prodCongr (Equiv.prodCongr (splitEquiv q) (splitEquiv q))
    (Equiv.prodCongr (splitEquiv q) (splitEquiv q))).trans
      ((Equiv.prodCongr (Equiv.prodProdProdComm _ _ _ _) (Equiv.prodProdProdComm _ _ _ _)).trans
        (Equiv.prodProdProdComm _ _ _ _))

/-- The unramified positive coordinates, with proofs forgotten. -/
def goodMap (v : GoodIndex q) : Index := CoprimeLSeries.goodMap v

/-- The supported positive coordinates, with proofs forgotten. -/
def badMap (a : NaturalIndex q) : Index :=
  ((⟨a.1.1.val,Nat.pos_of_ne_zero a.1.1.property.1⟩,⟨a.1.2.val,Nat.pos_of_ne_zero a.1.2.property.1⟩),
    (⟨a.2.1.val,Nat.pos_of_ne_zero a.2.1.property.1⟩,⟨a.2.2.val,Nat.pos_of_ne_zero a.2.2.property.1⟩))

omit [NeZero q] in
theorem badMap_injective : Function.Injective (badMap (q := q)) := by
  intro a b h
  apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun v : Index => v.1.1.val) h
  · exact congrArg (fun v : Index => v.1.2.val) h
  · exact congrArg (fun v : Index => v.2.1.val) h
  · exact congrArg (fun v : Index => v.2.2.val) h

/-- Literal four-variable Dirichlet power weight. -/
def powerWeight (s : Fin 4 → ℂ) (v : Index) : ℂ :=
  (v.1.1.val : ℂ)^(-s 0) * (v.1.2.val : ℂ)^(-s 1) *
    (v.2.1.val : ℂ)^(-s 2) * (v.2.2.val : ℂ)^(-s 3)

def realWeight (s : Fin 4 → ℂ) (v : Index) : ℝ :=
  (v.1.1.val : ℝ)^(-(s 0).re) * (v.1.2.val : ℝ)^(-(s 1).re) *
    (v.2.1.val : ℝ)^(-(s 2).re) * (v.2.2.val : ℝ)^(-(s 3).re)

theorem norm_powerWeight (s : Fin 4 → ℂ) (v : Index) : ‖powerWeight s v‖ = realWeight s v := by
  have hn (n : ℕ+) (t : ℂ) : ‖(n.val : ℂ)^(-t)‖ = (n.val : ℝ)^(-t.re) := by
    simpa only [Complex.ofReal_natCast,Complex.neg_re] using
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < n.val by exact_mod_cast n.property) (-t)
  simp only [powerWeight,realWeight,norm_mul,hn]

theorem realWeight_nonneg (s : Fin 4 → ℂ) (v : Index) : 0 ≤ realWeight s v := by
  unfold realWeight
  positivity

theorem summable_realWeight (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) : Summable (realWeight s) := by
  have h (i : Fin 4) : Summable (fun n : ℕ+ => (n.val : ℝ)^(-(s i).re)) :=
    (Real.summable_nat_rpow.mpr (show -(s i).re < -1 by have := hs i; linarith)).subtype (fun n : ℕ => 0 < n)
  have hn (i : Fin 4) : 0 ≤ (fun n : ℕ+ => (n.val : ℝ)^(-(s i).re)) := fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h01 := (h 0).mul_of_nonneg (h 1) (hn 0) (hn 1)
  have h23 := (h 2).mul_of_nonneg (h 3) (hn 2) (hn 3)
  convert h01.mul_of_nonneg h23 (fun v => mul_nonneg (hn 0 v.1) (hn 1 v.2))
    (fun v => mul_nonneg (hn 2 v.1) (hn 3 v.2)) using 1
  funext v
  exact mul_assoc _ _ _

/-- Literal Annals(5.4) positive H-summand; its gcd condition is part of the definition. -/
def term (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (v : Index) : ℂ :=
  if v.1.1.val.Coprime v.2.2.val then
    H χ v.1.1.val v.1.2.val v.2.1.val v.2.2.val * powerWeight s v else 0

/-- The original H-series before supported/coprime factorization. -/
def Z (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ := ∑' v : Index, term χ s v

theorem norm_term_le (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (v : Index) :
    ‖term χ s v‖ ≤ (q : ℝ)^2 * realWeight s v := by
  unfold term
  split_ifs
  · rw [norm_mul,norm_powerWeight]
    exact mul_le_mul_of_nonneg_right (norm_H_le χ _ _ _ _) (realWeight_nonneg s v)
  · simpa only [norm_zero] using mul_nonneg (sq_nonneg (q : ℝ)) (realWeight_nonneg s v)

/-- Absolute convergence for every nonzero modulus and every character in Re(si)>1. -/
theorem summable_norm_term (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1 < (s i).re) : Summable (fun v => ‖term χ s v‖) := by
  apply ((summable_realWeight s hs).mul_left ((q:ℝ)^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
  exact norm_term_le χ s

/-- Elementary bound for Hhat, preserving the exact finite Fourier normalization. -/
theorem norm_Hhat_le (ψ χ : DirichletCharacter ℂ q) (m1 m2 m3 : ZMod q) (r : ℕ) :
    ‖Hhat ψ χ m1 m2 m3 r‖ ≤ (q : ℝ) * (q : ℝ)^2 := by
  unfold Hhat multiplicativeFourier
  calc
    _ ≤ ∑ v : ZMod q, ‖H χ m1 m2 (m3*v) r * ψ⁻¹ v‖ := norm_sum_le _ _
    _ ≤ ∑ _v : ZMod q, (q : ℝ)^2 := by
      apply Finset.sum_le_sum
      intro v _
      rw [norm_mul]
      calc
        _ ≤ (q:ℝ)^2 * 1 := mul_le_mul (norm_H_le χ _ _ _ _) (DirichletCharacter.norm_le_one ψ⁻¹ _) (norm_nonneg _) (sq_nonneg _)
        _ = _ := mul_one _
    _ = _ := by simp [ZMod.card]

/-- Crude absolute convergence of the supported series requires no primitive or cube-free premise. -/
theorem summable_norm_bad (ψ χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1 < (s i).re) : Summable (fun a => ‖naturalTerm ψ χ s a‖) := by
  have hb := (summable_realWeight s hs).comp_injective (badMap_injective (q := q))
  apply (hb.mul_left ((q:ℝ)*(q:ℝ)^2)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro a
  change ‖naturalTerm ψ χ s a‖ ≤ _ * realWeight s (badMap a)
  unfold naturalTerm
  split_ifs
  · change ‖Hhat ψ χ _ _ _ _ * powerWeight s (badMap a)‖ ≤ _
    rw [norm_mul,norm_powerWeight]
    exact mul_le_mul_of_nonneg_right (norm_Hhat_le ψ χ _ _ _ _) (realWeight_nonneg _ _)
  · simpa only [norm_zero] using mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (realWeight_nonneg s (badMap a))

omit [NeZero q] in
theorem goodTerm_eq (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (v : GoodIndex q) :
    CoprimeLSeries.goodTerm ψ s v =
      if v.1.1.val.Coprime v.2.2.val then goodCharacter ψ v * powerWeight s (goodMap v) else 0 := rfl

/-- Positive natural products have no complex-power branch ambiguity. -/
theorem powerWeight_mul (s : Fin 4 → ℂ) (x y : Index) :
    powerWeight s ((x.1.1*y.1.1,x.1.2*y.1.2),(x.2.1*y.2.1,x.2.2*y.2.2)) =
      powerWeight s x * powerWeight s y := by
  have hc (m n : ℕ) (t : ℂ) : ((m*n : ℕ) : ℂ)^t = (m : ℂ)^t*(n : ℂ)^t := by
    simpa only [Complex.ofReal_natCast,← Nat.cast_mul] using
      Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n) t
  simp only [powerWeight,PNat.mul_coe,hc]
  ring

/-- Exact separation of all four Archimedean Dirichlet powers under the canonical bijection. -/
theorem powerWeight_split (s : Fin 4 → ℂ) (a : NaturalIndex q) (v : GoodIndex q) :
    powerWeight s (indexEquiv.symm (a,v)) = powerWeight s (badMap a) * powerWeight s (goodMap v) :=
  powerWeight_mul s (badMap a) (goodMap v)

/-- Actual term factorization, including both coprimality restrictions. -/
theorem term_split (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (a : NaturalIndex q) (v : GoodIndex q) :
    term χ s (indexEquiv.symm (a,v)) = (q.totient : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q, naturalTerm ψ χ s a * CoprimeLSeries.goodTerm ψ s v := by
  classical
  change (if (a.1.1.val*v.1.1.val).Coprime (a.2.2.val*v.2.2.val) then
    H χ ((a.1.1.val*v.1.1.val : ℕ) : ZMod q) ((a.1.2.val*v.1.2.val : ℕ) : ZMod q)
      ((a.2.1.val*v.2.1.val : ℕ) : ZMod q) (a.2.2.val*v.2.2.val) *
      powerWeight s (indexEquiv.symm (a,v)) else 0) = _
  simp only [split_coprime_iff a.1.1.property a.2.2.property v.1.1.property.2 v.2.2.property.2]
  simp only [Nat.cast_mul,powerWeight_split,H_split_fourier,goodTerm_eq]
  by_cases ha : a.1.1.val.Coprime a.2.2.val <;> by_cases hv : v.1.1.val.Coprime v.2.2.val
  · simp only [naturalTerm]
    simp only [ite_eq_left ha,ite_eq_left hv,ite_eq_left (And.intro ha hv)]
    rw [mul_assoc,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro ψ _
    change (Hhat ψ χ _ _ _ _ * goodCharacter ψ v) *
      (powerWeight s (badMap a)*powerWeight s (goodMap v)) =
        (Hhat ψ χ a.1.1.val a.1.2.val a.2.1.val a.2.2.val * powerWeight s (badMap a)) *
          (goodCharacter ψ v * powerWeight s (goodMap v))
    ring
  · simp [hv,naturalTerm]
  · simp [ha,naturalTerm]
  · simp [ha,hv,naturalTerm]

/-- Annals(5.16), with the original H-series and genuine continued L-functions identified. -/
theorem Z_eq (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) :
    Z χ s = (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
      naturalSeries ψ χ s * DualLRatio.ratio ψ s := by
  classical
  have hm (ψ : DirichletCharacter ℂ q) : Summable
      (fun p : NaturalIndex q × GoodIndex q => naturalTerm ψ χ s p.1 * CoprimeLSeries.goodTerm ψ s p.2) :=
    summable_mul_of_summable_norm (summable_norm_bad ψ χ s hs) (CoprimeLSeries.summable_norm_goodTerm ψ hs)
  rw [Z, ← (indexEquiv (q := q)).symm.tsum_eq (term χ s)]
  have ht (p : NaturalIndex q × GoodIndex q) : term χ s (indexEquiv.symm p) =
      (q.totient : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        naturalTerm ψ χ s p.1 * CoprimeLSeries.goodTerm ψ s p.2 := term_split χ s p.1 p.2
  simp only [ht,tsum_mul_left]
  rw [Summable.tsum_finsetSum (fun ψ _ => hm ψ)]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  rw [← tsum_mul_tsum_of_summable_norm (summable_norm_bad ψ χ s hs) (CoprimeLSeries.summable_norm_goodTerm ψ hs)]
  change naturalSeries ψ χ s * CoprimeLSeries.goodSeries ψ s = _
  rw [CoprimeLSeries.goodSeries_eq ψ hs]

/-- The previously continued finite expression is the genuine original H-series on its convergence domain. -/
theorem Z_eq_expression (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (hs : ∀ i, 1 < (s i).re) :
    Z χ s = DualAllPrimes.expression χ s := Z_eq χ s hs

/-- Actual principal/nonprincipal splitting of the original H-series. -/
theorem Z_eq_principal_add_nonprincipal (χ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ)
    (hs : ∀ i, 1 < (s i).re) :
    Z χ s = DualAllPrimes.principal χ s + DualAllPrimes.nonprincipal χ s := by
  rw [Z_eq_expression χ s hs,DualAllPrimes.expression_eq]

end DirichletWeylBound.GlobalHSeries
