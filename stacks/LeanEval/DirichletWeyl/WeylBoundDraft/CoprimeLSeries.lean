module

public import LeanEval.DirichletWeyl.WeylBoundDraft.DualLRatio
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.CoprimeLSeries

open Complex

abbrev Pair := ℕ+ × ℕ+
abbrev CoprimePair := {p : Pair // p.1.val.Coprime p.2.val}

/-- Separate the gcd of two strictly positive integers. -/
def gcdForward (p : Pair) : ℕ+ × CoprimePair := by
  let d := Nat.gcd p.1.val p.2.val
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ p.1.property
  exact (⟨d,hd⟩,⟨(⟨p.1.val/d,Nat.div_pos (Nat.le_of_dvd p.1.property (Nat.gcd_dvd_left _ _)) hd⟩,
    ⟨p.2.val/d,Nat.div_pos (Nat.le_of_dvd p.2.property (Nat.gcd_dvd_right _ _)) hd⟩),
    Nat.coprime_div_gcd_div_gcd hd⟩)

def gcdBackward (p : ℕ+ × CoprimePair) : Pair := (p.1*p.2.val.1,p.1*p.2.val.2)

/-- Actual bijection, with no zero coordinates and unique coprime residual pair. -/
def gcdEquiv : Pair ≃ ℕ+ × CoprimePair where
  toFun := gcdForward
  invFun := gcdBackward
  left_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  right_inv p := by
    have hg : Nat.gcd (p.1.val*p.2.val.1.val) (p.1.val*p.2.val.2.val) = p.1.val := by
      rw [Nat.gcd_mul_left,p.2.property.gcd_eq_one,mul_one]
    apply Prod.ext
    · apply Subtype.ext
      exact hg
    · apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext
      · change (p.1.val*p.2.val.1.val)/Nat.gcd (p.1.val*p.2.val.1.val) (p.1.val*p.2.val.2.val) = _
        rw [hg]
        exact Nat.mul_div_cancel_left _ p.1.property
      · change (p.1.val*p.2.val.2.val)/Nat.gcd (p.1.val*p.2.val.1.val) (p.1.val*p.2.val.2.val) = _
        rw [hg]
        exact Nat.mul_div_cancel_left _ p.1.property

/-- Positive-index Dirichlet summand, with the usual complex power. -/
def factor {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ+) : ℂ :=
  ψ (n.val : ZMod q) * (n.val : ℂ)^(-s)

theorem factor_eq_term {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ+) :
    factor ψ s n = LSeries.term (fun n : ℕ => ψ (n : ZMod q)) s n.val := by
  rw [LSeries.term_of_ne_zero (show n.val ≠ 0 from n.property.ne'),factor,div_eq_mul_inv,Complex.cpow_neg]

theorem summable_norm_factor {q : ℕ} (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ+ => ‖factor ψ s n‖) := by
  have h := (LSeriesSummable_of_bounded_of_one_lt_re (f := fun n : ℕ => ψ (n : ZMod q))
    (m := 1) (fun n _ => ψ.norm_le_one _) hs).norm.subtype (fun n : ℕ => 0 < n)
  simp only [factor_eq_term]
  change Summable (fun n : {n : ℕ // 0 < n} => ‖LSeries.term (fun n : ℕ => ψ (n : ZMod q)) s n.val‖)
  exact h

theorem tsum_factor {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ+, factor ψ s n) = ψ.LFunction s := by
  simp only [factor_eq_term]
  rw [tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero _ _)]
  exact (ψ.LFunction_eq_LSeries hs).symm

theorem factor_mul {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : ℂ) (m n : ℕ+) :
    factor ψ s (m*n) = factor ψ s m * factor ψ s n := by
  simp only [factor,PNat.mul_coe,Nat.cast_mul,map_mul]
  have hc := Complex.mul_cpow_ofReal_nonneg (show 0 ≤ (m.val : ℝ) from Nat.cast_nonneg _)
    (show 0 ≤ (n.val : ℝ) from Nat.cast_nonneg _) (-s)
  simp only [Complex.ofReal_natCast] at hc
  rw [hc]
  ring

def pairTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) (p : Pair) : ℂ :=
  factor ψ s p.1 * factor ψ⁻¹ t p.2

def coprimeSeries {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) : ℂ :=
  ∑' p : CoprimePair, pairTerm ψ s t p.val

/-- Both ordinary and coprime pair series converge absolutely. -/
theorem summable_norm_pair {q : ℕ} (ψ : DirichletCharacter ℂ q) {s t : ℂ}
    (hs : 1 < s.re) (ht : 1 < t.re) : Summable (fun p : Pair => ‖pairTerm ψ s t p‖) :=
  (summable_norm_factor ψ hs).mul_norm (summable_norm_factor ψ⁻¹ ht)

theorem summable_norm_coprime {q : ℕ} (ψ : DirichletCharacter ℂ q) {s t : ℂ}
    (hs : 1 < s.re) (ht : 1 < t.re) :
    Summable (fun p : CoprimePair => ‖pairTerm ψ s t p.val‖) :=
  (summable_norm_pair ψ hs ht).subtype _

/-- The removed diagonal is the principal character, including its vanishing at ramified primes. -/
theorem diagonal_factor {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) (d : ℕ+) :
    factor ψ s d * factor ψ⁻¹ t d = factor (1 : DirichletCharacter ℂ q) (s+t) d := by
  have hd : (d.val : ℂ) ≠ 0 := by exact_mod_cast d.property.ne'
  simp only [factor]
  calc
    _ = (ψ (d.val : ZMod q) * ψ⁻¹ (d.val : ZMod q)) * ((d.val : ℂ)^(-s) * (d.val : ℂ)^(-t)) := by ring
    _ = _ := by rw [← MulChar.mul_apply,mul_inv_cancel,← Complex.cpow_add _ _ hd]; congr 2; ring

/-- Exact summand identity under the inverse gcd bijection. -/
theorem pairTerm_backward {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) (p : ℕ+ × CoprimePair) :
    pairTerm ψ s t (gcdBackward p) = factor (1 : DirichletCharacter ℂ q) (s+t) p.1 * pairTerm ψ s t p.2.val := by
  simp only [pairTerm,gcdBackward,factor_mul]
  rw [← diagonal_factor ψ s t p.1]
  ring

/-- Gcd reindexing produces the actual principal L factor. -/
theorem coprimeSeries_mul_denominator {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s t : ℂ} (hs : 1 < s.re) (ht : 1 < t.re) :
    coprimeSeries ψ s t * (1 : DirichletCharacter ℂ q).LFunction (s+t) =
      ψ.LFunction s * ψ⁻¹.LFunction t := by
  have hst : 1 < (s+t).re := by simp only [Complex.add_re]; linarith
  have hd := summable_norm_factor (1 : DirichletCharacter ℂ q) hst
  have hc := summable_norm_coprime ψ hs ht
  have hp := summable_norm_pair ψ hs ht
  have he := gcdEquiv.symm.tsum_eq (pairTerm ψ s t)
  change (∑' p : ℕ+ × CoprimePair, pairTerm ψ s t (gcdBackward p)) = _ at he
  simp only [pairTerm_backward] at he
  rw [← hd.of_norm.tsum_mul_tsum hc.of_norm (hd.mul_norm hc).of_norm,
    tsum_factor _ hst] at he
  have hf := (summable_norm_factor ψ hs).of_norm.tsum_mul_tsum
    (summable_norm_factor ψ⁻¹ ht).of_norm hp.of_norm
  rw [tsum_factor ψ hs,tsum_factor ψ⁻¹ ht] at hf
  exact (mul_comm _ _).trans (he.trans hf.symm)

/-- The coprime positive pair series equals the quotient of genuine continued L-functions. -/
theorem coprimeSeries_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s t : ℂ} (hs : 1 < s.re) (ht : 1 < t.re) :
    coprimeSeries ψ s t = ψ.LFunction s * ψ⁻¹.LFunction t /
      (1 : DirichletCharacter ℂ q).LFunction (s+t) := by
  have hst : 1 < (s+t).re := by simp only [Complex.add_re]; linarith
  have hn := (1 : DirichletCharacter ℂ q).LFunction_ne_zero_of_one_le_re
    (Or.inr (fun he => by rw [he] at hst; norm_num at hst)) hst.le
  exact (eq_div_iff hn).mpr (coprimeSeries_mul_denominator ψ hs ht)

abbrev NaturalIndex := Pair × Pair

/-- Swap coordinates to put the coprimality constraint in the first pair. -/
def pairReorder : NaturalIndex ≃ Pair × Pair where
  toFun p := ((p.1.1,p.2.2),(p.1.2,p.2.1))
  invFun p := ((p.1.1,p.2.1),(p.2.2,p.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Literal unramified four-positive-integer Dirichlet summand. -/
def naturalTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (n : NaturalIndex) : ℂ :=
  if n.1.1.val.Coprime n.2.2.val then
    (ψ (n.1.1.val : ZMod q) * ψ (n.1.2.val : ZMod q) * ψ (n.2.1.val : ZMod q) * ψ⁻¹ (n.2.2.val : ZMod q)) *
      ((n.1.1.val : ℂ)^(-s 0) * (n.1.2.val : ℂ)^(-s 1) *
        (n.2.1.val : ℂ)^(-s 2) * (n.2.2.val : ℂ)^(-s 3))
  else 0

def naturalSeries {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  ∑' n : NaturalIndex, naturalTerm ψ s n

def restrictedPairTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) (p : Pair) : ℂ :=
  if p.1.val.Coprime p.2.val then pairTerm ψ s t p else 0

theorem summable_norm_restrictedPairTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) {s t : ℂ}
    (hs : 1 < s.re) (ht : 1 < t.re) : Summable (fun p => ‖restrictedPairTerm ψ s t p‖) := by
  apply (summable_norm_pair ψ hs ht).of_nonneg_of_le (fun p => norm_nonneg _)
  intro p
  unfold restrictedPairTerm
  split_ifs <;> simp

theorem tsum_restrictedPairTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s t : ℂ) :
    (∑' p : Pair, restrictedPairTerm ψ s t p) = coprimeSeries ψ s t := by
  symm
  change (∑' p : ↑({p : Pair | p.1.val.Coprime p.2.val} : Set Pair), pairTerm ψ s t p.val) = _
  rw [tsum_subtype]
  apply tsum_congr
  intro p
  simp only [Set.indicator,Set.mem_ofPred_eq,restrictedPairTerm]
  split_ifs <;> rfl

/-- Exact rearrangement of all four powers and character factors. -/
theorem naturalTerm_reorder {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (p : Pair × Pair) :
    naturalTerm ψ s (pairReorder.symm p) =
      restrictedPairTerm ψ (s 0) (s 3) p.1 * (factor ψ (s 1) p.2.1 * factor ψ (s 2) p.2.2) := by
  change (if p.1.1.val.Coprime p.1.2.val then _ else 0) =
    (if p.1.1.val.Coprime p.1.2.val then pairTerm ψ (s 0) (s 3) p.1 else 0) * _
  split_ifs <;> simp only [pairTerm,factor,pairReorder,Equiv.symm_mk,Equiv.coe_fn_mk] <;> ring

/-- Absolute convergence holds for the actual four-variable series, before any interchange. -/
theorem summable_norm_naturalTerm {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {s : Fin 4 → ℂ} (hs : ∀ i, 1 < (s i).re) :
    Summable (fun n : NaturalIndex => ‖naturalTerm ψ s n‖) := by
  have h := (summable_norm_restrictedPairTerm ψ (hs 0) (hs 3)).mul_norm
    ((summable_norm_factor ψ (hs 1)).mul_norm (summable_norm_factor ψ (hs 2)))
  apply pairReorder.symm.summable_iff.mp
  change Summable (fun p : Pair × Pair => ‖naturalTerm ψ s (pairReorder.symm p)‖)
  simpa only [naturalTerm_reorder] using h

/-- Annals (5.16)'s unramified factor, with the principal-character denominator retained. -/
theorem naturalSeries_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s : Fin 4 → ℂ} (hs : ∀ i, 1 < (s i).re) :
    naturalSeries ψ s = DualLRatio.ratio ψ s := by
  have hr := summable_norm_restrictedPairTerm ψ (hs 0) (hs 3)
  have h1 := summable_norm_factor ψ (hs 1)
  have h2 := summable_norm_factor ψ (hs 2)
  have he := pairReorder.symm.tsum_eq (naturalTerm ψ s)
  simp only [naturalTerm_reorder] at he
  rw [← hr.of_norm.tsum_mul_tsum (h1.mul_norm h2).of_norm
    (hr.mul_norm (h1.mul_norm h2)).of_norm,
    ← h1.of_norm.tsum_mul_tsum h2.of_norm (h1.mul_norm h2).of_norm,
    tsum_restrictedPairTerm,coprimeSeries_eq ψ (hs 0) (hs 3),
    tsum_factor ψ (hs 1),tsum_factor ψ (hs 2)] at he
  change _ = naturalSeries ψ s at he
  rw [← he,DualLRatio.ratio,DualLProduct.product]
  ring

/-- Positive integers prime to the conductor, in natural-number coordinates. -/
abbrev GoodNatural (q : ℕ) := {n : ℕ // n ≠ 0 ∧ n.Coprime q}
abbrev GoodIndex (q : ℕ) := (GoodNatural q × GoodNatural q) × (GoodNatural q × GoodNatural q)

def goodMap {q : ℕ} (n : GoodIndex q) : NaturalIndex :=
  ((⟨n.1.1.val,n.1.1.property.1.bot_lt⟩,⟨n.1.2.val,n.1.2.property.1.bot_lt⟩),
    (⟨n.2.1.val,n.2.1.property.1.bot_lt⟩,⟨n.2.2.val,n.2.2.property.1.bot_lt⟩))

theorem goodMap_injective {q : ℕ} : Function.Injective (@goodMap q) := by
  intro a b h
  apply Prod.ext <;> apply Prod.ext <;> apply Subtype.ext
  · exact congrArg (fun n : NaturalIndex => n.1.1.val) h
  · exact congrArg (fun n : NaturalIndex => n.1.2.val) h
  · exact congrArg (fun n : NaturalIndex => n.2.1.val) h
  · exact congrArg (fun n : NaturalIndex => n.2.2.val) h

theorem coprime_of_character_ne_zero {q n : ℕ} (ψ : DirichletCharacter ℂ q)
    (h : ψ (n : ZMod q) ≠ 0) : n.Coprime q := by
  by_contra hn
  exact h (ψ.map_nonunit ((ZMod.isUnit_iff_coprime n q).not.mpr hn))

/-- Vanishing character factors restrict every supported tuple to conductor-coprime coordinates. -/
theorem support_naturalTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) :
    Function.support (naturalTerm ψ s) ⊆ Set.range (@goodMap q) := by
  intro n hn
  change naturalTerm ψ s n ≠ 0 at hn
  unfold naturalTerm at hn
  split_ifs at hn with hcop
  · have hc := (mul_ne_zero_iff.mp hn).1
    have ha := ((mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hc).1)).1)
    have hb := (mul_ne_zero_iff.mp ((mul_ne_zero_iff.mp hc).1)).2
    have h0 := (mul_ne_zero_iff.mp ha).1
    have h1 := (mul_ne_zero_iff.mp ha).2
    have h2 := hb
    have h3 := (mul_ne_zero_iff.mp hc).2
    exact ⟨((⟨n.1.1.val,n.1.1.property.ne',coprime_of_character_ne_zero ψ h0⟩,
      ⟨n.1.2.val,n.1.2.property.ne',coprime_of_character_ne_zero ψ h1⟩),
      (⟨n.2.1.val,n.2.1.property.ne',coprime_of_character_ne_zero ψ h2⟩,
      ⟨n.2.2.val,n.2.2.property.ne',coprime_of_character_ne_zero ψ⁻¹ h3⟩)),rfl⟩
  · exact (hn rfl).elim

/-- Literal restriction of the four-variable term to the good integers. -/
def goodTerm {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) (n : GoodIndex q) : ℂ :=
  naturalTerm ψ s (goodMap n)

def goodSeries {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) : ℂ :=
  ∑' n : GoodIndex q, goodTerm ψ s n

theorem goodSeries_eq_naturalSeries {q : ℕ} (ψ : DirichletCharacter ℂ q) (s : Fin 4 → ℂ) :
    goodSeries ψ s = naturalSeries ψ s :=
  goodMap_injective.tsum_eq (support_naturalTerm ψ s)

theorem summable_norm_goodTerm {q : ℕ} (ψ : DirichletCharacter ℂ q)
    {s : Fin 4 → ℂ} (hs : ∀ i, 1 < (s i).re) :
    Summable (fun n : GoodIndex q => ‖goodTerm ψ s n‖) :=
  (summable_norm_naturalTerm ψ hs).comp_injective goodMap_injective

/-- The same exact ratio on the four conductor-coprime positive-natural coordinates. -/
theorem goodSeries_eq {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    {s : Fin 4 → ℂ} (hs : ∀ i, 1 < (s i).re) : goodSeries ψ s = DualLRatio.ratio ψ s := by
  rw [goodSeries_eq_naturalSeries,naturalSeries_eq ψ hs]

end DirichletWeylBound.CoprimeLSeries
