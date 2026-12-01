module

public import LeanEval.DirichletWeyl.WeylBoundDraft.HeckeSquare
public import LeanEval.DirichletWeyl.WeylBoundDraft.EisensteinProductKernel
public import Mathlib.NumberTheory.LSeries.Convolution
public import Mathlib.NumberTheory.DirichletCharacter.Bounds

set_option maxSynthPendingDepth 3

@[expose] public section

noncomputable section

namespace DirichletWeylBound.EisensteinHecke

open Complex HeckeSquare

/-- The actual shifted character coefficient, with its complex natural-number power. -/
def shifted (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  χ (n : ZMod q) * (n : ℂ)^(-I*(t : ℂ))

/-- Genuine selected Eisenstein product coefficients. -/
def coefficient (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) : ℕ → ℂ :=
  LSeries.convolution (shifted q χ t) (shifted q χ⁻¹ (-t))

theorem coefficient_def (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    coefficient q χ t n = ∑ p ∈ n.divisorsAntidiagonal,
      χ (p.1 : ZMod q) * χ⁻¹ (p.2 : ZMod q) * (p.1 : ℂ)^(-I*(t : ℂ)) * (p.2 : ℂ)^(I*(t : ℂ)) := by
  rw [coefficient, LSeries.convolution_def]
  apply Finset.sum_congr rfl
  intro p _
  have he : -I * ((-t : ℝ) : ℂ) = I*(t : ℂ) := by push_cast; ring
  simp only [shifted, he]
  ring

@[simp] theorem coefficient_zero (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    coefficient q χ t 0 = 0 := LSeries.convolution_map_zero _ _

theorem shifted_mul (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (m n : ℕ) :
    shifted q χ t (m*n) = shifted q χ t m * shifted q χ t n := by
  simp only [shifted, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
  ring

theorem norm_shifted_le_one (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {n : ℕ} (hn : 0 < n) : ‖shifted q χ t n‖ ≤ 1 := by
  rw [shifted, norm_mul, Complex.norm_natCast_cpow_of_pos hn]
  simpa using χ.norm_le_one (n : ZMod q)

theorem norm_coefficient_le_divisors (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖coefficient q χ t n‖ ≤ n.divisors.card := by
  rw [coefficient, LSeries.convolution_def]
  calc
    _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖shifted q χ t p.1 * shifted q χ⁻¹ (-t) p.2‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [norm_mul]
      exact (mul_le_mul (norm_shifted_le_one q χ t
        (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal hp)))
        (norm_shifted_le_one q χ⁻¹ (-t)
          (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)))
        (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_one, card_factorPairs]

theorem norm_coefficient_le (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) :
    ‖coefficient q χ t n‖ ≤ n :=
  (norm_coefficient_le_divisors q χ t n).trans (by exact_mod_cast Nat.card_divisors_le_self n)

/-- Ordinary product-factorization indices. -/
abbrev ProductIndex (m n : ℕ) := m.divisorsAntidiagonal × n.divisorsAntidiagonal

/-- Common square-divisor indices in the generic convolution Hecke relation. -/
abbrev HeckeIndex (m n : ℕ) := Σ d : (Nat.gcd m n).divisors, (m*n/d.val^2).divisorsAntidiagonal

instance productIndex_fintype (m n : ℕ) : Fintype (ProductIndex m n) := inferInstance
instance heckeIndex_fintype (m n : ℕ) : Fintype (HeckeIndex m n) := inferInstance

/-- Removing a common divisor from two factors preserves the exact residual product. -/
theorem cross_product {a b c e d : ℕ} (hd : 0 < d) (ha : d ∣ a) (he : d ∣ e) :
    (a/d*c)*(b*(e/d)) = (a*b)*(c*e)/d^2 := by
  have h := reduced_product hd (ha.trans (dvd_mul_right a b)) (he.trans (dvd_mul_left e c))
  have h₁ : a*b/d = a/d*b := by simpa only [mul_comm] using Nat.mul_div_assoc b ha
  have h₂ : c*e/d = c*(e/d) := Nat.mul_div_assoc _ he
  rw [h₁,h₂] at h
  calc
    _ = (a/d*b)*(c*(e/d)) := by ring
    _ = _ := h

def forward {m n : ℕ} (p : ProductIndex m n) : HeckeIndex m n := by
  let a := p.1.val.1
  let b := p.1.val.2
  let c := p.2.val.1
  let e := p.2.val.2
  let d := Nat.gcd a e
  have hab := Nat.mem_divisorsAntidiagonal.mp p.1.property
  have hce := Nat.mem_divisorsAntidiagonal.mp p.2.property
  have ha : 0 < a := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p.1.property)
  have hb : 0 < b := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal p.1.property)
  have hc : 0 < c := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p.2.property)
  have he : 0 < e := Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal p.2.property)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left e ha
  have hda : d ∣ a := Nat.gcd_dvd_left a e
  have hde : d ∣ e := Nat.gcd_dvd_right a e
  have hdm : d ∣ m := by simpa only [a,b,hab.1] using hda.trans (dvd_mul_right a b)
  have hdn : d ∣ n := by simpa only [c,e,hce.1] using hde.trans (dvd_mul_left e c)
  have hxy : (a/d*c)*(b*(e/d)) = m*n/d^2 := by
    exact (cross_product hd hda hde).trans (congrArg (fun z => z/d^2) (congrArg₂ (·*·) hab.1 hce.1))
  refine ⟨⟨d,Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hdm hdn,(Nat.gcd_pos_of_pos_left n hab.2.bot_lt).ne'⟩⟩,
    ⟨(a/d*c,b*(e/d)),Nat.mem_divisorsAntidiagonal.mpr ⟨hxy,?_⟩⟩⟩
  exact hxy ▸ (mul_pos (mul_pos (Nat.div_pos (Nat.le_of_dvd ha hda) hd) hc)
    (mul_pos hb (Nat.div_pos (Nat.le_of_dvd he hde) hd))).ne'

/-- The second factor c is recovered by a gcd; this is the key uniqueness fact. -/
theorem recover_second {a c e : ℕ} (ha : 0 < a) :
    Nat.gcd (a/(Nat.gcd a e)*c) (c*e/(Nat.gcd a e)) = c := by
  have hd : 0 < Nat.gcd a e := Nat.gcd_pos_of_pos_left e ha
  rw [Nat.mul_div_assoc _ (Nat.gcd_dvd_right a e), mul_comm c,
    Nat.gcd_mul_right, (Nat.coprime_div_gcd_div_gcd hd).gcd_eq_one, one_mul]

/-- The coprime refinement of two positive product factorizations. -/
theorem rectangle_refinement {M N x y : ℕ} (hM : 0 < M) (hN : 0 < N)
    (hx : 0 < x) (hxy : x*y=M*N) :
    ∃ u v b c : ℕ, 0 < u ∧ 0 < v ∧ 0 < b ∧ 0 < c ∧ u.Coprime v ∧
      M=u*b ∧ N=c*v ∧ x=u*c ∧ y=b*v := by
  obtain ⟨c,u,v,hc,huv,hx',hN'⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left N hx)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hx'; omega)
  have hv : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hN'; omega)
  have hcross : u*y=M*v := by
    apply Nat.eq_of_mul_eq_mul_right hc
    calc
      _ = x*y := by rw [hx']; ring
      _ = M*N := hxy
      _ = _ := by rw [hN']; ring
  have huM : u ∣ M := huv.dvd_of_dvd_mul_right (hcross ▸ dvd_mul_right u y)
  obtain ⟨b,hb⟩ := huM
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; simp [h] at hb; omega)
  refine ⟨u,v,b,c,hu,hv,hb0,hc,huv,hb,?_,hx',?_⟩
  · simpa only [mul_comm] using hN'
  · apply Nat.eq_of_mul_eq_mul_left hu
    calc
      u*y=M*v := hcross
      _ = _ := by rw [hb]; ring

theorem forward_recover_c {m n : ℕ} (p : ProductIndex m n) :
    Nat.gcd (forward p).2.val.1 (n/(forward p).1.val) = p.2.val.1 := by
  have ha := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p.1.property)
  have hn := (Nat.mem_divisorsAntidiagonal.mp p.2.property).1
  change Nat.gcd (p.1.val.1/Nat.gcd p.1.val.1 p.2.val.2*p.2.val.1)
    (n/Nat.gcd p.1.val.1 p.2.val.2) = p.2.val.1
  exact (congrArg (fun z => Nat.gcd (p.1.val.1/Nat.gcd p.1.val.1 p.2.val.2*p.2.val.1)
    (z/Nat.gcd p.1.val.1 p.2.val.2)) hn).symm.trans (recover_second ha)

theorem forward_injective (m n : ℕ) : Function.Injective (@forward m n) := by
  intro p p' hh
  have hd := congrArg (fun x : HeckeIndex m n => x.1.val) hh
  have hx := congrArg (fun x : HeckeIndex m n => x.2.val.1) hh
  have hc : p.2.val.1 = p'.2.val.1 := by
    exact (forward_recover_c p).symm.trans
      ((congrArg₂ (fun x d : ℕ => Nat.gcd x (n/d)) hx hd).trans (forward_recover_c p'))
  have hc0 := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p'.2.property)
  change Nat.gcd p.1.val.1 p.2.val.2 = Nat.gcd p'.1.val.1 p'.2.val.2 at hd
  change p.1.val.1/Nat.gcd p.1.val.1 p.2.val.2*p.2.val.1 =
    p'.1.val.1/Nat.gcd p'.1.val.1 p'.2.val.2*p'.2.val.1 at hx
  rw [hc] at hx
  have hquot := Nat.eq_of_mul_eq_mul_right hc0 hx
  have ha : p.1.val.1 = p'.1.val.1 := by
    calc
      _ = Nat.gcd p.1.val.1 p.2.val.2 * (p.1.val.1/Nat.gcd p.1.val.1 p.2.val.2) :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
      _ = Nat.gcd p'.1.val.1 p'.2.val.2 * (p'.1.val.1/Nat.gcd p'.1.val.1 p'.2.val.2) :=
        congrArg₂ (·*·) hd hquot
      _ = _ := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : p.1.val.2 = p'.1.val.2 := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal p'.1.property))
    calc
      _ = p.1.val.1*p.1.val.2 := congrArg (fun a => a*p.1.val.2) ha.symm
      _ = m := (Nat.mem_divisorsAntidiagonal.mp p.1.property).1
      _ = _ := (Nat.mem_divisorsAntidiagonal.mp p'.1.property).1.symm
  have he : p.2.val.2 = p'.2.val.2 := by
    apply Nat.eq_of_mul_eq_mul_left hc0
    calc
      _ = p.2.val.1*p.2.val.2 := congrArg (fun c => c*p.2.val.2) hc.symm
      _ = n := (Nat.mem_divisorsAntidiagonal.mp p.2.property).1
      _ = _ := (Nat.mem_divisorsAntidiagonal.mp p'.2.property).1.symm
  exact Prod.ext (Subtype.ext (Prod.ext ha hb)) (Subtype.ext (Prod.ext hc he))

theorem forward_surjective {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Function.Surjective (@forward m n) := by
  rintro ⟨d,xy⟩
  have hd0 := Nat.pos_of_mem_divisors d.property
  have hd := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors d.property)
  have hM := Nat.div_pos (Nat.le_of_dvd hm hd.1) hd0
  have hN := Nat.div_pos (Nat.le_of_dvd hn hd.2) hd0
  have hx := Nat.pos_of_mem_divisors (Nat.fst_mem_divisors_of_mem_antidiagonal xy.property)
  have hxy : xy.val.1*xy.val.2 = (m/d.val)*(n/d.val) :=
    (Nat.mem_divisorsAntidiagonal.mp xy.property).1.trans (reduced_product hd0 hd.1 hd.2).symm
  obtain ⟨u,v,b,c,hu,hv,hb,hc,huv,hM',hN',hx',hy'⟩ := rectangle_refinement hM hN hx hxy
  have hab : (d.val*u)*b=m := by
    calc
      _=d.val*(m/d.val) := by rw [hM']; ring
      _=m := Nat.mul_div_cancel' hd.1
  have hce : c*(d.val*v)=n := by
    calc
      _=d.val*(n/d.val) := by rw [hN']; ring
      _=n := Nat.mul_div_cancel' hd.2
  let p : ProductIndex m n := (⟨(d.val*u,b),Nat.mem_divisorsAntidiagonal.mpr ⟨hab,hm.ne'⟩⟩,
    ⟨(c,d.val*v),Nat.mem_divisorsAntidiagonal.mpr ⟨hce,hn.ne'⟩⟩)
  refine ⟨p,?_⟩
  have hdf : Nat.gcd (d.val*u) (d.val*v) = d.val := by rw [Nat.gcd_mul_left,huv.gcd_eq_one,mul_one]
  have hfst : (forward p).1 = d := Subtype.ext hdf
  apply Sigma.ext hfst
  apply (Subtype.heq_iff_coe_eq (by intro z; rw [hfst])).mpr
  change ((d.val*u)/Nat.gcd (d.val*u) (d.val*v)*c,b*((d.val*v)/Nat.gcd (d.val*u) (d.val*v))) = xy.val
  rw [hdf,Nat.mul_div_cancel_left _ hd0,Nat.mul_div_cancel_left _ hd0]
  exact Prod.ext hx'.symm hy'.symm

/-- Exact gcd reindexing for two arbitrary positive factor-pair sets. -/
def convolutionEquiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) : ProductIndex m n ≃ HeckeIndex m n :=
  Equiv.ofBijective forward ⟨forward_injective m n,forward_surjective hm hn⟩

/-- The finite gcd bijection preserves the exact multiplicative weight. -/
theorem forward_weight (f g : ℕ → ℂ)
    (hf : ∀ a b, f (a*b)=f a*f b) (hg : ∀ a b, g (a*b)=g a*g b)
    {m n : ℕ} (p : ProductIndex m n) :
    (f p.1.val.1*g p.1.val.2)*(f p.2.val.1*g p.2.val.2) =
      f (forward p).1.val*g (forward p).1.val *
        (f (forward p).2.val.1*g (forward p).2.val.2) := by
  let d := Nat.gcd p.1.val.1 p.2.val.2
  have ha : d*(p.1.val.1/d)=p.1.val.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have he : d*(p.2.val.2/d)=p.2.val.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  change (f p.1.val.1*g p.1.val.2)*(f p.2.val.1*g p.2.val.2) =
    f d*g d*(f (p.1.val.1/d*p.2.val.1)*g (p.1.val.2*(p.2.val.2/d)))
  calc
    _ = (f (d*(p.1.val.1/d))*g p.1.val.2)*(f p.2.val.1*g (d*(p.2.val.2/d))) := by rw [ha,he]
    _ = _ := by simp only [hf,hg]; ring

/-- Generic exact Hecke identity for the convolution of two completely multiplicative sequences. -/
theorem convolution_hecke (f g : ℕ → ℂ)
    (hf : ∀ a b, f (a*b)=f a*f b) (hg : ∀ a b, g (a*b)=g a*g b)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LSeries.convolution f g m * LSeries.convolution f g n =
      ∑ d ∈ (Nat.gcd m n).divisors, (f d*g d)*LSeries.convolution f g (m*n/d^2) := by
  calc
    _ = ∑ p : ProductIndex m n, (f p.1.val.1*g p.1.val.2)*(f p.2.val.1*g p.2.val.2) := by
      simp only [LSeries.convolution_def]
      rw [Fintype.sum_prod_type,
        ← Finset.sum_coe_sort m.divisorsAntidiagonal (fun p => f p.1*g p.2),
        ← Finset.sum_coe_sort n.divisorsAntidiagonal (fun p => f p.1*g p.2), Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = ∑ x : HeckeIndex m n, f x.1.val*g x.1.val*(f x.2.val.1*g x.2.val.2) := by
      apply Fintype.sum_equiv (convolutionEquiv m n hm hn)
      intro p
      exact forward_weight f g hf hg p
    _ = _ := by
      rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Nat.gcd m n).divisors
        (fun d => (f d*g d)*LSeries.convolution f g (m*n/d^2))]
      apply Finset.sum_congr rfl
      intro d _
      simp only [LSeries.convolution_def]
      rw [← Finset.sum_coe_sort (m*n/d.val^2).divisorsAntidiagonal
        (fun p => f p.1*g p.2), Finset.mul_sum]

/-- The two actual shifted characters multiply to the principal character. -/
theorem shifted_inverse_product (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {d : ℕ} (hd : 0 < d) :
    shifted q χ t d * shifted q χ⁻¹ (-t) d = if d.Coprime q then 1 else 0 := by
  have he : -I*((-t : ℝ) : ℂ)=I*(t : ℂ) := by push_cast; ring
  have hp : (d : ℂ)^(-I*(t : ℂ))*(d : ℂ)^(I*(t : ℂ))=1 := by
    rw [← Complex.cpow_add _ _ (by exact_mod_cast hd.ne'), show -I*(t : ℂ)+I*(t : ℂ)=0 by ring,
      Complex.cpow_zero]
  calc
    _ = (χ (d : ZMod q)*χ⁻¹ (d : ZMod q)) *
        ((d : ℂ)^(-I*(t : ℂ))*(d : ℂ)^(I*(t : ℂ))) := by simp only [shifted,he]; ring
    _ = (1 : DirichletCharacter ℂ q) (d : ZMod q) := by rw [hp,mul_one,← MulChar.mul_apply,mul_inv_cancel]
    _ = _ := by
      by_cases h : d.Coprime q
      · rw [ite_eq_left h]
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime d q).mpr h)
      · rw [ite_eq_right h]
        exact MulChar.map_nonunit _ (fun hh => h ((ZMod.isUnit_iff_coprime d q).mp hh))

/-- The genuine arithmetic Eisenstein coefficients satisfy the exact twisted Hecke relation. -/
theorem hecke_relation (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    HeckeRelation q (coefficient q χ t) := by
  refine ⟨coefficient_zero q χ t,?_⟩
  intro m n hm hn
  rw [coefficient, convolution_hecke _ _ (shifted_mul q χ t) (shifted_mul q χ⁻¹ (-t)) hm hn]
  rw [commonDivisors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  rw [shifted_inverse_product q χ t (Nat.pos_of_mem_divisors hd)]
  split_ifs <;> simp only [one_mul,zero_mul]

/-- The shifted GL1 series converges absolutely in Re(s)>1. -/
theorem summable_shifted (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (shifted q χ t) s :=
  LSeriesSummable_of_bounded_of_one_lt_re
    (fun _n hn => norm_shifted_le_one q χ t (Nat.pos_of_ne_zero hn)) hs

/-- Convolution gives actual coefficient-series summability in the full half-plane Re(s)>1. -/
theorem summable_coefficient (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coefficient q χ t) s :=
  (summable_shifted q χ t hs).convolution (summable_shifted q χ⁻¹ (-t) hs)

/-- The shift is identified with Mathlib's actual continued Dirichlet L-function. -/
theorem LSeries_shifted (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) : LSeries (shifted q χ t) s = χ.LFunction (s+I*(t : ℂ)) := by
  rw [χ.LFunction_eq_LSeries (by simpa using hs)]
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [LSeries.term_def,hn]
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn,LSeries.term_of_ne_zero hn,shifted,
      div_eq_mul_inv,div_eq_mul_inv,← Complex.cpow_neg,← Complex.cpow_neg,mul_assoc,
      ← Complex.cpow_add _ _ hnC]
    congr 2
    ring

/-- The actual Eisenstein coefficient series equals the selected continued-L product. -/
theorem LSeries_coefficient (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (coefficient q χ t) s = EisensteinProductKernel.LProduct χ t s := by
  rw [coefficient,LSeries_convolution' (summable_shifted q χ t hs) (summable_shifted q χ⁻¹ (-t) hs),
    LSeries_shifted q χ t hs,LSeries_shifted q χ⁻¹ (-t) hs]
  simp only [EisensteinProductKernel.LProduct,ofReal_neg,mul_neg,sub_eq_add_neg]

/-- Zero is genuinely zero, so the literal quotient series agrees with LSeries.term. -/
theorem coefficient_term_eq (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (s : ℂ) (n : ℕ) :
    LSeries.term (coefficient q χ t) s n = coefficient q χ t n / (n : ℂ)^s := by
  by_cases hn : n=0
  · simp [LSeries.term_def,hn]
  · exact LSeries.term_of_ne_zero hn _ _

/-- Literal coefficient quotients are actually absolutely summable for Re(s)>1. -/
theorem summable_coefficient_quotient (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) : Summable (fun n : ℕ => coefficient q χ t n / (n : ℂ)^s) := by
  have h := summable_coefficient q χ t hs
  change Summable (fun n => LSeries.term (coefficient q χ t) s n) at h
  simpa only [coefficient_term_eq] using h

/-- The literal quotient series is the actual selected Eisenstein continued-L product. -/
theorem tsum_coefficient (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, coefficient q χ t n / (n : ℂ)^s) = EisensteinProductKernel.LProduct χ t s := by
  have h := LSeries_coefficient q χ t hs
  change (∑' n : ℕ, LSeries.term (coefficient q χ t) s n) = _ at h
  simpa only [coefficient_term_eq] using h

/-- The actual finite Eisenstein square coefficients, with no Hecke-relation hypothesis. -/
theorem square_coefficient (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) (N : ℕ) :
    (∑ p ∈ N.divisorsAntidiagonal, coefficient q χ t p.1 * coefficient q χ t p.2) =
      ∑ d ∈ squareDivisors q N, ((N/d^2).divisors.card : ℂ) * coefficient q χ t (N/d^2) :=
  HeckeSquare.coefficient_identity (hecke_relation q χ t) N

/-- A concrete polynomial bound for the HeckeSquare absolute-convergence interface. -/
theorem coefficient_growth (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    (n : ℕ) (_hn : 0 < n) : ‖coefficient q χ t n‖ ≤ 1*(n : ℝ)^(1 : ℝ) := by
  simpa only [Real.rpow_one,one_mul] using norm_coefficient_le q χ t n

/-- Actual joint square-series summability for the concrete Eisenstein coefficients. -/
theorem summable_square_pair (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 2 < s.re) :
    Summable (fun p : ℕ+ × ℕ+ => coefficient q χ t p.1.val * coefficient q χ t p.2.val /
      (((p.1.val*p.2.val : ℕ) : ℂ)^s)) :=
  HeckeSquare.summable_pairTerm (hecke_relation q χ t) (by norm_num : (0 : ℝ) ≤ 1)
    (coefficient_growth q χ t) (by linarith)

/-- Actual joint d,m,n summability for the concrete Eisenstein coefficients. -/
theorem summable_square_triple (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 2 < s.re) : Summable (HeckeSquare.tripleTerm q (coefficient q χ t) s) :=
  HeckeSquare.summable_tripleTerm (by norm_num : (0 : ℝ) ≤ 1)
    (coefficient_growth q χ t) (by linarith)

/-- The concrete absolutely convergent double/triple identity, with the Hecke premise discharged. -/
theorem square_series (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ)
    {s : ℂ} (hs : 2 < s.re) :
    (∑' a : ℕ+, ∑' b : ℕ+, coefficient q χ t a.val * coefficient q χ t b.val /
      (((a.val*b.val : ℕ) : ℂ)^s)) =
      ∑' d : {d : ℕ+ // d.val.Coprime q}, ∑' m : ℕ+, ∑' n : ℕ+,
        coefficient q χ t (m.val*n.val) / (((d.val.val^2*m.val*n.val : ℕ) : ℂ)^s) :=
  HeckeSquare.series_identity_iterated (hecke_relation q χ t) (by norm_num : (0 : ℝ) ≤ 1)
    (coefficient_growth q χ t) (by linarith)

end DirichletWeylBound.EisensteinHecke
