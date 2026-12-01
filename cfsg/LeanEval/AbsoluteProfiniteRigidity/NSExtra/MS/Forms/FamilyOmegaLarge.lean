module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmegaBasic
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilyOmegaLargeAux
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.FamilySpLargeAux
public import CFSG.ClassicalInvolution.Orders.Orthogonal
public import CFSG.Timmesfeld.Orders.ClassicalOmega

/-!
# Forms families: `PΩ` is large (`LargeSimple`), odd / plus / minus models

`BLUEPRINT-MSForms.md` §4.  `card_gt`: `|PΩ| > |K|^(2 dim)`; `minIndex_gt`: proper subgroups have index `> dim`.

Proof: from the corpus order formulas (`ordBC`, `ordD`, `ordTwistedD` in odd characteristic,
`card_statedProj_statedOmega_quad{Plus,Minus}` in characteristic `2`; Artin / Steinberg orders of
the orthogonal groups, cf. Kleidman–Liebeck, ch. 2) we get `|PΩ| ≥ q^e / 4`, which
beats both `q^(2 dim)` and `dim!`; a proper subgroup of index `k ≤ dim` would embed the simple group
in `S_k` (`card_le_factorial_index`).  Nonabelian: a prime `p ∣ |PΩ|`, `p < |PΩ|`.
Results: `statedOmegaOdd_largeSimple`, `statedOmegaPlus_largeSimple`, `statedOmegaMinus_largeSimple`.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms

open Matrix CFSG.Open NikolovSegal.KeyThm.T1.ClassNum CFSG.ClassicalInvolution

/-- Arithmetic criterion for `LargeSimple Ŝ` (`d = |ι|`): `StatedProj Ŝ` is simple, its order is divisible by a prime `p ≤ |K|` (so it is nonabelian) and exceeds both `d!` and `|K| ^ (2 d)`.  A proper subgroup of index `≤ d` would embed it in `S_d`, which is impossible. -/
theorem omegaLarge_of_card {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] [Fintype K]
    (Ŝ : Subgroup (GL ι K)) (hs : IsSimpleGroup (StatedProj Ŝ)) (d : ℕ)
    (hd : Fintype.card ι = d) (p : ℕ) (hp : p.Prime) (hpq : p ≤ Fintype.card K)
    (hd0 : 0 < d) (hpd : p ∣ Nat.card (StatedProj Ŝ))
    (hfac : d.factorial < Nat.card (StatedProj Ŝ))
    (hbig : Fintype.card K ^ (2 * d) < Nat.card (StatedProj Ŝ)) : LargeSimple Ŝ := by
  subst hd
  refine ⟨hs, ?_, fun H hH => ?_, hbig⟩
  · refine simple_not_comm_of_dvd hp hpd (lt_of_le_of_lt hpq (lt_of_le_of_lt ?_ hbig))
    exact Nat.le_self_pow (by omega) _
  · by_contra hle
    push Not at hle
    have h1 := card_le_factorial_index H hH
    have h2 := Nat.factorial_le hle
    omega

/-- Arithmetic: if `N = X / g` with `g ∣ 4`, `p ≠ 2` prime dividing `X`, and `4 (T+1) ≤ X`, then `p ∣ N` and `T < N`. -/
theorem omegaLarge_facts_div {N X g p T : ℕ} (hN : N = X / g) (hgX : g ∣ X) (hg4 : g ∣ 4)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpX : p ∣ X) (hT : 4 * (T + 1) ≤ X) : p ∣ N ∧ T < N := by
  have hNg : N * g = X := by rw [hN]; exact Nat.div_mul_cancel hgX
  have hg4' : g ≤ 4 := Nat.le_of_dvd (by norm_num) hg4
  refine ⟨?_, ?_⟩
  · have hcop4 : Nat.Coprime p 4 := by
      have := Nat.Coprime.pow_right 2 ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
      simpa using this
    have hcop : Nat.Coprime p g := Nat.Coprime.coprime_dvd_right hg4 hcop4
    exact hcop.dvd_of_dvd_mul_right (hNg ▸ hpX)
  · by_contra h
    push Not at h
    nlinarith

/-- Arithmetic: if `N = X` is even and `4 (T+1) ≤ X`, then `2 ∣ N` and `T < N`. -/
theorem omegaLarge_facts_eq {N X T : ℕ} (hN : N = X) (hpX : 2 ∣ X) (hT : 4 * (T + 1) ≤ X) :
    2 ∣ N ∧ T < N := ⟨hN ▸ hpX, by omega⟩

/-- Cast of the order numerator of `Ω⁺_{2n}(q)` from `ℕ` to `ℤ`. -/
theorem omegaLarge_cast_plus (q n : ℕ) (hq : 1 ≤ q) :
    ((q ^ (n * (n - 1)) * (q ^ n - 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1) : ℕ) : ℤ) =
      (q : ℤ) ^ (n * (n - 1)) * ((q : ℤ) ^ n - 1) *
        ∏ i ∈ Finset.Icc 1 (n - 1), ((q : ℤ) ^ (2 * i) - 1) := by
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Nat.one_le_pow _ _ hq),
    Nat.cast_pow, Nat.cast_one, cast_prod_pow_sub_one' hq]

/-- Cast of the order numerator of `Ω⁻_{2n}(q)` from `ℕ` to `ℤ`. -/
theorem omegaLarge_cast_minus (q n : ℕ) (hq : 1 ≤ q) :
    ((q ^ (n * (n - 1)) * (q ^ n + 1) * ∏ i ∈ Finset.Icc 1 (n - 1), (q ^ (2 * i) - 1) : ℕ) : ℤ) =
      (q : ℤ) ^ (n * (n - 1)) * ((q : ℤ) ^ n + 1) *
        ∏ i ∈ Finset.Icc 1 (n - 1), ((q : ℤ) ^ (2 * i) - 1) := by
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
    cast_prod_pow_sub_one' hq]

/-- Characteristic data of a finite field. -/
theorem omegaLarge_char (K : Type) [Field K] [Fintype K] :
    ∃ (p f : ℕ), p.Prime ∧ CharP K p ∧ 1 ≤ f ∧ Fintype.card K = p ^ f := by
  obtain ⟨f, hp, hf⟩ := FiniteField.card K (ringChar K)
  exact ⟨ringChar K, f, hp, ringChar.charP K, f.pos, hf⟩

variable (n : ℕ) (K : Type) [Field K] [Fintype K]

/-- Numerical core for `Ω^±_{2n}(q)`, `q = p^f`: the order is `X` (`p = 2`) or `X / g`. -/
theorem omegaPM_facts (p f n : ℕ) (hp : p.Prime) (hf : 1 ≤ f) (hn : 4 ≤ n) (t g N : ℕ)
    (ht : (p ^ f) ^ (n - 1) ≤ t) (hgt : g ∣ t) (hg4 : g ∣ 4)
    (hN : (p ≠ 2 → N = ((p ^ f) ^ (n * (n - 1)) * t *
        (∏ i ∈ Finset.Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1))) / g) ∧
      (p = 2 → N = (p ^ f) ^ (n * (n - 1)) * t *
        (∏ i ∈ Finset.Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1)))) :
    p ∣ N ∧ (2 * n).factorial < N ∧ (p ^ f) ^ (2 * (2 * n)) < N := by
  have hq2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hXle := omegaPM_num_le (p ^ f) hq2 n (by omega) t ht
  obtain ⟨h1, h2⟩ := pm_target_le (p ^ f) n hq2 hn
  have e : 2 * (2 * n) = 4 * n := by ring
  rw [e]
  have hpq : p ∣ (p ^ f) ^ (n * (n - 1)) :=
    dvd_pow (dvd_pow_self p (by omega)) (by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      omega)
  have hpX : p ∣ (p ^ f) ^ (n * (n - 1)) * t *
      (∏ i ∈ Finset.Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1)) :=
    (hpq.mul_right t).mul_right _
  by_cases hp2 : p = 2
  · subst hp2
    have hNX := hN.2 rfl
    have a1 := omegaLarge_facts_eq hNX (by simpa using hpX) (h1.trans hXle)
    have a2 := omegaLarge_facts_eq hNX (by simpa using hpX) (h2.trans hXle)
    exact ⟨a1.1, a2.2, a1.2⟩
  · have hNX := hN.1 hp2
    have hgX : g ∣ (p ^ f) ^ (n * (n - 1)) * t *
        (∏ i ∈ Finset.Icc 1 (n - 1), ((p ^ f) ^ (2 * i) - 1)) :=
      ((hgt.mul_left _).mul_right _)
    have a1 := omegaLarge_facts_div hNX hgX hg4 hp hp2 hpX (h1.trans hXle)
    have a2 := omegaLarge_facts_div hNX hgX hg4 hp hp2 hpX (h2.trans hXle)
    exact ⟨a1.1, a2.2, a1.2⟩

/-- `Ω_{2n+1}(K)` (`n ≥ 3`, odd characteristic, simple projective image) is `LargeSimple`. -/
theorem statedOmegaOdd_largeSimple (hn : 3 ≤ n) (h2 : (2 : K) ≠ 0)
    (hsimple : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadOdd n K)))) :
    LargeSimple (StatedOmega (StatedQuadOdd n K)) := by
  classical
  obtain ⟨p, f, hp, hchar, hf, hq⟩ := omegaLarge_char K
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply h2
    exact_mod_cast CharP.cast_eq_zero K 2
  have hK : Nat.card K = p ^ f := by rw [Nat.card_eq_fintype_card]; exact hq
  have hN := card_statedProj_statedOmega_quadOdd_eq_ordBC hp hp2 hK hn
  have hq2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨h1, h2'⟩ := odd_target_le (p ^ f) n hq2 hn
  have hXle := omegaOdd_num_le (p ^ f) hq2 n
  unfold ordBC at hN
  have hgX : Nat.gcd 2 (p ^ f - 1) ∣ (p ^ f) ^ (n * n) *
      (∏ i ∈ Finset.Icc 1 n, ((p ^ f) ^ (2 * i) - 1)) := by
    refine Dvd.dvd.mul_left ?_ _
    have hmem : 1 ∈ Finset.Icc 1 n := by simp; omega
    refine (Nat.gcd_dvd_right _ _).trans ((?_ : p ^ f - 1 ∣ (p ^ f) ^ (2 * 1) - 1).trans
      (Finset.dvd_prod_of_mem (fun i => (p ^ f) ^ (2 * i) - 1) hmem))
    obtain ⟨m, hm⟩ : ∃ m, p ^ f = m + 1 := ⟨p ^ f - 1, by omega⟩
    rw [hm]
    exact ⟨m + 2, by simp only [Nat.add_sub_cancel]; ring_nf; omega⟩
  have hg4 : Nat.gcd 2 (p ^ f - 1) ∣ 4 := (Nat.gcd_dvd_left _ _).trans (by norm_num)
  have hpX : p ∣ (p ^ f) ^ (n * n) * (∏ i ∈ Finset.Icc 1 n, ((p ^ f) ^ (2 * i) - 1)) :=
    Dvd.dvd.mul_right (dvd_pow (dvd_pow_self p (by omega)) (by positivity)) _
  have a1 := omegaLarge_facts_div hN hgX hg4 hp hp2 hpX (h1.trans hXle)
  have a2 := omegaLarge_facts_div hN hgX hg4 hp hp2 hpX (h2'.trans hXle)
  refine omegaLarge_of_card _ hsimple (2 * n + 1) (by simp; omega) p hp ?_ (by omega) a1.1 a2.2
    (by rw [hq]; exact a1.2)
  rw [hq]; exact Nat.le_self_pow (by omega) p

/-- `Ω⁺_{2n}(K)` (`n ≥ 5`, simple projective image) is `LargeSimple`. -/
theorem statedOmegaPlus_largeSimple (hn : 5 ≤ n)
    (hsimple : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadPlus n K)))) :
    LargeSimple (StatedOmega (StatedQuadPlus n K)) := by
  classical
  obtain ⟨p, f, hp, hchar, hf, hq⟩ := omegaLarge_char K
  have hK : Nat.card K = p ^ f := by rw [Nat.card_eq_fintype_card]; exact hq
  have hq2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have ht : (p ^ f) ^ (n - 1) ≤ (p ^ f) ^ n - 1 := pred_pow_le _ hq2 n (by omega)
  have key := omegaPM_facts p f n hp hf (by omega) ((p ^ f) ^ n - 1)
    (Nat.gcd 4 ((p ^ f) ^ n - 1)) (Nat.card (StatedProj (StatedOmega (StatedQuadPlus n K))))
    ht (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) ?_
  · refine omegaLarge_of_card _ hsimple (2 * n) (by simp; omega) p hp ?_ (by omega) key.1
      key.2.1 (by rw [hq]; exact key.2.2)
    rw [hq]; exact Nat.le_self_pow (by omega) p
  · constructor
    · intro hp2
      have h2 : (2 : K) ≠ 0 := by
        intro h; apply hp2
        have := CharP.eq K hchar (CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h)
        exact this
      have := card_statedProj_statedOmega_quadPlus_eq_ordD hp hp2 hK (n := n) (by omega)
      rw [this]; rfl
    · intro hp2
      subst hp2
      haveI : CharP K 2 := hchar
      have hc := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedOmega_quadPlus
        (K := K) (n := n) (by omega)
      have hc2 := omegaLarge_cast_plus (Nat.card K) n (by rw [hK]; omega)
      rw [hK] at hc hc2
      exact_mod_cast hc.trans hc2.symm

/-- `Ω⁻_{2n}(K)` (`n ≥ 4`, simple projective image) is `LargeSimple`. -/
theorem statedOmegaMinus_largeSimple (hn : 4 ≤ n) (b c : K) (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0)
    (hsimple : IsSimpleGroup (StatedProj (StatedOmega (StatedQuadMinus n K b c)))) :
    LargeSimple (StatedOmega (StatedQuadMinus n K b c)) := by
  classical
  obtain ⟨p, f, hp, hchar, hf, hq⟩ := omegaLarge_char K
  have hK : Nat.card K = p ^ f := by rw [Nat.card_eq_fintype_card]; exact hq
  have hq2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have ht : (p ^ f) ^ (n - 1) ≤ (p ^ f) ^ n + 1 := pred_pow_le' _ hq2 n (by omega)
  have key := omegaPM_facts p f n hp hf hn ((p ^ f) ^ n + 1)
    (Nat.gcd 4 ((p ^ f) ^ n + 1)) (Nat.card (StatedProj (StatedOmega (StatedQuadMinus n K b c))))
    ht (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _) ?_
  · refine omegaLarge_of_card _ hsimple (2 * n) (by simp; omega) p hp ?_ (by omega) key.1
      key.2.1 (by rw [hq]; exact key.2.2)
    rw [hq]; exact Nat.le_self_pow (by omega) p
  · constructor
    · intro hp2
      have := card_statedProj_statedOmega_quadMinus_eq_ordTwistedD hp hp2 hK (n := n) (by omega)
        hirr
      rw [this]; rfl
    · intro hp2
      subst hp2
      haveI : CharP K 2 := hchar
      have hc := CFSG.Timmesfeld.ClassicalOrders.card_statedProj_statedOmega_quadMinus
        (K := K) (n := n) hn hirr
      have hc2 := omegaLarge_cast_minus (Nat.card K) n (by rw [hK]; omega)
      rw [hK] at hc hc2
      exact_mod_cast hc.trans hc2.symm

end NikolovSegal.MS.Forms
