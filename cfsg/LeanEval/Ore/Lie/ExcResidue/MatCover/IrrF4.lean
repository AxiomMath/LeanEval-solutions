module

public import LeanEval.Ore.Lie.ExcResidue.MatCover.F4Poly
public import LeanEval.Ore.Lie.ExcResidue.MatCover.IrrF4Data

/-!
# Irreducible monic polynomials over `GF4` of small degree

The candidates of degree `d` are the pairs `(2^d + l, h)` (monic, `l, h < 2^d`).  A tag list
assigns to every candidate `0` (candidate irreducible) or `t > 0` (divisible by `small[t-1]`, a
monic polynomial of degree `1 .. 4`); the kernel verifies each divisor claim by exact division and
multiplication.  `irrL d tags` is the list of tag-0 candidates; `irr_complete4` says it contains every
monic irreducible of degree `d`.
-/

public section
noncomputable section
open Polynomial CFSG.LeanEval.Ore.ExcResidue

namespace CFSG.LeanEval.Ore.ExcResidue.MatCover4

@[expose] def cands (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (2 ^ d)).flatMap fun l => (List.range (2 ^ d)).map fun h => (2 ^ d + l, h)

@[expose] def small : List (ℕ × ℕ) := cands 1 ++ cands 2 ++ cands 3 ++ cands 4

@[expose] def dgr (m : ℕ × ℕ) : ℕ := (m.1 ||| m.2).log2

/-- Quotient of `f` by the monic `g` of degree `dg` (unverified; the result is checked). -/
@[expose] def divStep : ℕ → ℕ × ℕ → ℕ × ℕ → ℕ × ℕ → ℕ → ℕ × ℕ
  | 0, q, _, _, _ => q
  | k + 1, q, f, g, dg =>
    if f.1 ||| f.2 = 0 then q else
    if dgr f < dg then q else
    divStep k
      (q.1 ^^^ ((cb (cf f.1 f.2 (dgr f))).1 <<< (dgr f - dg)),
       q.2 ^^^ ((cb (cf f.1 f.2 (dgr f))).2 <<< (dgr f - dg)))
      (f.1 ^^^ ((smul4 (cf f.1 f.2 (dgr f)) g.1 g.2).1 <<< (dgr f - dg)),
       f.2 ^^^ ((smul4 (cf f.1 f.2 (dgr f)) g.1 g.2).2 <<< (dgr f - dg))) g dg

/-- `f = g * h` with `h` monic of degree `≥ 1`. -/
@[expose] def divCheck (f g : ℕ × ℕ) : Bool :=
  decide (1 ≤ dgr (divStep 16 (0, 0) f g (dgr g)) ∧
    (divStep 16 (0, 0) f g (dgr g)).1 < 2 ^ (dgr (divStep 16 (0, 0) f g (dgr g)) + 1) ∧
    (divStep 16 (0, 0) f g (dgr g)).2 < 2 ^ (dgr (divStep 16 (0, 0) f g (dgr g)) + 1) ∧
    dgr (divStep 16 (0, 0) f g (dgr g)) < 32 ∧
    cf (divStep 16 (0, 0) f g (dgr g)).1 (divStep 16 (0, 0) f g (dgr g)).2
      (dgr (divStep 16 (0, 0) f g (dgr g))) = GF4.o ∧
    pmul4 g (divStep 16 (0, 0) f g (dgr g)) = f)

@[expose] def tagOne (x : (ℕ × ℕ) × ℕ) : Bool :=
  x.2 == 0 || (match small[x.2 - 1]? with
    | some g => divCheck x.1 g
    | none => false)

@[expose] def tagsOK (d : ℕ) (tags : List ℕ) : Bool :=
  tags.length == (cands d).length && ((cands d).zip tags).all tagOne

@[expose] def irrL (d : ℕ) (tags : List ℕ) : List (ℕ × ℕ) :=
  (((cands d).zip tags).filter fun x => x.2 == 0).map Prod.fst

lemma toPoly4_top (e lo hi : ℕ) (hlo : lo < 2 ^ (e + 1)) (hhi : hi < 2 ^ (e + 1))
    (htop : cf lo hi e = GF4.o) : (toPoly4 lo hi).natDegree = e ∧ (toPoly4 lo hi).Monic := by
  have hc : (toPoly4 lo hi).coeff e = 1 := by rw [coeff_toPoly4, htop]; rfl
  have hz : ∀ j, e < j → (toPoly4 lo hi).coeff j = 0 := by
    intro j hj
    rw [coeff_toPoly4]
    have h1 : lo.testBit j = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlo (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have h2 : hi.testBit j = false := Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [cf, h1, h2]
  have hd : (toPoly4 lo hi).natDegree = e := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => hz j hj
    · rw [hc]; exact one_ne_zero
  exact ⟨hd, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc]⟩

lemma mem_cands {d : ℕ} {g : ℕ × ℕ} (hg : g ∈ cands d) :
    ∃ l h, l < 2 ^ d ∧ h < 2 ^ d ∧ g = (2 ^ d + l, h) := by
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range] at hg
  obtain ⟨l, hl, h, hh, rfl⟩ := hg
  exact ⟨l, h, hl, hh, rfl⟩

lemma cands_mem {d l h : ℕ} (hl : l < 2 ^ d) (hh : h < 2 ^ d) : (2 ^ d + l, h) ∈ cands d := by
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨l, hl, h, hh, rfl⟩

lemma cf_cand (d l h : ℕ) (hl : l < 2 ^ d) (hh : h < 2 ^ d) : cf (2 ^ d + l) h d = GF4.o := by
  have h1 : (2 ^ d + l).testBit d = true := by
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hl]; rfl
  have h2 : h.testBit d = false := Nat.testBit_eq_false_of_lt hh
  simp [cf, h1, h2]

lemma cands_top {d : ℕ} {g : ℕ × ℕ} (hg : g ∈ cands d) :
    (toPoly4 g.1 g.2).natDegree = d ∧ (toPoly4 g.1 g.2).Monic := by
  obtain ⟨l, h, hl, hh, rfl⟩ := mem_cands hg
  refine toPoly4_top d _ _ (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
    (cf_cand d l h hl hh)

lemma divCheck_sound {f g : ℕ × ℕ} {d : ℕ} (hg : g ∈ cands d) (hd : 1 ≤ d)
    (h : divCheck f g = true) : ¬ Irreducible (toPoly4 f.1 f.2) := by
  simp only [divCheck, decide_eq_true_eq] at h
  generalize divStep 16 (0, 0) f g (dgr g) = q at h
  obtain ⟨he, h1, h2, h32, hcf, hmul⟩ := h
  have hpow : 2 ^ (dgr q + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hprod := toPoly4_pmul4 g q (lt_of_lt_of_le h1 hpow) (lt_of_lt_of_le h2 hpow)
  rw [hmul] at hprod
  obtain ⟨hgd, hgm⟩ := cands_top hg
  obtain ⟨hqd, hqm⟩ := toPoly4_top (dgr q) q.1 q.2 h1 h2 hcf
  intro hirr
  rw [hprod] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega

theorem irr_complete4 (d : ℕ) (hd : 1 ≤ d) (tags : List ℕ) (ht : tagsOK d tags = true)
    (p : GF4[X]) (hm : p.Monic) (hdeg : p.natDegree = d) (hirr : Irreducible p) :
    ∃ m ∈ irrL d tags, p = toPoly4 m.1 m.2 := by
  simp only [tagsOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ht
  obtain ⟨hlen, hall⟩ := ht
  obtain ⟨lo, hi, hlo, hhi, hp⟩ := exists_toPoly4 (d + 1) p (by omega)
  have hc : p.coeff d = 1 := by
    have := hm.coeff_natDegree
    rwa [hdeg] at this
  have hcf : cf lo hi d = GF4.o := by
    rw [hp, coeff_toPoly4] at hc
    revert hc
    unfold cf
    cases lo.testBit d <;> cases hi.testBit d <;> intro hc <;> first | rfl | exact absurd hc (by decide)
  have hbits : lo.testBit d = true ∧ hi.testBit d = false := by
    revert hcf
    unfold cf
    cases lo.testBit d <;> cases hi.testBit d <;> intro hc <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hc (by decide)
  have hlo2 : 2 ^ d ≤ lo := by
    by_contra hlt
    have := Nat.testBit_eq_false_of_lt (not_le.mp hlt)
    rw [hbits.1] at this
    exact absurd this (by decide)
  have hhi2 : hi < 2 ^ d := by
    by_contra hge
    push Not at hge
    obtain ⟨r, hr⟩ : ∃ r, hi = 2 ^ d + r := ⟨hi - 2 ^ d, by omega⟩
    have hr2 : r < 2 ^ d := by rw [pow_succ] at hhi; omega
    have : hi.testBit d = true := by
      rw [hr, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hr2]; rfl
    rw [hbits.2] at this
    exact absurd this (by decide)
  obtain ⟨l, hl⟩ : ∃ l, lo = 2 ^ d + l := ⟨lo - 2 ^ d, by omega⟩
  have hl2 : l < 2 ^ d := by rw [pow_succ] at hlo; omega
  have hmem : (2 ^ d + l, hi) ∈ cands d := cands_mem hl2 hhi2
  obtain ⟨i, hilt, hget⟩ := List.getElem_of_mem hmem
  have hit : i < tags.length := by omega
  have hx : ((cands d)[i], tags[i]) ∈ (cands d).zip tags :=
    List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp [List.getElem_zip]⟩
  have hone := hall _ hx
  have hpm : p = toPoly4 (2 ^ d + l) hi := by rw [hp, hl]
  by_cases h0 : tags[i] = 0
  · refine ⟨(2 ^ d + l, hi), ?_, hpm⟩
    simp only [irrL, List.mem_map, List.mem_filter]
    exact ⟨((cands d)[i], tags[i]), ⟨hx, by simp [h0]⟩, by simp [hget]⟩
  · exfalso
    simp only [tagOne, Bool.or_eq_true, beq_iff_eq] at hone
    rcases hone with h | h
    · exact h0 h
    · cases hs : small[tags[i] - 1]? with
      | none => simp [hs] at h
      | some g =>
        rw [hs] at h
        simp only at h
        have hgs : g ∈ small := List.mem_of_getElem? hs
        simp only [small, List.mem_append] at hgs
        have hd' : ∃ d', 1 ≤ d' ∧ g ∈ cands d' := by
          rcases hgs with ((h1 | h2) | h3) | h4
          · exact ⟨1, le_rfl, h1⟩
          · exact ⟨2, by norm_num, h2⟩
          · exact ⟨3, by norm_num, h3⟩
          · exact ⟨4, by norm_num, h4⟩
        obtain ⟨d', hd1, hg⟩ := hd'
        have := divCheck_sound hg hd1 (f := (cands d)[i]) h
        rw [hget] at this
        exact this (hpm ▸ hirr)

lemma irrL_sub {d : ℕ} {tags : List ℕ} {q : ℕ × ℕ} (h : q ∈ irrL d tags) : q ∈ cands d := by
  simp only [irrL, List.mem_map, List.mem_filter] at h
  obtain ⟨x, ⟨hx, _⟩, rfl⟩ := h
  exact (List.of_mem_zip hx).1

end CFSG.LeanEval.Ore.ExcResidue.MatCover4
