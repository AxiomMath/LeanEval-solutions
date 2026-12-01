module

public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

/-!
# CS-E S-A1 / S-A2: Kummer point counts as character sums

(notes/CS-E3.md §2.2.)  For a finite field `K`, `D ≠ 0` and `u : Kˣ`,
`#{t : K | t ^ D = u} = ∑_{λ : MulChar K ℂ, λ ^ D = 1} λ u`.

* `card_pow_eq_eq_sum_char`: the fibre count as a character sum;
* `card_pow_eq_zero`: `#{t | t ^ D = 0} = 1`;
* `card_kummerPoints_eq_sum`: summed over a finite family `U : P → Kˣ`;
* `card_pow_eq_eq_sum_zmod`: parametrisation of the characters by `k : ZMod D` via a character `ε`
  of order `|K| - 1`: `λ = ε ^ ((|K|-1)/D * k)`.
-/

@[expose] public section

namespace DirichletWeylBound.CharSum

open Classical in
/-- Counting `D`-th roots of a unit `u` in a finite field as a sum over the characters of order
dividing `D`: `#{t : K | t ^ D = u} = ∑_{λ ^ D = 1} λ u`. -/
theorem card_pow_eq_eq_sum_char (K : Type*) [Field K] [Fintype K] [Fintype (MulChar K ℂ)]
    {D : ℕ} (hD : D ≠ 0) (u : Kˣ) :
    (Nat.card {t : K // t ^ D = (u : K)} : ℂ) =
      ∑ l ∈ (Finset.univ : Finset (MulChar K ℂ)).filter (fun l => l ^ D = 1), l u := by
  set φ : Kˣ →* Kˣ := powMonoidHom D with hφ
  set H : Subgroup Kˣ := φ.range with hH
  set G : Subgroup (MulChar K ℂ) :=
    (MulChar.subgroupOrderIsoSubgroupMulChar K ℂ H).ofDual with hG
  have hmem : ∀ l : MulChar K ℂ, l ^ D = 1 ↔ l ∈ G := by
    intro l
    rw [hG, MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff]
    constructor
    · rintro h m ⟨t, rfl⟩
      have h2 := congrArg (fun f : MulChar K ℂ => f (t : K)) h
      simp only [MulChar.pow_apply_coe, MulChar.one_apply_coe] at h2
      simpa [hφ] using h2
    · intro h
      ext a
      rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, ← MulChar.pow_apply_coe]
      have := h (a ^ D) ⟨a, rfl⟩
      simpa [MulChar.pow_apply_coe] using this
  have hD' : ∀ t : K, t ^ D = (u : K) → t ≠ 0 := by
    intro t ht h0
    rw [h0, zero_pow hD] at ht
    exact u.ne_zero ht.symm
  have hfib : Nat.card {t : K // t ^ D = u} = Nat.card {t : Kˣ // φ t = u} := by
    symm
    refine Nat.card_eq_of_bijective
      (fun t => ⟨(t.1 : K), by have := congrArg Units.val t.2; simpa [hφ] using this⟩) ⟨?_, ?_⟩
    · intro a b h
      apply Subtype.ext; apply Units.ext
      exact congrArg Subtype.val h
    · rintro ⟨t, ht⟩
      refine ⟨⟨Units.mk0 t (hD' t ht), ?_⟩, rfl⟩
      apply Units.ext; simpa [hφ] using ht
  have hindex : Nat.card φ.ker = Nat.card (Kˣ ⧸ H) := by
    have h1 := φ.ker.card_mul_index
    have h2 := H.card_mul_index
    rw [Subgroup.index_ker] at h1
    have hpos : 0 < Nat.card H := Nat.card_pos
    have : Nat.card H * Nat.card φ.ker = Nat.card H * Nat.card (Kˣ ⧸ H) := by
      rw [mul_comm, h1]; exact h2.symm
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hGcard : (Finset.univ.filter (fun l : MulChar K ℂ => l ^ D = 1)).card = Nat.card
    (Kˣ ⧸ H) := by
    rw [← MulChar.card_subgroupOrderIsoSubgroupMulChar (M := K) (R := ℂ) (H := H),
      ← hG, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext l; simp [hmem]
  have hsum : ∑ l ∈ (Finset.univ : Finset (MulChar K ℂ)).filter (fun l => l ^ D = 1), l u =
      ∑ l : G, (l : MulChar K ℂ) u := by
    exact Finset.sum_subtype _ (fun l => by simp [hmem]) _
  rw [hsum, hfib]
  by_cases huH : u ∈ H
  · obtain ⟨a, ha⟩ := huH
    have : Nat.card {t : Kˣ // φ t = u} = Nat.card φ.ker := by
      symm
      refine Nat.card_eq_of_bijective (fun k => ⟨a * k.1,
        by simp [map_mul, ha, MonoidHom.mem_ker.1 k.2]⟩) ⟨?_, ?_⟩
      · intro x y h
        apply Subtype.ext
        simpa using congrArg Subtype.val h
      · rintro ⟨t, ht⟩
        refine ⟨⟨a⁻¹ * t, ?_⟩, by simp⟩
        simp [map_mul, ha, ht]
    have hone : ∀ l : G, (l : MulChar K ℂ) u = 1 := by
      intro l
      have := (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff (M := K) (R := ℂ) (H := H)).1 l.2
      exact this u ⟨a, ha⟩
    rw [this, hindex, ← hGcard]
    simp only [hone, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [Fintype.card_subtype]
    simp [hmem]
  · have hempty : IsEmpty {t : Kˣ // φ t = u} := ⟨fun ⟨t, ht⟩ => huH ⟨t, ht⟩⟩
    rw [Nat.card_of_isEmpty]
    have : ∃ l0 : G, (l0 : MulChar K ℂ) u ≠ 1 := by
      by_contra hcon
      push Not at hcon
      apply huH
      have h3 : u ∈ (MulChar.subgroupOrderIsoSubgroupMulChar K ℂ).symm (OrderDual.toDual G) :=
        (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff).2 (fun l hl => hcon ⟨l, hl⟩)
      have : (MulChar.subgroupOrderIsoSubgroupMulChar K ℂ).symm (OrderDual.toDual G) = H := by
        rw [hG]; simp
      rwa [this] at h3
    obtain ⟨l0, hl0⟩ := this
    have key : ∑ l : G, (l : MulChar K ℂ) u = (l0 : MulChar K ℂ) u * ∑ l : G,
      (l : MulChar K ℂ) u := by
      rw [Finset.mul_sum]
      have h5 : ∑ l : G, ((l0 * l : G) : MulChar K ℂ) u = ∑ l : G, (l : MulChar K ℂ) u :=
        Fintype.sum_equiv (Equiv.mulLeft l0) _ _ (fun l => rfl)
      rw [← h5]
      simp [MulChar.mul_apply]
    have : (1 - (l0 : MulChar K ℂ) u) * ∑ l : G, (l : MulChar K ℂ) u = 0 := by
      rw [sub_mul, one_mul, ← key, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hl0
    · simpa using h.symm

/-- `#{t : K | t ^ D = 0} = 1` for `D ≠ 0`. -/
theorem card_pow_eq_zero (K : Type*) [Field K] {D : ℕ} (hD : D ≠ 0) :
    Nat.card {t : K // t ^ D = 0} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, zero_pow hD⟩⟩⟩
  rw [pow_eq_zero_iff hD |>.1 a.2, pow_eq_zero_iff hD |>.1 b.2]

open Classical in
/-- Summed version: for a finite set `P` and `U : P → Kˣ`,
`∑_{x ∈ P} #{t | t ^ D = U x} = ∑_{λ ^ D = 1} ∑_{x ∈ P} λ (U x)`. -/
theorem card_kummerPoints_eq_sum (K : Type*) [Field K] [Fintype K] [Fintype (MulChar K ℂ)]
    {D : ℕ} (hD : D ≠ 0) {P : Type*} (s : Finset P) (U : P → Kˣ) :
    (∑ x ∈ s, (Nat.card {t : K // t ^ D = (U x : K)} : ℂ)) =
      ∑ l ∈ (Finset.univ : Finset (MulChar K ℂ)).filter (fun l => l ^ D = 1),
        ∑ x ∈ s, l (U x) := by
  simp_rw [card_pow_eq_eq_sum_char K hD]
  exact Finset.sum_comm

open Classical in
/-- Parametrising the characters of order dividing `D` by `k : ZMod D` via a generator `ε` of the
character group (of order `|K| - 1`): `λ = ε ^ ((|K|-1)/D * k)`. -/
theorem sum_filter_pow_eq_sum_zmod (K : Type*) [Field K] [Fintype K] [Fintype (MulChar K ℂ)]
    {D : ℕ} [NeZero D] (hDd : D ∣ Fintype.card K - 1) (ε : MulChar K ℂ)
    (hε : orderOf ε = Fintype.card K - 1) (g : MulChar K ℂ → ℂ) :
    ∑ l ∈ (Finset.univ : Finset (MulChar K ℂ)).filter (fun l => l ^ D = 1), g l =
      ∑ k : ZMod D, g (ε ^ ((Fintype.card K - 1) / D * k.val)) := by
  obtain ⟨m, hm⟩ := hDd
  have hD0 : 0 < D := Nat.pos_of_ne_zero (NeZero.ne D)
  have hmD : (Fintype.card K - 1) / D = m := by
    rw [hm]; exact Nat.mul_div_cancel_left _ hD0
  rw [hmD]
  have hεm : ε ^ (m * D) = 1 := by
    rw [mul_comm, ← hm, ← hε]; exact pow_orderOf_eq_one ε
  have hgen : ∀ l : MulChar K ℂ, ∃ j : ℕ, ε ^ j = l := by
    intro l
    have hcard : Nat.card (MulChar K ℂ) = Fintype.card K - 1 := by
      rw [MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ, Nat.card_eq_fintype_card,
        Fintype.card_units]
    have htop : Subgroup.zpowers ε = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hε, hcard]
    have : l ∈ Subgroup.zpowers ε := htop ▸ Subgroup.mem_top l
    rw [← mem_powers_iff_mem_zpowers] at this
    exact this
  symm
  refine Finset.sum_bij (fun k _ => ε ^ (m * k.val)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← pow_mul, mul_comm (m * k.val) D, show D * (m * k.val) = (m * D) * k.val by ring,
      pow_mul, hεm, one_pow]
  · intro a _ b _ h
    have h' : ε ^ (m * a.val) = ε ^ (m * b.val) := h
    rw [pow_eq_pow_iff_modEq, hε] at h'
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · have : 0 < Fintype.card K - 1 := by
          have := Fintype.one_lt_card (α := K)
          omega
        rw [h0] at hm; omega
      · exact h0
    rw [hm, mul_comm D m] at h'
    have h'' := Nat.ModEq.mul_left_cancel_iff' hm0.ne' |>.1 h'
    have : a.val = b.val := Nat.ModEq.eq_of_lt_of_lt h''  (ZMod.val_lt a) (ZMod.val_lt b)
    exact ZMod.val_injective D this
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    obtain ⟨j, rfl⟩ := hgen l
    have h1 : ε ^ (j * D) = 1 := by rw [pow_mul]; exact hl
    have h2 : D * m ∣ j * D := by
      rw [← hm, ← hε]; exact orderOf_dvd_of_pow_eq_one h1
    rw [mul_comm j D, Nat.mul_dvd_mul_iff_left hD0] at h2
    obtain ⟨c, hc⟩ := h2
    refine ⟨(c : ZMod D), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, hc]
    have hsplit : m * c = m * (c % D) + (m * D) * (c / D) := by
      conv_lhs => rw [← Nat.mod_add_div c D]
      ring
    rw [hsplit, pow_add, pow_mul ε (m * D), hεm, one_pow, mul_one]

end DirichletWeylBound.CharSum
