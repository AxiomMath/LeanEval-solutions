module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.TypeA.Cover
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LieFacts.MinDegreeSL

/-!
# T1, type `A`: weak Landazuri–Seitz

A quasisimple cover `S` of `PSL_{r+1}(q)` is a quotient of `SL_{r+1}(q)` (except for `PSL₃(4)`),
hence `(q^r - 1)`-quasirandom (`r ≥ 2`), resp. `((q-1)/2)`-quasirandom (`r = 1`).

## Main results

* `lieQuasirandomWeak_typeA`: the weak Landazuri–Seitz bound for type `A`.

## Blueprint

Node `LS-A` of `BLUEPRINT.md`; assembled in `LS/Main.lean`.

## References

* V. Landazuri, G. Seitz, *On the minimal degrees of projective representations of the finite
  Chevalley groups*, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

/-- Every group is `1`-quasirandom. -/
theorem isQuasirandom_one (S : Type u) [Group S] : IsQuasirandom S 1 := by
  intro n hn ρ
  obtain rfl : n = 0 := by omega
  exact MonoidHom.ext fun x => by ext i; exact i.elim0

/-- **Weak Landazuri–Seitz, type `A`.** -/
theorem lieQuasirandomWeak_typeA (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.A r q).Valid)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* TauCeti.ValidLieTypeIndex.Group ⟨.A r q, hv⟩) :
    ∃ m : ℕ, IsQuasirandom S m ∧
      (TauCeti.ValidLieTypeIndex.fieldOrder ⟨.A r q, hv⟩ : ℝ) ^
        (((NikolovSegal.T1.untwistedRank (.A r q) : ℝ) + 1) / 10) ≤ 10 * m := by
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hvalid := (TauCeti.LieTypeIndex.valid_iff _).1 hv
  have hrange := hvalid.1
  rw [TauCeti.LieTypeIndex.inStandardRange_iff] at hrange
  have hfo : TauCeti.ValidLieTypeIndex.fieldOrder ⟨.A r q, hv⟩ = q.card :=
    TauCeti.LieTypeIndex.fieldOrder_A r q
  have hur : NikolovSegal.T1.untwistedRank (.A r q) = r := rfl
  rw [hfo, hur]
  have hq2 : 2 ≤ q.card := by
    rw [TauCeti.PrimePower.card_def]
    exact le_trans q.prime_p.two_le (Nat.le_self_pow q.exponent_pos.ne' _)
  have hQ : (1 : ℝ) ≤ q.card := by exact_mod_cast (by omega : 1 ≤ q.card)
  by_cases hbad : r = 2 ∧ q.card = 4
  · obtain ⟨rfl, h4⟩ := hbad
    refine ⟨1, isQuasirandom_one S, ?_⟩
    rw [h4]
    have : ((4 : ℕ) : ℝ) ^ ((((2 : ℕ) : ℝ) + 1) / 10) ≤ ((4 : ℕ) : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  obtain ⟨f, hf⟩ := TypeA.exists_SL_surj_of_typeA_ne r q hv hbad S hS e
  letI : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField q.p q.exponent) = q.card := by
    rw [← Nat.card_eq_fintype_card]; exact TypeA.card_galoisField q
  by_cases hr1 : r = 1
  · subst hr1
    refine ⟨(q.card - 1) / 2, ?_, ?_⟩
    · have := isQuasirandom_SL_two (GaloisField q.p q.exponent)
      rw [hc] at this
      exact IsQuasirandom.of_surjective this f hf
    · have h4 : 4 ≤ q.card := hrange.2 rfl
      have h1 : ((q.card : ℝ) - 2) / 2 ≤ (((q.card - 1) / 2 : ℕ) : ℝ) := by
        have : q.card - 2 ≤ 2 * ((q.card - 1) / 2) := by omega
        have h' : ((q.card : ℕ) : ℝ) - 2 ≤ 2 * (((q.card - 1) / 2 : ℕ) : ℝ) := by
          have : ((q.card - 2 : ℕ) : ℝ) ≤ ((2 * ((q.card - 1) / 2) : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub (by omega)] at this
          push_cast at this
          linarith
        linarith
      have h2 : (q.card : ℝ) ^ ((((1 : ℕ) : ℝ) + 1) / 10) ≤ (q.card : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      have h4' : (4 : ℝ) ≤ q.card := by exact_mod_cast h4
      rw [Real.rpow_one] at h2
      nlinarith
  · have hr2 : 2 ≤ r := by omega
    refine ⟨q.card ^ r - 1, ?_, ?_⟩
    · have := isQuasirandom_SL (GaloisField q.p q.exponent) (n := r + 1) (by omega)
      rw [hc, Nat.add_sub_cancel] at this
      exact IsQuasirandom.of_surjective this f hf
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      have hpow : q.card ^ (s + 1) = q.card ^ s * q.card := pow_succ _ _
      have hs : 1 ≤ q.card ^ s := Nat.one_le_pow _ _ (by omega)
      have hge : q.card ^ s ≤ q.card ^ (s + 1) - 1 := by
        have h2 : q.card ^ s * 2 ≤ q.card ^ s * q.card := Nat.mul_le_mul_left _ hq2
        rw [hpow]
        generalize q.card ^ s * q.card = y at h2 ⊢
        generalize q.card ^ s = x at h2 hs ⊢
        omega
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
      have hexp : (((s + 1 : ℕ) : ℝ) + 1) / 10 ≤ (s : ℝ) := by push_cast; linarith
      have h2 : (q.card : ℝ) ^ ((((s + 1 : ℕ) : ℝ) + 1) / 10) ≤ (q.card : ℝ) ^ (s : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hQ hexp
      rw [Real.rpow_natCast] at h2
      have h3 : ((q.card ^ s : ℕ) : ℝ) ≤ ((q.card ^ (s + 1) - 1 : ℕ) : ℝ) := by
        exact_mod_cast hge
      have h0 : (0 : ℝ) ≤ ((q.card ^ (s + 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast at h3
      have h5 : (q.card : ℝ) ^ (s : ℕ) ≤ 10 * ((q.card ^ (s + 1) - 1 : ℕ) : ℝ) := by linarith
      exact h2.trans h5

end NikolovSegal.KeyThm.T1
