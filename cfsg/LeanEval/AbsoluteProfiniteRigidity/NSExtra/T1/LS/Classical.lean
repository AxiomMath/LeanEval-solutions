module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Levi
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.LeviOrth
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.LeviUnitary
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.TypeA.Cover
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LieOut.Main
public import CFSG.Models
public import CFSG.Adapters.TauCetiLieModels
public import CFSG.Open.StatedDefs

/-!
# T1-LS: weak Landazuri–Seitz for the classical families `²A, B, C, D, ²D`

A quasisimple cover `S` of a classical group over `F_q` receives (via its Levi subgroup) a
nontrivial homomorphism from some `SL_k(F)`, whence `S` is `slDegree k |F|`-quasirandom.

## Main results

* `lieQuasirandomWeak_classical`: the weak Landazuri–Seitz minimal degree bound for the classical
  families.

## Blueprint

Node `LS-cl` of `BLUEPRINT.md` (outer route for Lie type; input `LieQuasirandomWeak`, assembled in
`LS/Main.lean`).

## References

* V. Landazuri, G. Seitz, *On the minimal degrees of projective representations of the finite
  Chevalley groups*, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, *Generators and commutators in finite groups; abstract quotients of
  compact groups*, Ann. Math. 165 (2007) (arXiv 1102.3037): the Lie-type input uses only the weak
  (polynomial-in-`q`) form of the bound.
* P. Kleidman, M. Liebeck, *The subgroup structure of the finite classical groups* (Levi subgroups).
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Open TauCeti

/-- Every group is `1`-quasirandom. -/
theorem isQuasirandom_one_cl (S : Type u) [Group S] : IsQuasirandom S 1 := by
  intro n hn ρ
  obtain rfl : n = 0 := by omega
  exact MonoidHom.ext fun x => by ext i; exact i.elim0

/-- Transport a nontrivial homomorphism along an isomorphism of the target. -/
theorem hom_of_equiv {A G H : Type*} [Group A] [Group G] [Group H] (b : G ≃* H)
    (h : ∃ φ : A →* H, φ ≠ 1) : ∃ ψ : A →* G, ψ ≠ 1 := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨b.symm.toMonoidHom.comp φ, fun h1 => hφ ?_⟩
  ext a
  apply b.symm.injective
  simpa using congrArg (fun f => f a) h1

/-- A prime power `p ^ e` with positive exponent is at least `2`. -/
theorem two_le_primePower_card (q : PrimePower) : 2 ≤ q.p ^ q.exponent :=
  le_trans q.prime_p.two_le (Nat.le_self_pow q.exponent_pos.ne' _)

/-- Core: from a nontrivial `SL_k(F) → G` obtain the weak LS bound, with the numerics. -/
theorem weak_of_hom {S : Type u} [Group S] [Finite S] (hS : IsQuasisimple S) {G : Type} [Group G]
    (e : S ⧸ Subgroup.center S ≃* G) (q r k : ℕ) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (F : Type) [Field F] [Fintype F] (hqF : q ≤ Fintype.card F)
    (hk2 : k = 2 → r + 1 ≤ 10) (hk3 : 3 ≤ k → r + 1 ≤ 10 * (k - 2))
    (hφ : 10 < (q : ℝ) ^ (((r : ℝ) + 1) / 10) →
      ∃ φ : Matrix.SpecialLinearGroup (Fin k) F →* G, φ ≠ 1) :
    ∃ m : ℕ, IsQuasirandom S m ∧ (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ 10 * m := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hex0 : (0 : ℝ) ≤ ((r : ℝ) + 1) / 10 := by positivity
  by_cases hs : (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ 10
  · exact ⟨1, isQuasirandom_one_cl S, by simpa using hs⟩
  rw [not_le] at hs
  obtain ⟨φ, hφ1⟩ := hφ hs
  set Q := Fintype.card F with hQ
  have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast hqF
  have hle1 : ∀ a : ℝ, ((r : ℝ) + 1) / 10 ≤ a → (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ (q : ℝ) ^ a :=
    fun a ha => Real.rpow_le_rpow_of_exponent_le hq1 ha
  by_cases hexc : ¬ (k = 3 ∧ (Q = 2 ∨ Q = 4)) ∧ ¬ (k = 4 ∧ Q = 2) ∧
      (k = 2 → 5 ≤ Q ∧ Q ≠ 9)
  swap
  · exfalso
    have hcases : (k = 3 ∧ (Q = 2 ∨ Q = 4)) ∨ (k = 4 ∧ Q = 2) ∨
        (k = 2 ∧ ¬ (5 ≤ Q ∧ Q ≠ 9)) := by tauto
    rcases hcases with ⟨hk3', hQ'⟩ | ⟨hk4, hQ2⟩ | ⟨hk2', hQ'⟩
    · have h10 : r + 1 ≤ 10 := by have := hk3 (by omega); omega
      have h10' : ((r : ℝ) + 1) / 10 ≤ 1 := by
        have : ((r : ℝ) + 1) ≤ 10 := by exact_mod_cast h10
        linarith
      have := hle1 1 h10'
      rw [Real.rpow_one] at this
      have hQ4 : (Q : ℝ) ≤ 4 := by rcases hQ' with h | h <;> rw [h] <;> norm_num
      linarith
    · have h20 : r + 1 ≤ 20 := by have := hk3 (by omega); omega
      have h20' : ((r : ℝ) + 1) / 10 ≤ 2 := by
        have : ((r : ℝ) + 1) ≤ 20 := by exact_mod_cast h20
        linarith
      have := hle1 2 h20'
      have hq2 : (q : ℝ) ≤ 2 := by rw [hQ2] at hqQ; exact_mod_cast hqQ
      have hq0 : (0 : ℝ) ≤ q := by positivity
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      nlinarith
    · have h10 : r + 1 ≤ 10 := hk2 hk2'
      have h10' : ((r : ℝ) + 1) / 10 ≤ 1 := by
        have : ((r : ℝ) + 1) ≤ 10 := by exact_mod_cast h10
        linarith
      have := hle1 1 h10'
      rw [Real.rpow_one] at this
      have hQ9 : Q ≤ 9 := by omega
      have : (Q : ℝ) ≤ 9 := by exact_mod_cast hQ9
      linarith
  refine ⟨slDegree k Q, isQuasirandom_of_SL_hom hS e F hk hexc φ hφ1, ?_⟩
  unfold slDegree
  by_cases h3 : 3 ≤ k
  · rw [if_pos h3]
    have hQ2 : 2 ≤ Q := le_trans hq hqF
    have hr3 := hk3 h3
    have hexp : ((r : ℝ) + 1) / 10 ≤ ((k - 2 : ℕ) : ℝ) := by
      have : ((r + 1 : ℕ) : ℝ) ≤ ((10 * (k - 2) : ℕ) : ℝ) := by exact_mod_cast hr3
      push_cast at this
      linarith
    have h1 := hle1 _ hexp
    rw [Real.rpow_natCast] at h1
    have h2 : (q : ℝ) ^ (k - 2) ≤ (Q : ℝ) ^ (k - 2) := by gcongr
    have hk' : k - 1 = (k - 2) + 1 := by omega
    have hpow : Q ^ (k - 1) = Q ^ (k - 2) * Q := by rw [hk', pow_succ]
    have hs1 : 1 ≤ Q ^ (k - 2) := Nat.one_le_pow _ _ (by omega)
    have hge : Q ^ (k - 2) ≤ Q ^ (k - 1) - 1 := by
      have : Q ^ (k - 2) * 2 ≤ Q ^ (k - 2) * Q := Nat.mul_le_mul_left _ hQ2
      rw [hpow]
      generalize Q ^ (k - 2) * Q = y at this ⊢
      generalize Q ^ (k - 2) = x at this hs1 ⊢
      omega
    have h3' : ((Q ^ (k - 2) : ℕ) : ℝ) ≤ ((Q ^ (k - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast hge
    push_cast at h3' ⊢
    have h0 : (0 : ℝ) ≤ ((Q ^ (k - 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    push_cast at h0
    nlinarith
  · rw [if_neg h3]
    obtain rfl : k = 2 := by omega
    have h5 := (hexc.2.2 rfl)
    have h10 : r + 1 ≤ 10 := hk2 rfl
    have h10' : ((r : ℝ) + 1) / 10 ≤ 1 := by
      have : ((r : ℝ) + 1) ≤ 10 := by exact_mod_cast h10
      linarith
    have := hle1 1 h10'
    rw [Real.rpow_one] at this
    have h6 : Q ≤ 10 * ((Q - 1) / 2) := by omega
    have h7 : (Q : ℝ) ≤ 10 * (((Q - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h6
    linarith

open NikolovSegal.Quasisimple.LieOut in
/-- **Weak Landazuri–Seitz for `²A, B, C, D, ²D`.** -/
theorem lieQuasirandomWeak_classical (d : TauCeti.ValidLieTypeIndex)
    (hd : NikolovSegal.Quasisimple.LieOut.IsClassicalIdx d.1) (hA : ∀ r q, d.1 ≠ .A r q)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S) (e : S ⧸ Subgroup.center S ≃* d.Group) :
    ∃ m : ℕ, IsQuasirandom S m ∧
      (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * m := by
  obtain ⟨idx, hv⟩ := d
  have hr := (LieTypeIndex.inStandardRange_iff _).mp ((LieTypeIndex.valid_iff _).mp hv).1
  cases idx with
  | A r q => exact absurd rfl (hA r q)
  | twistedA r q =>
    dsimp only at hr
    have hfo : ValidLieTypeIndex.fieldOrder ⟨.twistedA r q, hv⟩ = q.card :=
      LieTypeIndex.fieldOrder_twistedA r q
    rw [hfo, PrimePower.card_def]
    have hc : ValidLieTypeIndex.characteristic ⟨.twistedA r q, hv⟩ = q.p :=
      LieTypeIndex.characteristic_twistedA r q
    have hf : ValidLieTypeIndex.fieldExponent ⟨.twistedA r q, hv⟩ = q.exponent :=
      LieTypeIndex.fieldExponent_twistedA r q
    have h := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedA r q hv (MulEquiv.refl _))
    rw [hc, hf] at h
    obtain ⟨-, K, _, hKfin, hcard, ⟨b⟩⟩ := h
    letI : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = (q.p ^ q.exponent) ^ 2 := by
      rw [← Nat.card_eq_fintype_card, hcard]
    have hq2 := two_le_primePower_card q
    haveI : Fact q.p.Prime := ⟨q.prime_p⟩
    by_cases hr2 : r = 2
    · subst hr2
      letI : Fintype (GaloisField q.p q.exponent) := Fintype.ofFinite _
      have hF : Fintype.card (GaloisField q.p q.exponent) = q.p ^ q.exponent := by
        rw [← Nat.card_eq_fintype_card, TypeA.card_galoisField q, PrimePower.card_def]
      exact weak_of_hom hS e _ 2 2 hq2 le_rfl (GaloisField q.p q.exponent) hF.ge
        (fun _ => by omega) (fun h => by omega)
        (fun _ => hom_of_equiv b (exists_SL2_hom_statedSU 3 _ K hK hq2 (by omega) _ hF))
    · exact weak_of_hom hS e _ r ((r + 1) / 2) hq2 (by omega) K
        (by rw [hK]; nlinarith) (fun _ => by omega) (fun _ => by omega)
        (fun _ => hom_of_equiv b (exists_SL_hom_statedSU (r + 1) _ K hK hq2 (by omega)))
  | B r q =>
    dsimp only at hr
    have hfo : ValidLieTypeIndex.fieldOrder ⟨.B r q, hv⟩ = q.card :=
      LieTypeIndex.fieldOrder_B r q
    rw [hfo, PrimePower.card_def]
    have hq2 := two_le_primePower_card q
    rcases CFSG.Models.lieModel_B r q hv (MulEquiv.refl _) with h | h
    · obtain ⟨⟨_, _, hn, _⟩, K, _, hKfin, hcard, ⟨b⟩⟩ := classical_of_lieModel (by omega) h
      letI : Fintype K := Fintype.ofFinite K
      have hK : Fintype.card K = q.p ^ q.exponent := by
        rw [← Nat.card_eq_fintype_card, hcard]
      exact weak_of_hom hS e _ r r hq2 hn K hK.ge
        (fun h2 => by omega) (fun h3 => by omega)
        (fun _ => hom_of_equiv b (exists_SL_hom_statedSp r hn K))
    · obtain ⟨⟨_, _, hn, _⟩, K, _, hKfin, hcard, ⟨b⟩⟩ := classical_of_lieModel (by omega) h
      letI : Fintype K := Fintype.ofFinite K
      have hK : Fintype.card K = q.p ^ q.exponent := by
        rw [← Nat.card_eq_fintype_card, hcard]
      refine weak_of_hom hS e _ r r hq2 (by omega) K hK.ge
        (fun h2 => by omega) (fun h3 => by omega) (fun hs => ?_)
      refine hom_of_equiv b (exists_SL_hom_statedOmegaOdd r hn K ?_)
      by_contra hcon
      rw [not_or] at hcon
      have hr3 : r = 3 := by omega
      have hQ3 : ((q.p ^ q.exponent : ℕ) : ℝ) ≤ 3 := by
        have : q.p ^ q.exponent ≤ 3 := by omega
        exact_mod_cast this
      have hr3' : (r : ℝ) = 3 := by exact_mod_cast hr3
      have h1 : ((q.p ^ q.exponent : ℕ) : ℝ) ^ (((r : ℝ) + 1) / 10) ≤
          ((q.p ^ q.exponent : ℕ) : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega)) (by rw [hr3']; norm_num)
      rw [Real.rpow_one] at h1
      linarith
  | C r q =>
    dsimp only at hr
    have hfo : ValidLieTypeIndex.fieldOrder ⟨.C r q, hv⟩ = q.card :=
      LieTypeIndex.fieldOrder_C r q
    rw [hfo, PrimePower.card_def]
    have hq2 := two_le_primePower_card q
    obtain ⟨⟨_, _, hn, _⟩, K, _, hKfin, hcard, ⟨b⟩⟩ := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_C r q hv (MulEquiv.refl _))
    letI : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = q.p ^ q.exponent := by
      rw [← Nat.card_eq_fintype_card, hcard]
    exact weak_of_hom hS e _ r r hq2 hn K hK.ge
      (fun h2 => by omega) (fun h3 => by omega)
      (fun _ => hom_of_equiv b (exists_SL_hom_statedSp r hn K))
  | D r q =>
    dsimp only at hr
    have hfo : ValidLieTypeIndex.fieldOrder ⟨.D r q, hv⟩ = q.card :=
      LieTypeIndex.fieldOrder_D r q
    rw [hfo, PrimePower.card_def]
    have hq2 := two_le_primePower_card q
    obtain ⟨-, K, _, hKfin, hcard, ⟨b⟩⟩ := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_D r q hv (MulEquiv.refl _))
    letI : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = q.p ^ q.exponent := by
      rw [← Nat.card_eq_fintype_card, hcard]
    exact weak_of_hom hS e _ r r hq2 (by omega) K hK.ge
      (fun h2 => by omega) (fun h3 => by omega)
      (fun _ => hom_of_equiv b (exists_SL_hom_statedOmegaPlus r (by omega) K (Or.inr (by omega))))
  | twistedD r q =>
    dsimp only at hr
    have hfo : ValidLieTypeIndex.fieldOrder ⟨.twistedD r q, hv⟩ = q.card :=
      LieTypeIndex.fieldOrder_twistedD r q
    rw [hfo, PrimePower.card_def]
    have hq2 := two_le_primePower_card q
    obtain ⟨-, K, _, hKfin, hcard, bb, cc, -, ⟨b⟩⟩ := classical_of_lieModel (by omega)
      (CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _))
    letI : Fintype K := Fintype.ofFinite K
    have hK : Fintype.card K = q.p ^ q.exponent := by
      rw [← Nat.card_eq_fintype_card, hcard]
    exact weak_of_hom hS e _ r (r - 1) hq2 (by omega) K hK.ge
      (fun h2 => by omega) (fun h3 => by omega)
      (fun _ => hom_of_equiv b
        (exists_SL_hom_statedOmegaMinus r (by omega) K bb cc (Or.inr (by omega))))
  | _ => exact hd.elim

end NikolovSegal.KeyThm.T1
