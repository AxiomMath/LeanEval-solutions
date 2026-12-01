module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Defect
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinAut
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.SpinSign
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.O.Cat
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.Quasisimple.LargeField.QSRest.Generic
public import CFSG.LieType.Steinberg.CentralExt.POmegaOddMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaMinusMultiplier
public import CFSG.LieType.Universal.SpinOmega.Center

/-!
# From `AutCover (PΩ)` to the quasisimple groups (node `om_lf_leaf`)

`o_leaf_gen`: `AutCover` of the (centrally closed, perfect) cover `G ↠ Q`'s quotient `Q`, plus the
"sign lemma" `hSS` absorbing the central kernel of `G` by `L₀` extra slots, gives `AutCover S` for
every finite perfect `S` with `S/Z(S) ≃* Q`.
-/

public section

namespace NikolovSegal.Quasisimple.LargeField.O

open NikolovSegal.Quasisimple.LargeField.QSRest CFSG.Open CFSG.LieType.Universal.Spin
open CFSG.LieType.Steinberg CFSG.LieType.Steinberg.CentralExt.SpinOddClosed
open CFSG.LieType.Steinberg.CentralExt.SpinPlusClosed CFSG.LieType.Steinberg.CentralExt.SpinMinusClosed

universe u

theorem o_leaf_gen {G Q : Type} [Group G] [Finite G] [Group Q] (hperf : Group.IsPerfect G)
    (q : G →* Q) (hqs : Function.Surjective q) (hqk : q.ker = Subgroup.center G)
    (hsec : CenClosed.{0} G) {L L₀ : ℕ} (hQ : AutCover Q L)
    (hSS : ∀ γ : Fin L₀ → MulAut G, ∃ a : Fin L₀ → G, ∀ z ∈ Subgroup.center G, ∃ y : Fin L₀ → G,
      z = prodFin fun i => twComm (γ i * MulAut.conj (a i)) (y i))
    {S : Type u} [Group S] [Finite S] (hS : Group.IsPerfect S)
    (e : (S ⧸ Subgroup.center S) ≃* Q) : AutCover S (L + L₀) := by
  have hG : AutCover G (L + L₀) :=
    autCover_of_central_defect q hqs hqk.le
      (fun β g hg => by rw [hqk] at hg ⊢; exact center_char β hg) hQ
      (fun γ => by rw [hqk]; exact hSS γ)
  exact qsr_autCover_of_centralCover hperf q hqs hqk.le hsec hsec.lift hG hS e

/-- `AutCover` for quasisimple `S` with `S/Z ≃* PΩ_{2n+1}(K)`. -/
theorem qs_typeO_odd_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → (2 : K) ≠ 0 → ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedOmega (StatedQuadOdd n K))) → AutCover S M := by
  obtain ⟨K₁, L, hQ⟩ := o_pOmegaOdd_autCover
  obtain ⟨K₂, L₀, hSS⟩ := spin_sign_odd
  refine ⟨max (max K₁ K₂) 5, L + L₀, fun n hn K _ _ hK h2 S _ _ hS e => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK5 : 5 ≤ Nat.card K := le_trans (by omega) hK.le
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadOdd h2 hn
  haveI : Nonempty (Fin n ⊕ Fin n ⊕ Unit) := ⟨Sum.inr (Sum.inr ())⟩
  haveI : Finite (spinGroup (quadOdd n K)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadOdd h2)
  refine o_leaf_gen (isPerfect_spinGroup_quadOdd h2 hn)
    (spinToStatedProj (quadOdd n K) (range_spinMatrix_quadOdd h2 hn)) hqs hqk
    (fun E _ _ π hπ hcen => spinOdd_exists_section_of_central h2 hn hK5 hπ hcen)
    (AutCover.of_mulEquiv (obr_oddUnif n K).symm (hQ n hn K hK1 h2)) (hSS n hn K hK2 h2) hS e

/-- `AutCover` for quasisimple `S` with `S/Z ≃* PΩ⁺_{2n}(K)`, `n ≥ 5`. -/
theorem qs_typeO_plus_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 5 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedOmega (StatedQuadPlus n K))) → AutCover S M := by
  obtain ⟨K₁, L, hQ⟩ := o_pOmegaPlus_autCover
  obtain ⟨K₂, L₀, hSS⟩ := spin_sign_plus
  refine ⟨max (max K₁ K₂) 4, L + L₀, fun n hn K _ _ hK S _ _ hS e => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK4 : 4 ≤ Nat.card K := le_trans (by omega) hK.le
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hn3 : 3 ≤ m + 1 := by omega
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadPlus (K := K) hn3
  haveI : NeZero (m + 1) := ⟨by omega⟩
  haveI : Finite (spinGroup (quadPlus (m + 1) K)) :=
    finite_spinGroup_of_ker _ coe_ker_spinMatrix_quadPlus
  refine o_leaf_gen (isPerfect_spinGroup_quadPlus hn3)
    (spinToStatedProj (quadPlus (m + 1) K) (range_spinMatrix_quadPlus hn3)) hqs hqk
    (fun E _ _ π hπ hcen => spinPlus_exists_section_of_central hn3 hK4 hπ hcen)
    (AutCover.of_mulEquiv (obr_plusUnif m K).symm (hQ m (by omega) K hK1))
    (hSS (m + 1) hn K hK2) hS e

/-- `AutCover` for quasisimple `S` with `S/Z ≃* PΩ⁻_{2n}(K)`, `n ≥ 4`. -/
theorem qs_typeO_minus_autCover : ∃ K₀ M : ℕ, ∀ (n : ℕ), 4 ≤ n → ∀ (K : Type) [Field K] [Finite K],
    K₀ < Nat.card K → ∀ (b c : K), (∀ s : K, s ^ 2 + b * s + c ≠ 0) →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S →
    (S ⧸ Subgroup.center S ≃* StatedProj (StatedOmega (StatedQuadMinus n K b c))) →
      AutCover S M := by
  obtain ⟨K₁, L, hQ⟩ := o_pOmegaMinus_autCover
  obtain ⟨K₂, L₀, hSS⟩ := spin_sign_minus
  refine ⟨max (max K₁ K₂) 4, L + L₀, fun n hn K _ _ hK b c hirr S _ _ hS e => ?_⟩
  have hK1 : K₁ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK2 : K₂ < Nat.card K := lt_of_le_of_lt (by omega) hK
  have hK4 : 4 ≤ Nat.card K := le_trans (by omega) hK.le
  obtain ⟨hqs, -, hqk⟩ := spinToStatedProj_quadMinus (n := n) (K := K) hn hirr
  haveI : Finite (spinGroup (quadMinus n K b c)) :=
    finite_spinGroup_of_ker _ (coe_ker_spinMatrix_quadMinus hirr)
  refine o_leaf_gen (isPerfect_spinGroup_quadMinus hn hirr)
    (spinToStatedProj (quadMinus n K b c) (range_spinMatrix_quadMinus hn hirr)) hqs hqk
    (fun E _ _ π hπ hcen => spinMinus_exists_section_of_central hirr hn hK4 hπ hcen)
    (AutCover.of_mulEquiv (obr_minusUnif n K b c).symm (hQ n hn K hK1 b c hirr))
    (hSS n hn K hK2 b c hirr) hS e

open TauCeti in
/-- `B_r(q)`, `q` odd, `r ≥ 3`. -/
theorem qs_typeO_B_catalog : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .B r q → q.p ≠ 2 → 3 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
      AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_typeO_odd_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hp hr hK S _ _ hS e => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hfo := obr_fieldOrder_B r q hv
  refine h r hr (GaloisField q.p q.exponent) (by rw [hcard, ← hfo]; exact hK)
    (o_two_ne_zero_of_card q hp _) hS (e.trans (obr_B_equiv r q hv hp hr _ hcard))

open TauCeti in
/-- `D_r(q)`, `r ≥ 5`. -/
theorem qs_typeO_D_catalog : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .D r q → 5 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
      AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_typeO_plus_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hK S _ _ hS e => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  haveI : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.p ^ q.exponent :=
    GaloisField.card q.p q.exponent q.exponent_pos.ne'
  have hfo := obr_fieldOrder_D r q hv
  exact h r hr (GaloisField q.p q.exponent) (by rw [hcard, ← hfo]; exact hK) hS
    (e.trans (obr_D_equiv r q hv _ hcard))

open TauCeti in
/-- `²D_r(q)`, `r ≥ 4`. -/
theorem qs_typeO_twD_catalog : ∃ K₀ M : ℕ, ∀ (d : ValidLieTypeIndex) (r : ℕ) (q : PrimePower),
    d.1 = .twistedD r q → 4 ≤ r → K₀ < d.fieldOrder →
    ∀ {S : Type u} [Group S] [Finite S], Group.IsPerfect S → (S ⧸ Subgroup.center S ≃* d.Group) →
      AutCover S M := by
  obtain ⟨K₀, M, h⟩ := qs_typeO_minus_autCover.{u}
  refine ⟨K₀, M, fun d r q hd hr hK S _ _ hS e => ?_⟩
  obtain ⟨d, hv⟩ := d
  simp only at hd
  subst hd
  have hm := CFSG.Models.lieModel_twistedD r q hv (MulEquiv.refl _)
  rcases hm.2 with ⟨-, K, _, _, hKc, b, c, hirr, ⟨e'⟩⟩ | ⟨h0, -⟩
  · have hfo := obr_fieldOrder_twistedD r q hv
    exact h r hr K (by rw [hKc, ← hfo]; exact hK) b c hirr hS (e.trans e')
  · omega

end NikolovSegal.Quasisimple.LargeField.O
