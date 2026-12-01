module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.Levi
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.LS.TypeA
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.T1.Outer.Interface
public import CFSG.Adapters.TauCetiExceptional.EvenAll
public import CFSG.LieType.Chevalley.LangRootRankOne
public import CFSG.LieType.Chevalley.AdjointCenter

/-!
# T1-LS: weak Landazuri–Seitz for `E6, E7, E8, F4, G2`

A simple-root `SL₂(K)` in the adjoint Chevalley group gives a nontrivial homomorphism
`SL₂(K) → AdjointQuotient τ K ≃* d.Group` (the adjoint group is centreless), hence
`(q-1)/2`-quasirandomness by `isQuasirandom_of_SL_hom`.

## Main results

* `exists_SL2_hom_adjointQuotient`: nontrivial `SL₂(K)` map into the adjoint quotient.
* `lieQuasirandomWeak_exceptional`: the weak Landazuri–Seitz bound for `E6, E7, E8, F4, G2`.

## Blueprint

Node `LS-exc` of `BLUEPRINT.md` (via the corpus `simpleRootSL2` and `chevalleyBridgesAll`;
assembled in `LS/Main.lean`).

## References

* V. Landazuri, G. Seitz, *On the minimal degrees of projective representations of the finite
  Chevalley groups*, J. Algebra 32 (1974).
* N. Nikolov, D. Segal, Ann. Math. 165 (2007) (arXiv 1102.3037): only the weak bound is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace NikolovSegal.KeyThm.T1

universe u

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

/-- A nontrivial hom `SL₂(K) → AdjointQuotient τ K`. -/
theorem exists_SL2_hom_adjointQuotient (τ : Tag) (K : Type) [Field K] [Finite K]
    (i : Fin τ.rank) :
    ∃ φ : Matrix.SpecialLinearGroup (Fin 2) K →* AdjointQuotient τ K, φ ≠ 1 := by
  let ρ := simpleRootSL2 τ K i
  let ψ : Matrix.SpecialLinearGroup (Fin 2) K →* adjointGroup τ K :=
    ρ.codRestrict _ (fun A => simpleRootSL2_mem_adjointGroup i A)
  refine ⟨(QuotientGroup.mk' _).comp ψ, fun h => ?_⟩
  have hspec := (exceptional_ordinary_rank_one_central_image τ K i).choose_spec
  have hinj := hspec.2.2.2.2.2.2.1
  have h1 : (QuotientGroup.mk' (Subgroup.center (adjointGroup τ K))) (ψ (uSL 1)) = 1 := by
    have := congrArg (fun f => f (uSL (1 : K))) h
    simpa using this
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, center_adjointGroup_eq_bot,
    Subgroup.mem_bot] at h1
  have h2 : xUnit τ K i 1 = xUnit τ K i 0 := by
    have e1 : ρ (uSL 1) = xUnit τ K i 1 := simpleRootSL2_uSL i 1
    have e0 : ρ (uSL 0) = xUnit τ K i 0 := simpleRootSL2_uSL i 0
    have u0 : (uSL (0 : K)) = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [uSL]
    rw [← e1, ← e0, u0, map_one]
    exact congrArg Subtype.val h1
  exact one_ne_zero (hinj h2)

/-- Weak LS from a centreless adjoint model. -/
theorem isQuasirandom_of_adjointQuotient (τ : Tag) (i : Fin τ.rank) (K : Type) [Field K]
    [Finite K] (hK : 10 < Nat.card K) {S : Type u} [Group S] [Finite S] (hS : IsQuasisimple S)
    {G : Type} [Group G] (e : S ⧸ Subgroup.center S ≃* G) (b : AdjointQuotient τ K ≃* G) :
    IsQuasirandom S ((Nat.card K - 1) / 2) := by
  haveI := Fintype.ofFinite K
  obtain ⟨φ, hφ⟩ := exists_SL2_hom_adjointQuotient τ K i
  have hc : Fintype.card K = Nat.card K := (Nat.card_eq_fintype_card).symm
  have := isQuasirandom_of_SL_hom hS e K (k := 2) le_rfl
    (by refine ⟨by omega, ?_, ?_⟩ <;> intro <;> omega)
    (b.toMonoidHom.comp φ) (fun h => hφ (by
      ext A
      apply b.injective
      simpa using congrArg (fun f => f A) h))
  rw [hc] at this
  unfold slDegree at this
  rwa [if_neg (by omega)] at this

/-- Numerical bound for the exponent `(r+1)/10 ≤ 9/10`. -/
theorem rpow_le_ten_mul (q r : ℕ) (hr : r ≤ 8) (hq : 11 ≤ q) :
    (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ 10 * (((q - 1) / 2 : ℕ) : ℝ) := by
  have h1 : (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ (q : ℝ) ^ (1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast (by omega : 1 ≤ q)
    · have : (r : ℝ) ≤ 8 := by exact_mod_cast hr
      linarith
  rw [Real.rpow_one] at h1
  have h2 : q ≤ 10 * ((q - 1) / 2) := by omega
  have h3 : (q : ℝ) ≤ 10 * (((q - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
  linarith

/-- Small fields: `m = 1` works. -/
theorem small_case (q r : ℕ) (hr : r ≤ 8) (hq : q ≤ 10) (hq1 : 1 ≤ q) :
    (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ 10 * ((1 : ℕ) : ℝ) := by
  have h1 : (q : ℝ) ^ (((r : ℝ) + 1) / 10) ≤ (q : ℝ) ^ (1 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hq1
    · have : (r : ℝ) ≤ 8 := by exact_mod_cast hr
      linarith
  rw [Real.rpow_one] at h1
  have : (q : ℝ) ≤ 10 := by exact_mod_cast hq
  simp only [Nat.cast_one]
  linarith

open TauCeti in
/-- **Weak Landazuri–Seitz for `E6, E7, E8, F4, G2`.** -/
theorem lieQuasirandomWeak_exceptional (d : TauCeti.ValidLieTypeIndex)
    (hd : ∃ q, d.1 = .E6 q ∨ d.1 = .E7 q ∨ d.1 = .E8 q ∨ d.1 = .F4 q ∨ d.1 = .G2 q)
    (S : Type u) [Group S] [Finite S] (hS : IsQuasisimple S)
    (e : S ⧸ Subgroup.center S ≃* d.Group) :
    ∃ m : ℕ, IsQuasirandom S m ∧
      (d.fieldOrder : ℝ) ^ (((NikolovSegal.T1.untwistedRank d.1 : ℝ) + 1) / 10) ≤ 10 * m := by
  obtain ⟨idx, hv⟩ := d
  obtain ⟨q, hq⟩ := hd
  have hqp : Fact q.p.Prime := ⟨q.prime_p⟩
  have hcard : Nat.card (GaloisField q.p q.exponent) = q.card := TypeA.card_galoisField q
  have hpos : 1 ≤ q.card := Nat.one_le_iff_ne_zero.2 (by
    rw [TauCeti.PrimePower.card_def]; exact pow_ne_zero _ q.prime_p.ne_zero)
  have hfo : ∀ i, (idx = i) → True := fun _ _ => trivial
  by_cases hsmall : q.card ≤ 10
  · refine ⟨1, isQuasirandom_one S, ?_⟩
    have hrk : NikolovSegal.T1.untwistedRank idx ≤ 8 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [NikolovSegal.T1.untwistedRank]
    have hfq : TauCeti.ValidLieTypeIndex.fieldOrder ⟨idx, hv⟩ = q.card := by
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2]
    rw [hfq]
    exact small_case _ _ hrk hsmall hpos
  · rw [not_le] at hsmall
    set K := GaloisField q.p q.exponent
    have hrk : NikolovSegal.T1.untwistedRank idx ≤ 8 := by
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [NikolovSegal.T1.untwistedRank]
    have hfq : TauCeti.ValidLieTypeIndex.fieldOrder ⟨idx, hv⟩ = q.card := by
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp only [TauCeti.ValidLieTypeIndex.fieldOrder, TauCeti.LieTypeIndex.fieldOrder_E6, TauCeti.LieTypeIndex.fieldOrder_E7, TauCeti.LieTypeIndex.fieldOrder_E8, TauCeti.LieTypeIndex.fieldOrder_F4, TauCeti.LieTypeIndex.fieldOrder_G2]
    have hKc : 10 < Nat.card K := by rw [hcard]; exact hsmall
    have main : IsQuasirandom S ((q.card - 1) / 2) := by
      have := hcard
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e6 q hv K hcard
        exact hcard ▸ isQuasirandom_of_adjointQuotient .E6 ⟨0, by simp [Tag.rank]⟩ K hKc hS e b
      · obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e7 q hv K hcard
        exact hcard ▸ isQuasirandom_of_adjointQuotient .E7 ⟨0, by simp [Tag.rank]⟩ K hKc hS e b
      · obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.e8 q hv K hcard
        exact hcard ▸ isQuasirandom_of_adjointQuotient .E8 ⟨0, by simp [Tag.rank]⟩ K hKc hS e b
      · obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.f4 q hv K hcard
        exact hcard ▸ isQuasirandom_of_adjointQuotient .F4 ⟨0, by simp [Tag.rank]⟩ K hKc hS e b
      · obtain ⟨b⟩ := CFSG.TauCetiBridge.Even.chevalleyBridgesAll.g2 q hv K hcard
        exact hcard ▸ isQuasirandom_of_adjointQuotient .G2 ⟨0, by simp [Tag.rank]⟩ K hKc hS e b
    refine ⟨(q.card - 1) / 2, main, ?_⟩
    rw [hfq]
    exact rpow_le_ten_mul _ _ hrk hsmall

end NikolovSegal.KeyThm.T1
