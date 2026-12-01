module

public import LeanEval.FiveTransitive.Hyp
public import CFSG.LocalAnalysis.QuasithinUnique.SQTK.UnitaryTauCeti
public import LeanEval.FiveTransitive.ClassSize
public import LeanEval.FiveTransitive.Lie2AIndex
public import LeanEval.FiveTransitive.Lie2AClass
public import LeanEval.FiveTransitive.Lie2AGeomFinal
public import LeanEval.FiveTransitive.Lie2AArith
public import LeanEval.FiveTransitive.AltNumeric
public import CFSG.Permutation.FiveTransitive.SmallSupportGeneric

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction

open CFSG.Open

/-- **(a) (open)** `PSU(r+1,Q)` has a nonidentity element (a unitary transvection) with at most
`Q^(2r)` conjugates (the number of transvections is `(Q^{r+1}-(-1)^{r+1})(Q^r-(-1)^r)/(Q+1)`,
which is `< Q^(2r)`). -/
theorem psu_transvection_class (r p f : ℕ) (hr : 2 ≤ r) (hQ : r = 2 → 3 ≤ p ^ f)
    {G : Type} [Group G] (hmodel : StatedClassicalModel G .PSU (r + 1) p f) :
    ∃ g : G, g ≠ 1 ∧ Nat.card {h : G // IsConj g h} ≤ (p ^ f) ^ (2 * r) :=
  Lie2AClass.psu_transvection_class_le r p f hr hmodel

/-- Sharper form of (a): the exact unitary transvection count, rounded up,
`|class| * (Q+1) ≤ (Q^(r+1)+1) * (Q^r+1)`. -/
theorem psu_transvection_class' (r p f : ℕ) (hr : 2 ≤ r) (hQ : r = 2 → 3 ≤ p ^ f)
    {G : Type} [Group G] (hmodel : StatedClassicalModel G .PSU (r + 1) p f) :
    ∃ g : G, g ≠ 1 ∧ Nat.card {h : G // IsConj g h} * (p ^ f + 1) ≤
      ((p ^ f) ^ (r + 1) + 1) * ((p ^ f) ^ r + 1) :=
  Lie2AClass.psu_transvection_class_aux r p f hr hmodel

/-- **(b)** Every proper subgroup of `PSU(r+1,Q)` has index at least `Q^r`
(crude: the true minimal index is `Q^3+1` for `r = 2` and about `Q^(2r-1)` for `r ≥ 3`). -/
theorem psu_index_lower (r p f : ℕ) (hr : 2 ≤ r) (_hQ : r = 2 → 3 ≤ p ^ f)
    {G : Type} [Group G] (hmodel : StatedClassicalModel G .PSU (r + 1) p f)
    (H : Subgroup G) (hH : H ≠ ⊤) : (p ^ f) ^ r ≤ H.index :=
  psu_index_ge_pow r p f hr hmodel H hH

/-- **Core of node LIE-2A.** `PSU(r+1, q)`, `r ≥ 2`, has no faithful 4-transitive action
on a set of at least `81` points. Proved from (a), (b), the class-size bound `CC`. -/
theorem psu_no_four_transitive (r : ℕ) (q : TauCeti.PrimePower)
    (hv : (TauCeti.LieTypeIndex.twistedA r q).Valid) {G : Type} [Group G]
    (e : G ≃* TauCeti.ValidLieTypeIndex.Group ⟨.twistedA r q, hv⟩)
    {X : Type} [Fintype X] [MulAction G X] [FaithfulSMul G X]
    [DecidableEq X] (h81 : 81 ≤ Fintype.card X) (h4 : IsMultiplyPretransitive G X 4)
    (hmov : ∀ g : G, g ≠ 1 → 5 ≤ (Finset.univ.filter fun x : X => g • x ≠ x).card) : False := by
  classical
  have hrange := (TauCeti.LieTypeIndex.inStandardRange_iff _).1
    ((TauCeti.LieTypeIndex.valid_iff _).1 hv).1
  have hr : 2 ≤ r := hrange.1
  have hQ : r = 2 → 3 ≤ q.p ^ q.exponent := by
    intro h; simpa [TauCeti.PrimePower.card_def] using hrange.2 h
  have hmodel := QuasithinUnique.SQTK.statedClassicalModel_twistedA r q hv e
  set Q := q.p ^ q.exponent with hQdef
  set n := Fintype.card X with hn
  haveI h2' : IsMultiplyPretransitive G X 2 :=
    isMultiplyPretransitive_of_le (n := 4) (by norm_num) (by rw [Nat.card_eq_fintype_card]; omega)
  haveI : IsPretransitive G X := isPretransitive_of_is_two_pretransitive
  obtain ⟨x⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  -- the point stabiliser has index `n`
  have hidx : (stabilizer G x).index = n := by
    rw [index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ, Nat.card_eq_fintype_card]
  have hne : stabilizer G x ≠ ⊤ := by
    intro h
    rw [h, Subgroup.index_top] at hidx
    omega
  have hL := psu_index_lower r _ _ hr hQ hmodel _ hne
  rw [hidx] at hL
  obtain ⟨g, hg1, hgc⟩ := psu_transvection_class' r _ _ hr hQ hmodel
  have hm5 := hmov g hg1
  have hmn : (Finset.univ.filter fun x : X => g • x ≠ x).card ≤ n := Finset.card_le_univ _
  haveI := psu_model_finite hmodel
  have hCC := descFactorial_four_le_card_conj h4 g hm5
  set m := (Finset.univ.filter fun x : X => g • x ≠ x).card
  set c := Nat.card {h : G // IsConj g h}
  obtain ⟨y, hy⟩ : ∃ y, n = y + 3 := ⟨n - 3, by omega⟩
  rw [← hn, hy, descFactorial_four_eq] at hCC
  have hmm : m * (m - 1) ≤ (y + 3) * (y + 2) := by
    apply Nat.mul_le_mul (by omega) (by omega)
  have h1 : (y + 3) * (y + 2) * (y + 1) * y ≤ c * ((y + 3) * (y + 2)) :=
    hCC.trans (Nat.mul_le_mul_left _ hmm)
  have h2 : (y + 1) * y ≤ c := by
    have hpos : 0 < (y + 3) * (y + 2) := by positivity
    have : ((y + 1) * y) * ((y + 3) * (y + 2)) ≤ c * ((y + 3) * (y + 2)) := by
      calc _ = (y + 3) * (y + 2) * (y + 1) * y := by ring
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_right this hpos
  have hQ2 : 2 ≤ Q := by
    calc 2 ≤ q.p := q.prime_p.two_le
      _ ≤ q.p ^ q.exponent := Nat.le_self_pow (Nat.pos_iff_ne_zero.mp q.exponent_pos) _
  have hcc : c * (Q + 1) ≤ (Q * Q ^ r + 1) * (Q ^ r + 1) := by
    have := hgc
    rwa [pow_succ'] at this
  exact psu_arith Q r y c (Q ^ r) hQ2 hr rfl (by omega) (hy ▸ hL) h2 hcc

/-- **Node LIE, family `2A`** (`PSU(d,q)`, `d ≥ 3`). -/
theorem SocleSetup.not_lie_2A (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {N : Subgroup P}
    (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex) (hd : ∃ r q, d.1 = .twistedA r q)
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  obtain ⟨⟨d1, hv⟩, rfl⟩ := (⟨d, rfl⟩ : ∃ d', d' = d)
  obtain ⟨r, q, hrq⟩ := hd
  subst hrq
  have h5' : ∀ a b : Fin 5 → X, Function.Injective a → Function.Injective b →
      ∃ q : P, ∀ i, q • a i = b i := by
    intro a b ha hb
    obtain ⟨g, hg⟩ := h.five.exists_smul_eq (⟨a, ha⟩ : Fin 5 ↪ X) ⟨b, hb⟩
    exact ⟨g, fun i => DFunLike.congr_fun hg i⟩
  refine psu_no_four_transitive r q hv e h.card_ge h.four ?_
  intro g hg1
  by_contra hlt
  have hsupp : ((g : P) : Perm X).support.card ≤ 6 := by
    have : ((g : P) : Perm X).support = Finset.univ.filter fun x : X => g • x ≠ x := by
      ext x; simp [Equiv.Perm.mem_support]; rfl
    rw [this]; omega
  have hne : ((g : P) : Perm X) ≠ 1 := by
    intro h1; apply hg1
    apply Subtype.ext; apply Subtype.ext; exact h1
  exact h.notAlt (CFSG.FiveTransitive.SmallSupportGeneric.alternatingGroup_le_of_nontrivial_support_le_six
    P (by have := h.card_ge; omega) h5' (g : P).prop hne hsupp)

end CFSG.Applications.LeanEval.FiveTransitive
