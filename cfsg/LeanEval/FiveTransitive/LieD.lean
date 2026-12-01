module

public import LeanEval.FiveTransitive.Hyp
public import LeanEval.FiveTransitive.ClassSize
public import LeanEval.FiveTransitive.LieDClassSharp
public import LeanEval.FiveTransitive.LieDIndex
public import CFSG.Permutation.FiveTransitive.HighDegreeManningSupport
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinDOdd
public import CFSG.RankThree.PartTwo.Census.Carrier.SpinTDOdd

public section

namespace CFSG.Applications.LeanEval.FiveTransitive

open Equiv MulAction CFSG.Open

private lemma desc4 (n : ℕ) (hn : 4 ≤ n) :
    n.descFactorial 4 = n * (n - 1) * ((n - 2) * (n - 3)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 1 = k + 3 := by omega
  have e2 : k + 4 - 2 = k + 2 := by omega
  have e3 : k + 4 - 3 = k + 1 := by omega
  rw [e1, e2, e3]
  simp [Nat.descFactorial_succ]; ring

private lemma arith_D2 (n Q r : ℕ) (hQ : 2 ≤ Q) (hr : 4 ≤ r)
    (hn : (Q + 1) * Q ^ (2 * r - 4) ≤ n)
    (hc : (n - 2) * (n - 3) ≤ (Q ^ 2 + 3) * Q ^ (4 * r - 8)) : False := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 4 := ⟨r - 4, by omega⟩
  have e1 : 2 * (s + 4) - 4 = 2 * s + 4 := by omega
  have e2 : 4 * (s + 4) - 8 = 2 * (2 * s + 4) := by omega
  rw [e1] at hn
  rw [e2, pow_mul'] at hc
  set U := Q ^ (2 * s + 4) with hU
  have hU16 : 16 ≤ U := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * s + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ U := Nat.pow_le_pow_left hQ _
  have hX : 48 ≤ (Q + 1) * U := by nlinarith
  obtain ⟨a, rfl⟩ : ∃ a, n = a + 3 := ⟨n - 3, by omega⟩
  have e3 : a + 3 - 2 = a + 1 := by omega
  have e4 : a + 3 - 3 = a := by omega
  rw [e3, e4] at hc
  have h1 : (Q + 1) * U ≤ a + 3 := hn
  have hcU : (a + 1) * a ≤ (Q ^ 2 + 3) * (U ^ 2) := by simpa [sq] using hc
  nlinarith [Nat.mul_le_mul h1 h1, mul_pos (show 0 < Q by omega) (show 0 < U by omega)]

/-- **Node LIE, family `D`/`twistedD`** (`PΩ±(2m,q)`), reduced to (a) `exists_small_class_pOmega_sharp` (proved), (b) `index_ge_pOmega` (proved for `p` odd; `p = 2` open)
and node CC (`descFactorial_four_le_card_conj`). -/
theorem SocleSetup.not_lie_D (hCFSG : TauCeti.ClassificationStatement.{0})
    {X : Type} [Fintype X] [DecidableEq X] {P : Subgroup (Perm X)} {N : Subgroup P}
    (h : SocleSetup P N)
    (ih : ∀ (Y : Type) [Fintype Y] [DecidableEq Y] (Q : Subgroup (Perm Y)),
      5 ≤ Fintype.card Y → Fintype.card Y < Fintype.card X → IsMultiplyPretransitive Q Y 5 →
      alternatingGroup Y ≤ Q ∨ (Fintype.card Y = 12 ∧ Nat.card Q = 95040) ∨
        (Fintype.card Y = 24 ∧ Nat.card Q = 244823040))
    (d : TauCeti.ValidLieTypeIndex)
    (hd : (∃ r q, d.1 = .D r q) ∨ (∃ r q, d.1 = .twistedD r q))
    (e : N ≃* (TauCeti.CFSGIndex.lie d).Group) : False := by
  classical
  -- the concrete model
  obtain ⟨t, r, p, f, ht, hG⟩ : ∃ (t : StatedLieTag) (r p f : ℕ),
      (t = .POmegaPlus ∨ t = .POmegaMinus) ∧ StatedClassicalModel N t r p f := by
    obtain ⟨idx, hv⟩ := d
    rcases hd with ⟨r, q, hq⟩ | ⟨r, q, hq⟩
    · simp only at hq; subst hq
      exact ⟨_, _, _, _, Or.inl rfl,
        CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeD r q hv e⟩
    · simp only at hq; subst hq
      exact ⟨_, _, _, _, Or.inr rfl,
        CFSG.RankThree.PartTwo.Census.statedClassicalModel_typeTwistedD r q hv e⟩
  have hr : 4 ≤ r := by
    rcases ht with rfl | rfl <;> exact hG.1.2.2
  have hp : p.Prime := hG.1.1
  have hf : 1 ≤ f := hG.1.2.1
  haveI : Finite N := inferInstance
  have hn : 81 ≤ Fintype.card X := h.card_ge
  obtain ⟨g, hg1, hgc⟩ := exists_small_class_pOmega_sharp ht hG
  -- g moves many points
  have hgP : ((g : P) : Perm X) ≠ 1 := by
    intro h1
    apply hg1
    apply Subtype.ext; apply Subtype.ext; simpa using h1
  have hsupp := FiveTransitive.HighDegreeManningSupport.degree_le_two_mul_support P
    (by omega) h.five h.notAlt (g := ((g : P) : Perm X)) (g : P).2 hgP
  have hmoved : (Finset.univ.filter fun x : X => g • x ≠ x).card =
      ((g : P) : Perm X).support.card := by
    congr 1
  have hm5 : 5 ≤ (Finset.univ.filter fun x : X => g • x ≠ x).card := by
    rw [hmoved]; omega
  have hCC := descFactorial_four_le_card_conj h.four g hm5
  have hmle : (Finset.univ.filter fun x : X => g • x ≠ x).card ≤ Fintype.card X :=
    (Finset.card_filter_le _ _).trans (by simp)
  set n := Fintype.card X with hnn
  set mm := (Finset.univ.filter fun x : X => g • x ≠ x).card with hmm
  set c := Nat.card {h : N // IsConj g h} with hc
  -- (n)_4 ≤ c * n * (n-1)
  have h4 : n.descFactorial 4 ≤ c * (n * (n - 1)) := by
    refine hCC.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hmle (by omega)))
  have hdesc : n.descFactorial 4 = n * (n - 1) * ((n - 2) * (n - 3)) := desc4 n (by omega)
  have hpos : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
  have hcn : (n - 2) * (n - 3) ≤ c := by
    rw [hdesc] at h4
    have : n * (n - 1) * ((n - 2) * (n - 3)) ≤ n * (n - 1) * c := by linarith
    exact Nat.le_of_mul_le_mul_left this hpos
  -- point stabiliser has index n
  obtain ⟨x⟩ : Nonempty X := ⟨(Fintype.equivFin X).symm ⟨0, by omega⟩⟩
  haveI := h.three
  have htrans : IsPretransitive N X :=
    is_one_pretransitive_iff.mp
      (isMultiplyPretransitive_of_le (G := N) (α := X) (m := 1) (n := 3) (by norm_num)
        (by rw [Nat.card_eq_fintype_card]; omega))
  have hidx : (stabilizer N x).index = n := by
    rw [MulAction.index_stabilizer, MulAction.orbit_eq_univ, Set.ncard_univ,
      Nat.card_eq_fintype_card]
  have hne : stabilizer N x ≠ ⊤ := by
    intro htop
    rw [htop, Subgroup.index_top] at hidx
    omega
  have hind := index_ge_pOmega ht hG _ hne
  rw [hidx] at hind
  have hQ : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f := Nat.pow_le_pow_right hp.pos hf
  exact arith_D2 n (p ^ f) r hQ hr hind (hcn.trans hgc)

end CFSG.Applications.LeanEval.FiveTransitive
