module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.PSL
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.AbsIrred
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.Reps
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.LocalAnalysis.ComponentInitial.UnitaryHigherLinearOuterOrder
public import CFSG.RankThree.PartOne.KC.LinearSubfieldPointwise

/-!
# Assembly for `PSL_n(q)`, `n ≥ 3`

`classBoundT_psl` (it lives here rather than in `PSL.lean`, since `scheme_absIrred` is in
`AbsIrred.lean`, which imports `PSL.lean`): `HasScheme.union` of the three schemes covers
`{L | IsCharSimpleSub L ∧ L ≠ ⊤}`; `classBoundConst_of_scheme`; `|Out| ≤ 2 f n`
(`higher_linear_outer_order_divides_field_gcd_bound`); arithmetic; `classBoundT_of_classBoundConst`
with `m` from `minIndex`.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL

open CFSG.LocalAnalysis.ComponentInitial.LinearFlag Matrix

universe u

/-- Arithmetic: `|Out| · ((n+1)^3 + 6^n + q^{cn}) ≤ q^{(c+6)n}`. -/
theorem arith_bound (c n q f g I : ℕ) (hn : 3 ≤ n) (hq : 2 ≤ q) (hf : f < q) (hg : g ≤ n)
    (hI : I ≤ 2 * f * g) : I * ((n + 1) ^ 3 + 6 ^ n + q ^ (c * n)) ≤ q ^ ((c + 6) * n) := by
  have hn2 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2q : 2 ^ n ≤ q ^ n := Nat.pow_le_pow_left hq n
  have h1 : n + 1 ≤ q ^ n := hn2.trans h2q
  have h2 : (n + 1) ^ 3 ≤ q ^ (3 * n) := by
    calc (n + 1) ^ 3 ≤ (q ^ n) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = q ^ (3 * n) := by rw [← pow_mul, mul_comm]
  have h3 : 6 ^ n ≤ q ^ (3 * n) := by
    calc 6 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = (2 ^ 3) ^ n := by norm_num
      _ = 2 ^ (3 * n) := by rw [← pow_mul]
      _ ≤ q ^ (3 * n) := Nat.pow_le_pow_left hq _
  have hqpos : 0 < q := by omega
  have h4 : q ^ (c * n) ≤ q ^ ((c + 3) * n) :=
    Nat.pow_le_pow_right hqpos (Nat.mul_le_mul_right _ (by omega))
  have h2' : q ^ (3 * n) ≤ q ^ ((c + 3) * n) :=
    Nat.pow_le_pow_right hqpos (Nat.mul_le_mul_right _ (by omega))
  have hsum : (n + 1) ^ 3 + 6 ^ n + q ^ (c * n) ≤ q ^ 2 * q ^ ((c + 3) * n) := by
    have : 3 ≤ q ^ 2 := by nlinarith
    calc (n + 1) ^ 3 + 6 ^ n + q ^ (c * n) ≤ 3 * q ^ ((c + 3) * n) := by omega
      _ ≤ q ^ 2 * q ^ ((c + 3) * n) := Nat.mul_le_mul_right _ this
  have hnq : n ≤ q ^ n := by omega
  have hIb : I ≤ q ^ (2 * n) := by
    calc I ≤ 2 * f * g := hI
      _ ≤ q * q * q ^ n := by
        have : 2 * f * g ≤ q * q * q ^ n := by
          calc 2 * f * g ≤ q * f * g := by gcongr
            _ ≤ q * q * n := by gcongr
            _ ≤ q * q * q ^ n := by gcongr
        exact this
      _ = q ^ (n + 2) := by ring
      _ ≤ q ^ (2 * n) := Nat.pow_le_pow_right hqpos (by omega)
  calc I * ((n + 1) ^ 3 + 6 ^ n + q ^ (c * n))
      ≤ q ^ (2 * n) * (q ^ 2 * q ^ ((c + 3) * n)) := Nat.mul_le_mul hIb hsum
    _ = q ^ (2 * n + 2 + (c + 3) * n) := by ring
    _ ≤ q ^ ((c + 6) * n) := Nat.pow_le_pow_right hqpos (by nlinarith)

/-- `ClassBoundConst` is invariant under isomorphism of the socle type. -/
theorem classBoundConst_of_mulEquiv {B : ℕ} {S : Type} {T : Type u} [Group S] [Group T]
    (e : S ≃* T) (h : ClassBoundConst.{u} B S) : ClassBoundConst.{u} B T :=
  fun A _ _ S' hS ⟨e'⟩ => h A S' hS ⟨e'.trans e.symm⟩

/-- **Assembly** for `PSL_n`, `n ≥ 3`: `HasScheme.union` of the three schemes covers
`{L | IsCharSimpleSub L ∧ L ≠ ⊤}`; `classBoundConst_of_scheme`; `|Out| ≤ 2 f n`
(`higher_linear_outer_order_divides_field_gcd_bound`); `(n+1)^3 + 6^n + q^{cn} ≤ q^{(c+5)n}`;
`classBoundT_of_classBoundConst` with `m` from `minIndex`. -/
theorem classBoundT_psl (hCFSG : TauCeti.ClassificationStatement.{0})
    (hO : NikolovSegal.OutDerivedBound.{u}) : ∃ C : ℕ, ∀ n : ℕ, 3 ≤ n →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        ClassBoundT C (ULift.{u} (projectiveSL n K)) := by
  classical
  obtain ⟨c, hc⟩ := APR.scheme_absIrred' hCFSG
  refine ⟨12 * (c + 6), fun n hn K _ _ _ => ?_⟩
  set q := Fintype.card K with hqdef
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hsch : HasScheme {L : Subgroup (projectiveSL n K) | IsCharSimpleSub L ∧ L ≠ ⊤}
      (((n + 1) ^ 3 + 6 ^ n) + q ^ (c * n)) := by
    refine (((scheme_nonSemisimple hn).union (scheme_commutant hn)).union (hc n hn K)).mono
      ?_ le_rfl
    rintro L ⟨hcs, htop⟩
    by_cases h1 : IsSemisimpleRep (lift L)
    · by_cases h2 : IsScalarCommutant (lift L)
      · exact Or.inr ⟨hcs, htop, h1, h2⟩
      · exact Or.inl (Or.inr ⟨hcs.1, h1, h2⟩)
    · exact Or.inl (Or.inl ⟨hcs.1, h1⟩)
  have hS : IsSimpleGroup (projectiveSL n K) := isSimpleGroup_projectiveSL' hn
  have hnab : ¬ IsMulCommutative (projectiveSL n K) := fun h =>
    CFSG.RankThree.PartOne.KCLinearSubfield.not_commutative_projectiveSL hn
      (fun x y => h.is_comm.comm x y)
  have hconst := classBoundConst_of_scheme.{u} hO hS hnab hsch
  -- the outer automorphism bound
  obtain ⟨p, hch, f, hp, hcard⟩ := FiniteField.card' K
  have hfpos : 1 ≤ (f : ℕ) := f.pos
  have hcardN : Nat.card K = p ^ (f : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hcard
  have hd := CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher.higher_linear_outer_order_divides_field_gcd_bound
    (p := p) (f := f) (n := n) hp hfpos hn hcardN
  have hfq : (f : ℕ) < q := by
    show (f : ℕ) < Fintype.card K
    rw [hcard]
    exact Nat.lt_pow_self hp.one_lt
  have hpos : 0 < 2 * (f : ℕ) * Nat.gcd n (p ^ (f : ℕ) - 1) := by
    have : 0 < p ^ (f : ℕ) - 1 := by
      have := Nat.one_lt_pow (by omega : (f : ℕ) ≠ 0) hp.one_lt
      omega
    exact Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_left _ (by omega))
  have hidx : (MulAut.conj (G := projectiveSL n K)).range.index ≤
      2 * (f : ℕ) * Nat.gcd n (p ^ (f : ℕ) - 1) :=
    Nat.le_of_dvd hpos hd
  have hbound := arith_bound c n q f (Nat.gcd n (p ^ (f : ℕ) - 1)) _ hn hq2 hfq
    (Nat.gcd_le_left _ (by omega)) hidx
  -- the minimal index
  have hconst' := classBoundConst_of_mulEquiv
    (MulEquiv.ulift (α := projectiveSL n K)).symm hconst
  set Q := q ^ (n - 1) with hQ
  set s := Nat.sqrt (Q / 4) with hs
  set m := max 2 s with hm
  have hs1 : s * s ≤ Q / 4 := Nat.sqrt_le _
  have hs2 : Q / 4 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt _
  have hm2 : 2 ≤ m := le_max_left _ _
  have hsm : s ≤ m := le_max_right _ _
  have hm6 : Q ≤ m ^ 6 := by
    have h1 : Q < 4 * ((s + 1) * (s + 1)) := by omega
    have h2 : (s + 1) * (s + 1) ≤ 4 * (m * m) := by nlinarith
    have h3 : 16 ≤ m ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ m ^ 4 := Nat.pow_le_pow_left hm2 4
    calc Q ≤ 16 * (m * m) := by omega
      _ ≤ m ^ 4 * (m * m) := Nat.mul_le_mul_right _ h3
      _ = m ^ 6 := by ring
  have hmidx : ∀ H : Subgroup (ULift.{u} (projectiveSL n K)), H ≠ ⊤ → m ≤ H.index := by
    intro H hH
    set e := (MulEquiv.ulift (α := projectiveSL n K)) with he
    have hne : H.map e.toMonoidHom ≠ ⊤ := by
      intro h'
      apply hH
      have := congrArg (Subgroup.comap e.toMonoidHom) h'
      rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at this
    have hi : (H.map e.toMonoidHom).index = H.index := Subgroup.index_map_equiv (H := H) e
    have h1 := minIndex hn _ hne
    rw [hi] at h1
    have h2 : 2 ≤ H.index := by
      have := Subgroup.one_lt_index_of_ne_top hH
      omega
    refine max_le h2 ?_
    have : s * s ≤ H.index * H.index := by
      have h3 : 4 * (s * s) ≤ Q := by omega
      have h4 : Q ≤ 4 * H.index ^ 2 := h1
      nlinarith
    exact Nat.mul_self_le_mul_self_iff.mp this
  refine classBoundT_of_classBoundConst hconst' hmidx ?_
  calc _ ≤ q ^ ((c + 6) * n) := hbound
    _ ≤ m ^ (12 * (c + 6)) := by
        have h1 : q ^ n ≤ m ^ 12 := by
          calc q ^ n ≤ q ^ (2 * (n - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
            _ = Q ^ 2 := by rw [hQ, ← pow_mul, mul_comm]
            _ ≤ (m ^ 6) ^ 2 := Nat.pow_le_pow_left hm6 2
            _ = m ^ 12 := by rw [← pow_mul]
        calc q ^ ((c + 6) * n) = (q ^ n) ^ (c + 6) := by rw [← pow_mul, mul_comm]
          _ ≤ (m ^ 12) ^ (c + 6) := Nat.pow_le_pow_left h1 _
          _ = m ^ (12 * (c + 6)) := by rw [← pow_mul]

end NikolovSegal.MS.PSL
