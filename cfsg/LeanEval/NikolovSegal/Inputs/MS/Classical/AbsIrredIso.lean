module

public import Mathlib
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Classification
public import LeanEval.NikolovSegal.Inputs.MS.Classical.AltPGL
public import LeanEval.NikolovSegal.Inputs.T1APR.LieFacts.OrderBound
public import LeanEval.NikolovSegal.Inputs.Quasisimple.Catalog
public import LeanEval.NikolovSegal.Inputs.APRMS.PSLAbsIrr.SimpleLie
public import LeanEval.NikolovSegal.Inputs.RelComm.Gens.DLiftFactor
public import LeanEval.NikolovSegal.Inputs.MS.Classical.PGLProj
public import LeanEval.NikolovSegal.Inputs.MS.LieMinIndexWeak

/-!
# Counting lists of "type codes" with bounded total dimension

Auxiliary counting for `AbsIrred.isoTypes_L_le_nonabelian`: a non-abelian member
`L = T₁ × ⋯ × T_m` of the absolutely irreducible family has tensor dimensions `d i ≥ 2` with
`∏ d i ≤ n`, hence `∑ d i ≤ n`, and each `T i` is one of `≤ Q^{d i}` groups.  The number of such
data is `≤ (2Q)^n` (`exists_finset_lists`).
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.IsoCount

/-- A list of pairs `(d, j)`, `j < Q^d`, all `d ≥ 2`, with total `∑ d ≤ n`. -/
def ValidList (Q n : ℕ) (l : List (Σ d : ℕ, Fin (Q ^ d))) : Prop :=
  (∀ x ∈ l, 2 ≤ x.1) ∧ (l.map Sigma.fst).sum ≤ n

theorem sum_le_prod {m : ℕ} (d : Fin m → ℕ) (hd : ∀ i, 2 ≤ d i) :
    ∑ i, d i ≤ ∏ i, d i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
    have h1 := ih (fun i => d i.succ) (fun i => hd _)
    have h2 := hd 0
    have h3 : 2 ≤ ∏ i : Fin m, d i.succ ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact Or.inr rfl
      · left
        have : ∀ i : Fin m, 1 ≤ d i.succ := fun i => by have := hd i.succ; omega
        have h0 : (⟨0, hm⟩ : Fin m) ∈ Finset.univ := Finset.mem_univ _
        calc 2 ≤ d (Fin.succ ⟨0, hm⟩) := hd _
          _ ≤ ∏ i : Fin m, d i.succ :=
            Finset.single_le_prod' (fun i _ => this i) h0
    rcases h3 with h3 | rfl
    · nlinarith
    · simp

theorem geom_aux (n : ℕ) : ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 - d) + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Finset.Icc 2 (n + 1 + 1) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h, Finset.sum_insert (by simp)]
    have h2 : ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 + 1 - d) =
        2 * ∑ d ∈ Finset.Icc 2 (n + 1), 2 ^ (n + 1 - d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mem_Icc] at hd
      rw [show n + 1 + 1 - d = (n + 1 - d) + 1 by omega, pow_succ]; ring
    rw [h2]
    simp only [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
    rw [pow_succ]
    omega

/-- All valid lists lie in a finset of size `≤ (2Q)^n`. -/
theorem exists_finset_lists (Q : ℕ) (hQ : 1 ≤ Q) (n : ℕ) :
    ∃ F : Finset (List (Σ d : ℕ, Fin (Q ^ d))),
      (∀ l, ValidList Q n l → l ∈ F) ∧ F.card ≤ (2 * Q) ^ n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ d : ℕ, ∃ G : Finset (List (Σ d : ℕ, Fin (Q ^ d))),
        (2 ≤ d → d ≤ n → (∀ l, ValidList Q (n - d) l → l ∈ G) ∧ G.card ≤ (2 * Q) ^ (n - d)) := by
      intro d
      by_cases h : 2 ≤ d ∧ d ≤ n
      · obtain ⟨G, hG⟩ := ih (n - d) (by omega)
        exact ⟨G, fun _ _ => hG⟩
      · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
    choose G hG using key
    let F : Finset (List (Σ d : ℕ, Fin (Q ^ d))) :=
      insert [] ((Finset.Icc 2 n).biUnion fun d =>
        (Finset.univ : Finset (Fin (Q ^ d))).biUnion fun j =>
          (G d).image (List.cons ⟨d, j⟩))
    refine ⟨F, ?_, ?_⟩
    · rintro (_ | ⟨⟨d, j⟩, l⟩) ⟨h1, h2⟩
      · simp [F]
      · have hd : 2 ≤ d := h1 ⟨d, j⟩ (by simp)
        have hsum : d + (l.map Sigma.fst).sum ≤ n := by simpa using h2
        have hv : ValidList Q (n - d) l :=
          ⟨fun x hx => h1 x (by simp [hx]), by omega⟩
        have := (hG d hd (by omega)).1 l hv
        simp only [F, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_univ,
          true_and, Finset.mem_image]
        exact Or.inr ⟨d, ⟨hd, by omega⟩, j, l, this, rfl⟩
    · have h1 : F.card ≤ 1 + ∑ d ∈ Finset.Icc 2 n, Q ^ d * (2 * Q) ^ (n - d) := by
        refine (Finset.card_insert_le _ _).trans ?_
        rw [add_comm]
        refine Nat.add_le_add_left ?_ _
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun d hd => ?_)
        rw [Finset.mem_Icc] at hd
        refine Finset.card_biUnion_le.trans ?_
        have : ∀ j ∈ (Finset.univ : Finset (Fin (Q ^ d))),
            ((G d).image (List.cons ⟨d, j⟩)).card ≤ (2 * Q) ^ (n - d) := fun j _ =>
          Finset.card_image_le.trans (hG d hd.1 hd.2).2
        refine (Finset.sum_le_sum this).trans ?_
        simp
      refine h1.trans ?_
      -- 1 + ∑_{d=2}^n Q^d (2Q)^(n-d) ≤ (2Q)^n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have e1 : ∀ d ∈ Finset.Icc 2 n, Q ^ d * (2 * Q) ^ (n - d) = Q ^ n * 2 ^ (n - d) := by
        intro d hd
        rw [Finset.mem_Icc] at hd
        rw [mul_pow, show n = d + (n - d) by omega, pow_add Q d (n - d)]
        simp only [Nat.add_sub_cancel_left]
        ring
      rw [Finset.sum_congr rfl e1, ← Finset.mul_sum]
      have e2 := geom_aux (n - 1)
      rw [show n - 1 + 1 = n by omega] at e2
      have hQn : 1 ≤ Q ^ n := Nat.one_le_pow _ _ hQ
      calc 1 + Q ^ n * ∑ d ∈ Finset.Icc 2 n, 2 ^ (n - d)
          ≤ Q ^ n * (∑ d ∈ Finset.Icc 2 n, 2 ^ (n - d) + 1) := by nlinarith
        _ = Q ^ n * 2 ^ (n - 1) := by rw [e2]
        _ ≤ Q ^ n * 2 ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = (2 * Q) ^ n := by rw [mul_pow]; ring

/-- The projective general linear group `PGL_d(K) = GL_d(K) / Z`. -/
abbrev PGLq (d : ℕ) (K : Type) [Field K] : Type :=
  Matrix.GeneralLinearGroup (Fin d) K ⧸ Subgroup.center (Matrix.GeneralLinearGroup (Fin d) K)

theorem pgl_zero_subsingleton (K : Type) [Field K] : Subsingleton (PGLq 0 K) := by
  haveI : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) K) :=
    ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
  infer_instance

/-- **Leaf (alternating).**  An alternating group `A_m` (`m ≥ 5`) embedded in `PGL_d(K)` has
`m ≤ c (d+1)` for a universal `c` (2/3-ranks via `LieC.card_le_pow_of_exponent`, lifted to `GL_d`
through the covering `SL_d → PSL_d`). -/
theorem alternating_degree_le :
    ∃ c : ℕ, ∀ (d : ℕ) (K : Type) [Field K] [Fintype K] (m : ℕ),
      (∃ f : alternatingGroup (Fin m) →* PGLq d K, Function.Injective f) → 5 ≤ m →
        m ≤ c * (d + 1) := by
  refine ⟨13, fun d K _ _ m ⟨f, hf⟩ _ => ?_⟩
  exact (alternating_degree_lt f hf).le

section RankBound

open NikolovSegal.KeyThm.T1 NikolovSegal.KeyThm.T1.LieOrderBound CFSG.Open
  CFSG.HardMathSupport.Solomon.Coordinator

theorem div_ge_aux {g c n e q A : ℕ} (hq : 2 ≤ q) (hg0 : 0 < g) (hg : g ≤ c) (hA : 1 ≤ A)
    (hb : c * 2 ^ n ≤ 2 ^ e) : 2 ^ n ≤ q ^ e * A / g := by
  refine (Nat.le_div_iff_mul_le hg0).2 ?_
  calc 2 ^ n * g ≤ c * 2 ^ n := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hg
    _ ≤ 2 ^ e := hb
    _ ≤ q ^ e := Nat.pow_le_pow_left hq e
    _ = q ^ e * 1 := (mul_one _).symm
    _ ≤ q ^ e * A := Nat.mul_le_mul_left _ hA

theorem prod_sub_pos {q : ℕ} (hq : 2 ≤ q) (a b : ℕ) (ha : 1 ≤ a) (f : ℕ → ℕ) (hf : ∀ i, 1 ≤ i → 0 < f i) :
    1 ≤ ∏ i ∈ Finset.Icc a b, f i :=
  Finset.prod_pos (fun i hi => hf i (by have := (Finset.mem_Icc.1 hi).1; omega))

/-- Exponential lower bound on the order of a group of Lie type, for large rank. -/
theorem rank_le_eight_or_card (i : TauCeti.ValidLieTypeIndex) :
    i.rank ≤ 8 ∨ 2 ^ i.rank ≤ Nat.card i.Group := by
  rw [card_group_eq_formula]
  obtain ⟨d, hd⟩ := i
  have hq2 : 2 ≤ d.fieldOrder := by
    have := fieldOrder_le_card_group ⟨d, hd⟩
    rcases hd' : d.fieldOrder with _ | _ | k
    · have := d.fieldOrder_pos; omega
    · have := d.one_lt_fieldOrder; omega
    · omega
  by_cases hr : d.dynkinType.rank ≤ 8
  · exact Or.inl hr
  right
  have hr' : 9 ≤ d.dynkinType.rank := by omega
  cases d with
  | A n q =>
    have hq : 2 ≤ q.card := q.isPrimePow_card.two_le
    change 9 ≤ n at hr'
    show 2 ^ n ≤ orderA n q.card
    unfold orderA
    refine div_ge_aux hq (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
      (prod_sub_pos hq 2 (n + 1) (by omega) _ (fun i hi => pos_sub hq hi)) ?_
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 * n ≤ n * (n + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    calc (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
  | twistedA n q =>
    have hq : 2 ≤ q.card := q.isPrimePow_card.two_le
    change 9 ≤ n at hr'
    show 2 ^ n ≤ orderTwistedA n q.card
    unfold orderTwistedA
    refine div_ge_aux hq (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
      (prod_sub_pos hq 2 (n + 1) (by omega) _ (fun i hi => ?_)) ?_
    · split_ifs
      · exact pos_sub hq hi
      · omega
    have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 * n ≤ n * (n + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
    calc (n + 1) * 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (2 * n) := by rw [← pow_add]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2
  | B n q | C n q =>
    all_goals
    have hq : 2 ≤ q.card := q.isPrimePow_card.two_le
    change 9 ≤ n at hr'
    show 2 ^ n ≤ orderBC n q.card
    unfold orderBC
    refine div_ge_aux hq (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
      (prod_sub_pos hq 1 n (by omega) _ (fun i hi => pos_sub hq (by omega))) ?_
    calc 2 * 2 ^ n = 2 ^ (n + 1) := by ring
      _ ≤ 2 ^ (n * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  | D n q =>
    have hq : 2 ≤ q.card := q.isPrimePow_card.two_le
    change 9 ≤ n at hr'
    show 2 ^ n ≤ orderD n q.card
    unfold orderD
    rw [mul_assoc]
    refine div_ge_aux hq (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
      (Nat.mul_pos (pos_sub hq (by omega)) (prod_sub_pos hq 1 (n - 1) (by omega) _
        (fun i hi => pos_sub hq (by omega)))) ?_
    calc 4 * 2 ^ n = 2 ^ (n + 2) := by ring
      _ ≤ 2 ^ (n * (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith)
  | twistedD n q =>
    have hq : 2 ≤ q.card := q.isPrimePow_card.two_le
    change 9 ≤ n at hr'
    show 2 ^ n ≤ orderTwistedD n q.card
    unfold orderTwistedD
    rw [mul_assoc]
    refine div_ge_aux hq (Nat.gcd_pos_of_pos_left _ (by omega)) (Nat.gcd_le_left _ (by omega))
      (Nat.mul_pos (by omega) (prod_sub_pos hq 1 (n - 1) (by omega) _
        (fun i hi => pos_sub hq (by omega)))) ?_
    calc 4 * 2 ^ n = 2 ^ (n + 2) := by ring
      _ ≤ 2 ^ (n * (n - 1)) := Nat.pow_le_pow_right (by norm_num) (by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; nlinarith)
  | _ =>
    simp [TauCeti.LieTypeIndex.dynkinType, TauCeti.DynkinType.rank] at hr'

theorem card_pgl_le (d : ℕ) (K : Type) [Field K] [Fintype K] :
    Nat.card (PGLq d K) ≤ Fintype.card K ^ (d * d) := by
  haveI : Finite (Matrix.GeneralLinearGroup (Fin d) K) :=
    Finite.of_injective (fun g => (g : Matrix (Fin d) (Fin d) K)) Units.val_injective
  calc Nat.card (PGLq d K) ≤ Nat.card (Matrix.GeneralLinearGroup (Fin d) K) :=
        Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
    _ ≤ Nat.card (Matrix (Fin d) (Fin d) K) :=
        Nat.card_le_card_of_injective _ Units.val_injective
    _ = Fintype.card K ^ (d * d) := by
        rw [Nat.card_eq_fintype_card]
        show Fintype.card (Fin d → Fin d → K) = _
        simp only [Fintype.card_fun, Fintype.card_fin]; ring

end RankBound

/-- **Leaf (Lie type, rank).**  If a Lie-type group `i.Group` embeds in `PGL_d(K)` then its
rank is `≤ |K|^{c d}`.  (Proved from `|X_r(q')| ≥ 2^r` for `r ≥ 9`, `|PGL_d(K)| ≤ |K|^{d²}`; this
polynomial-in-`|K|^d` form is all that the counting in `lie_indices_le` needs.) -/
theorem lie_embed_rank_le :
    ∃ c : ℕ, ∀ (d : ℕ) (K : Type) [Field K] [Fintype K] (i : TauCeti.ValidLieTypeIndex),
      (∃ f : i.Group →* PGLq d K, Function.Injective f) → i.rank ≤ Fintype.card K ^ (c * d) := by
  refine ⟨3, fun d K _ _ i ⟨f, hf⟩ => ?_⟩
  set Q := Fintype.card K with hQ
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  haveI : Finite (PGLq d K) := by
    haveI : Finite (Matrix.GeneralLinearGroup (Fin d) K) :=
      Finite.of_injective (fun g => (g : Matrix (Fin d) (Fin d) K)) Units.val_injective
    infer_instance
  have hG : Nat.card i.Group ≤ Q ^ (d * d) :=
    (Nat.card_le_card_of_injective f hf).trans (card_pgl_le d K)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 := NikolovSegal.KeyThm.T1.fieldOrder_le_card_group i
    have h2 : 1 < i.fieldOrder := i.1.one_lt_fieldOrder
    simp at hG
    omega
  rcases rank_le_eight_or_card i with h8 | h
  · calc i.rank ≤ 8 := h8
      _ ≤ 2 ^ (3 * d) := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ Q ^ (3 * d) := Nat.pow_le_pow_left hQ2 _
  · have h3 : 2 ^ i.rank ≤ 2 ^ (Q * (d * d)) := by
      calc 2 ^ i.rank ≤ Q ^ (d * d) := h.trans hG
        _ ≤ (2 ^ Q) ^ (d * d) :=
          Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
        _ = 2 ^ (Q * (d * d)) := by rw [← pow_mul]
    have h4 := (Nat.pow_le_pow_iff_right (by norm_num)).1 h3
    have hdQ : d ≤ Q ^ d := by
      calc d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
        _ ≤ Q ^ d := Nat.pow_le_pow_left hQ2 _
    calc i.rank ≤ Q * (d * d) := h4
      _ ≤ Q * (Q ^ d * Q ^ d) := by gcongr
      _ = Q ^ (2 * d + 1) := by rw [← pow_add, ← pow_succ']; ring_nf
      _ ≤ Q ^ (3 * d) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Leaf (Lie type, field).**  If a Lie-type group `i.Group` embeds in `PGL_d(K)` then its
field order is `q' ≤ |K|^{c d}` (a torus element of order `≳ q'` prime to `char`, versus orders of
semisimple elements of `PGL_d(K)`, which divide `|K|^j - 1` with `j ≤ d`). -/
theorem lie_embed_fieldOrder_le :
    ∃ c : ℕ, ∀ (d : ℕ) (K : Type) [Field K] [Fintype K] (i : TauCeti.ValidLieTypeIndex),
      (∃ f : i.Group →* PGLq d K, Function.Injective f) →
        i.fieldOrder ≤ Fintype.card K ^ (c * d) := by
  refine ⟨50, fun d K _ _ i ⟨f, hf⟩ => ?_⟩
  obtain ⟨hfin, hsimp, hnab⟩ := NikolovSegal.Quasisimple.lie_isNonabSimple i
  haveI := hfin
  haveI := hsimp
  obtain ⟨H, hH, hidx⟩ := exists_proper_index_le_card_pow d K f hf
  obtain ⟨m, -, hmin, hq⟩ := NikolovSegal.MS.exists_uniform_minIndex_lie i hnab (MulEquiv.refl _)
  have hm : m ≤ Fintype.card K ^ d := (hmin H hH).trans hidx
  have h1 : i.fieldOrder ≤ i.fieldOrder ^ (NikolovSegal.T1.untwistedRank i.1 + 1) :=
    Nat.le_self_pow (by omega) _
  calc i.fieldOrder ≤ _ := h1
    _ ≤ m ^ 50 := hq
    _ ≤ (Fintype.card K ^ d) ^ 50 := Nat.pow_le_pow_left hm _
    _ = Fintype.card K ^ (50 * d) := by rw [← pow_mul]; ring_nf

open TauCeti in
/-- Injective numerical key of a Lie-type index: constructor tag, rank parameter, prime, exponent. -/
def lieKey : LieTypeIndex → ℕ × ℕ × ℕ × ℕ
  | .A n q => (0, n, q.p, q.exponent)
  | .twistedA n q => (1, n, q.p, q.exponent)
  | .B n q => (2, n, q.p, q.exponent)
  | .C n q => (3, n, q.p, q.exponent)
  | .D n q => (4, n, q.p, q.exponent)
  | .twistedD n q => (5, n, q.p, q.exponent)
  | .E6 q => (6, 0, q.p, q.exponent)
  | .E7 q => (7, 0, q.p, q.exponent)
  | .E8 q => (8, 0, q.p, q.exponent)
  | .F4 q => (9, 0, q.p, q.exponent)
  | .G2 q => (10, 0, q.p, q.exponent)
  | .twistedE6 q => (11, 0, q.p, q.exponent)
  | .trialityD4 q => (12, 0, q.p, q.exponent)
  | .suzuki m => (13, m, 0, 0)
  | .reeG2 m => (14, m, 0, 0)
  | .reeF4 m => (15, m, 0, 0)
  | .tits => (16, 0, 0, 0)

open TauCeti in
theorem primePower_ext_iff' (q q' : PrimePower) :
    q = q' ↔ q.p = q'.p ∧ q.exponent = q'.exponent := by
  cases q; cases q'; simp

open TauCeti in
theorem lieKey_injective : Function.Injective lieKey := by
  intro a b h
  cases a <;> cases b <;> simp_all [lieKey, primePower_ext_iff']

open TauCeti in
theorem primePower_le {q : PrimePower} {M : ℕ} (h : q.p ^ q.exponent ≤ M) : q.p ≤ M ∧ q.exponent ≤ M := by
  have hp := q.prime_p.two_le
  have he := q.exponent_pos
  have h1 : q.p ≤ q.p ^ q.exponent := by
    calc q.p = q.p ^ 1 := (pow_one _).symm
      _ ≤ q.p ^ q.exponent := Nat.pow_le_pow_right (by omega) he
  have h2 : q.exponent < q.p ^ q.exponent := by
    exact Nat.lt_pow_self (by omega)
  omega

open TauCeti in
theorem lieKey_le (i : ValidLieTypeIndex) {R M : ℕ} (hR : i.rank ≤ R) (hM : i.fieldOrder ≤ M) :
    (lieKey i.1).1 ≤ 16 ∧ (lieKey i.1).2.1 ≤ R + M ∧ (lieKey i.1).2.2.1 ≤ R + M ∧
      (lieKey i.1).2.2.2 ≤ R + M := by
  obtain ⟨i, hi⟩ := i
  replace hR : i.dynkinType.rank ≤ R := hR
  replace hM : i.fieldOrder ≤ M := hM
  have hpow : ∀ m : ℕ, m ≤ 2 ^ (2 * m + 1) := fun m =>
    (Nat.lt_two_pow_self (n := m)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpow3 : ∀ m : ℕ, m ≤ 3 ^ (2 * m + 1) := fun m =>
    (Nat.lt_two_pow_self (n := m)).le.trans
      ((Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  cases i <;> simp [lieKey, LieTypeIndex.dynkinType, DynkinType.rank] at hR hM ⊢ <;>
    first
    | (have := primePower_le hM; omega)
    | (rename_i m; have := hpow m; omega)
    | (rename_i m; have := hpow3 m; omega)
    | omega

open TauCeti in
theorem two_le_fieldOrder (i : ValidLieTypeIndex) : 2 ≤ i.fieldOrder := by
  rw [i.fieldOrder_eq_characteristic_pow]
  have hp := i.characteristic_prime.two_le
  have he := i.fieldExponent_pos
  calc 2 ≤ i.characteristic := hp
    _ = i.characteristic ^ 1 := (pow_one _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) he

open TauCeti in
/-- The Lie-type indices with rank `≤ R` and field order `≤ M` form a finset of size
`≤ 17 (R + M + 1)^3`. -/
theorem exists_finset_lie_indices (R M : ℕ) :
    ∃ S : Finset ValidLieTypeIndex, S.card ≤ 17 * (R + M + 1) ^ 3 ∧
      ∀ i : ValidLieTypeIndex, i.rank ≤ R → i.fieldOrder ≤ M → i ∈ S := by
  classical
  set N := R + M
  let F : Finset (ℕ × ℕ × ℕ × ℕ) :=
    Finset.range 17 ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1)
  have hF : F.card = 17 * (N + 1) ^ 3 := by
    simp only [F, Finset.card_product, Finset.card_range]; ring
  let T : Set ValidLieTypeIndex := {i | i.rank ≤ R ∧ i.fieldOrder ≤ M}
  have hmaps : Set.MapsTo (fun i : ValidLieTypeIndex => lieKey i.1) T (F : Set _) := by
    intro i hi
    obtain ⟨a, b, c, d⟩ := lieKey_le i hi.1 hi.2
    simp only [F, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega
  have hinj : Set.InjOn (fun i : ValidLieTypeIndex => lieKey i.1) T := fun a _ b _ h =>
    Subtype.ext (lieKey_injective h)
  have hfin : T.Finite := Set.Finite.of_injOn hmaps hinj (Finset.finite_toSet F)
  refine ⟨hfin.toFinset, ?_, fun i h1 h2 => by simpa [T] using And.intro h1 h2⟩
  rw [← hF]
  refine Finset.card_le_card_of_injOn (fun i : ValidLieTypeIndex => lieKey i.1) ?_ ?_
  · intro i hi
    exact hmaps (by simpa [T] using hi)
  · intro a ha b hb h
    exact hinj (by simpa [T] using ha) (by simpa [T] using hb) h

/-- **Lie-type indices embeddable in `PGL_d(K)`** form a set of size `≤ |K|^{c d}`
(from the rank and field-order leaves `lie_embed_rank_le`, `lie_embed_fieldOrder_le`). -/
theorem lie_indices_le :
    ∃ c : ℕ, ∀ (d : ℕ) (K : Type) [Field K] [Fintype K],
      ∃ S : Finset TauCeti.ValidLieTypeIndex, S.card ≤ Fintype.card K ^ (c * d) ∧
        ∀ i : TauCeti.ValidLieTypeIndex, (∃ f : i.Group →* PGLq d K, Function.Injective f) →
          i ∈ S := by
  obtain ⟨c1, h1⟩ := lie_embed_rank_le
  obtain ⟨c2, h2⟩ := lie_embed_fieldOrder_le
  refine ⟨3 * (c1 + c2) + 9, fun d K _ _ => ?_⟩
  set Q := Fintype.card K with hQ
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  by_cases hd : d = 0
  · subst hd
    refine ⟨∅, by simp, fun i hi => ?_⟩
    have := h2 0 K i hi
    have := two_le_fieldOrder i
    simp at *
    omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨S, hS, hS'⟩ := exists_finset_lie_indices (Q ^ (c1 * d)) (Q ^ (c2 * d))
  refine ⟨S, ?_, fun i hi => hS' i (h1 d K i hi) (h2 d K i hi)⟩
  refine hS.trans ?_
  set X := Q ^ ((c1 + c2) * d) with hX
  have hQ1 : 1 ≤ Q := by omega
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hR : Q ^ (c1 * d) ≤ X := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hM : Q ^ (c2 * d) ≤ X := Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hN : Q ^ (c1 * d) + Q ^ (c2 * d) + 1 ≤ 3 * X := by omega
  have h9 : 17 ≤ Q ^ 9 := by
    calc 17 ≤ 2 ^ 9 := by norm_num
      _ ≤ Q ^ 9 := Nat.pow_le_pow_left hQ2 _
  have h9d : Q ^ 9 ≤ Q ^ (9 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 17 * (Q ^ (c1 * d) + Q ^ (c2 * d) + 1) ^ 3 ≤ 17 * (3 * X) ^ 3 := by gcongr
    _ = 459 * X ^ 3 := by ring
    _ ≤ Q ^ (9 * d) * X ^ 3 := by
        have : 459 ≤ Q ^ 9 := by
          calc 459 ≤ 2 ^ 9 := by norm_num
            _ ≤ Q ^ 9 := Nat.pow_le_pow_left hQ2 _
        exact Nat.mul_le_mul_right _ (this.trans h9d)
    _ = Q ^ ((3 * (c1 + c2) + 9) * d) := by
        rw [hX, ← pow_mul, ← pow_add]; congr 1; ring

theorem card_partition_le_two_pow (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ (Nat.Partition.ofComposition_surj)
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)

theorem classNumber_perm_le (m : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin m))) ≤ 2 ^ m := by
  classical
  let f : ConjClasses (Equiv.Perm (Fin m)) → Nat.Partition (Fintype.card (Fin m)) :=
    Quotient.lift (fun σ => σ.partition) (fun a b h => Equiv.Perm.partition_eq_of_isConj.mp h)
  have hf : Function.Injective f := by
    intro a b
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective a
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective b
    intro h
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (Equiv.Perm.partition_eq_of_isConj.mpr h)
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card (α := Nat.Partition _)] at this
  have h2 := card_partition_le_two_pow (Fintype.card (Fin m))
  simp only [Fintype.card_fin] at this h2
  exact this.trans h2

theorem classNumber_alternating_le_two_mul (m : ℕ) (hm : 2 ≤ m) :
    Nat.card (ConjClasses (alternatingGroup (Fin m))) ≤
      2 * Nat.card (ConjClasses (Equiv.Perm (Fin m))) := by
  classical
  set s : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ with hs
  have hsign : Equiv.Perm.sign s = -1 := by
    rw [hs, Equiv.Perm.sign_swap]
    intro h; simpa [Fin.ext_iff] using h
  let conjA : alternatingGroup (Fin m) → alternatingGroup (Fin m) := fun x =>
    ⟨s * x * s⁻¹, by
      have := x.2
      rw [Equiv.Perm.mem_alternatingGroup] at this ⊢
      simp [Equiv.Perm.sign_mul, this]⟩
  let rep : ConjClasses (Equiv.Perm (Fin m)) → alternatingGroup (Fin m) := fun c =>
    if h : ∃ x : alternatingGroup (Fin m), ConjClasses.mk (x : Equiv.Perm (Fin m)) = c
    then h.choose else 1
  let G : ConjClasses (Equiv.Perm (Fin m)) × Bool → ConjClasses (alternatingGroup (Fin m)) :=
    fun p => if p.2 then ConjClasses.mk (rep p.1) else ConjClasses.mk (conjA (rep p.1))
  have hG : Function.Surjective G := by
    intro c
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective c
    have hex : ∃ x : alternatingGroup (Fin m),
        ConjClasses.mk (x : Equiv.Perm (Fin m)) = ConjClasses.mk (y : Equiv.Perm (Fin m)) :=
      ⟨y, rfl⟩
    have hr : ConjClasses.mk ((rep (ConjClasses.mk (y : Equiv.Perm (Fin m))) :
        alternatingGroup (Fin m)) : Equiv.Perm (Fin m)) =
        ConjClasses.mk (y : Equiv.Perm (Fin m)) := by
      simp only [rep, dif_pos hex]; exact hex.choose_spec
    set x0 := rep (ConjClasses.mk (y : Equiv.Perm (Fin m)))
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hr)
    by_cases h1 : Equiv.Perm.sign g = 1
    · refine ⟨(ConjClasses.mk (y : Equiv.Perm (Fin m)), true), ?_⟩
      show ConjClasses.mk x0 = _
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨⟨g, by simpa [Equiv.Perm.mem_alternatingGroup] using h1⟩, ?_⟩
      exact Subtype.ext hg
    · refine ⟨(ConjClasses.mk (y : Equiv.Perm (Fin m)), false), ?_⟩
      show ConjClasses.mk (conjA x0) = _
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      have h2 : Equiv.Perm.sign g = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
        · exact absurd h h1
        · exact h
      refine ⟨⟨g * s⁻¹, by
        simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, h2, hsign]⟩, ?_⟩
      apply Subtype.ext
      show g * s⁻¹ * (s * x0 * s⁻¹) * (g * s⁻¹)⁻¹ = y
      rw [← hg]; group
  have := Nat.card_le_card_of_surjective G hG
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  linarith

/-- **Leaf (class number of alternating groups).**  `k(A_m) ≤ 2^{c m}` (`k(A_m) ≤ 2 p(m)`,
`p(m) ≤ 2^m`). -/
theorem alternating_classNumber_le :
    ∃ c : ℕ, ∀ m : ℕ, 5 ≤ m →
      Nat.card (ConjClasses (alternatingGroup (Fin m))) ≤ 2 ^ (c * m) := by
  refine ⟨2, fun m hm => ?_⟩
  have h1 := classNumber_alternating_le_two_mul m (by omega)
  have h2 := classNumber_perm_le m
  calc _ ≤ 2 * 2 ^ m := h1.trans (Nat.mul_le_mul_left _ h2)
    _ = 2 ^ (m + 1) := by ring
    _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ (2 * m) := rfl

/-- Every element of `GL_d(K)` (`K` finite) has order `≤ |K|^d`: its powers lie in the span of
`1, g, …, g^{d-1}` (Cayley–Hamilton), a set of size `≤ |K|^d`. -/
theorem orderOf_gl_le (d : ℕ) (K : Type) [Field K] [Fintype K]
    (g : Matrix.GeneralLinearGroup (Fin d) K) : orderOf g ≤ Fintype.card K ^ d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · haveI : Subsingleton (Matrix.GeneralLinearGroup (Fin 0) K) :=
      ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    have : g = 1 := Subsingleton.elim _ _
    simp [this]
  set M : Matrix (Fin d) (Fin d) K := (g : Matrix (Fin d) (Fin d) K) with hM
  have hex : ∀ k : ℕ, ∃ r : Fin d → K, ∑ i : Fin d, r i • M ^ (i : ℕ) = M ^ k := by
    intro k
    set p := M.charpoly with hp
    have hmon : p.Monic := Matrix.charpoly_monic M
    have hdeg : p.natDegree = d := by
      rw [hp, Matrix.charpoly_natDegree_eq_dim]; simp
    have hlt : ((Polynomial.X : Polynomial K) ^ k %ₘ p).natDegree < d := by
      by_cases h0 : (Polynomial.X : Polynomial K) ^ k %ₘ p = 0
      · rw [h0]; simpa using hd
      · rw [Polynomial.natDegree_lt_iff_degree_lt h0]
        have := Polynomial.degree_modByMonic_lt ((Polynomial.X : Polynomial K) ^ k) hmon
        rwa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg] at this
    refine ⟨fun i => ((Polynomial.X : Polynomial K) ^ k %ₘ p).coeff i, ?_⟩
    have h1 : Polynomial.aeval M ((Polynomial.X : Polynomial K) ^ k) = M ^ k := by simp
    have h2 : Polynomial.aeval M p = 0 := Matrix.aeval_self_charpoly M
    have h3 := Polynomial.modByMonic_add_div ((Polynomial.X : Polynomial K) ^ k) p
    have h4 : Polynomial.aeval M ((Polynomial.X : Polynomial K) ^ k %ₘ p) = M ^ k := by
      have := congrArg (Polynomial.aeval M) h3
      simpa [h2, h1] using this
    rw [← h4, Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range (fun i => _)]
  choose r hr using hex
  have hinj : Function.Injective (fun k : Fin (orderOf g) => r k) := by
    intro a b hab
    simp only at hab
    have h : M ^ (a : ℕ) = M ^ (b : ℕ) := by rw [← hr a, ← hr b, hab]
    have h' : g ^ (a : ℕ) = g ^ (b : ℕ) := Units.ext (by simpa [hM] using h)
    exact Fin.ext (pow_injOn_Iio_orderOf a.2 b.2 h')
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

/-- Elements of `PGL_d(K)` have order `≤ |K|^d`. -/
theorem orderOf_pgl_le (d : ℕ) (K : Type) [Field K] [Fintype K] (x : PGLq d K) :
    orderOf x ≤ Fintype.card K ^ d := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  haveI : Finite (Matrix.GeneralLinearGroup (Fin d) K) :=
    Finite.of_injective (fun g => (g : Matrix (Fin d) (Fin d) K)) Units.val_injective
  exact (Nat.le_of_dvd (orderOf_pos g) (orderOf_map_dvd (QuotientGroup.mk' _) g)).trans
    (orderOf_gl_le d K g)

open TauCeti in
/-- Lie rank of the (untwisted) group underlying a Lie-type index; `1` for Suzuki/Ree/Tits.
(Same as `NikolovSegal.T1.untwistedRank`.) -/
def lieRank : LieTypeIndex → ℕ
  | .A r _ | .twistedA r _ | .B r _ | .C r _ | .D r _ | .twistedD r _ => r
  | .E6 _ | .twistedE6 _ => 6
  | .E7 _ => 7
  | .E8 _ => 8
  | .F4 _ | .trialityD4 _ => 4
  | .G2 _ => 2
  | .suzuki _ | .reeG2 _ | .reeF4 _ | .tits => 1

open TauCeti in
private theorem rank_le_lieRank_add (i : ValidLieTypeIndex) : i.rank ≤ lieRank i.1 + 3 := by
  obtain ⟨d, hd⟩ := i
  show d.dynkinType.rank ≤ _
  cases d <;> simp [LieTypeIndex.dynkinType, DynkinType.rank, lieRank]

open TauCeti in
private theorem one_le_lieRank (i : ValidLieTypeIndex) : 1 ≤ lieRank i.1 := by
  obtain ⟨d, hd⟩ := i
  have hd' := ((LieTypeIndex.valid_iff _).mp hd).1
  cases d <;> simp_all [lieRank, LieTypeIndex.inStandardRange_iff] <;> omega

open TauCeti in
theorem finite_small_index :
    ∃ S : Finset ValidLieTypeIndex, ∀ i : ValidLieTypeIndex,
      i.1.fieldOrder ^ lieRank i.1 ≤ 27 → i ∈ S := by
  obtain ⟨S, -, hS⟩ := exists_finset_lie_indices 30 27
  refine ⟨S, fun i hi => hS i ?_ ?_⟩
  · have h1 : lieRank i.1 < 2 ^ lieRank i.1 := Nat.lt_two_pow_self
    have h2 : 2 ^ lieRank i.1 ≤ i.1.fieldOrder ^ lieRank i.1 :=
      Nat.pow_le_pow_left (two_le_fieldOrder i) _
    have := rank_le_lieRank_add i
    omega
  · exact (Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (one_le_lieRank i)) _).trans hi

theorem card_conjClasses_le_of_mulEquiv {A B : Type} [Group A] [Group B] [Finite A]
    (e : A ≃* B) : Nat.card (ConjClasses B) ≤ Nat.card (ConjClasses A) :=
  haveI : Finite (ConjClasses A) := Finite.of_surjective _ ConjClasses.mk_surjective
  Nat.card_le_card_of_surjective (ConjClasses.map e.toMonoidHom)
    (ConjClasses.map_surjective e.surjective)

/-- **Non-abelian finite simple groups embeddable in `PGL_d(K)`** fall into `≤ |K|^{c d}`
isomorphism types (from CFSG: sporadic, alternating, Lie type). -/
theorem exists_simple_types (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ (d : ℕ) (K : Type) [Field K] [Fintype K],
      ∃ G : Fin (Fintype.card K ^ (c * d)) → GrpCat.{0},
        ∀ (T : Type) [Group T] [Finite T], IsSimpleGroup T → ¬ IsMulCommutative T →
          (∃ f : T →* PGLq d K, Function.Injective f) → ∃ j, Nonempty (T ≃* G j) := by
  classical
  obtain ⟨c1, h1⟩ := alternating_degree_le
  obtain ⟨c2, h2⟩ := lie_indices_le
  refine ⟨(2 * c1 + 1) + c2 + 5 + 2, fun d K _ _ => ?_⟩
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  by_cases hd : d = 0
  · subst hd
    refine ⟨fun _ => GrpCat.of PUnit, fun T _ _ hs hn ⟨f, hf⟩ => ?_⟩
    haveI := pgl_zero_subsingleton K
    haveI : Subsingleton T := hf.subsingleton
    exact absurd ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩ hn
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
  obtain ⟨S, hS, hS'⟩ := h2 d K
  -- the finset of candidates
  let A : Finset TauCeti.CFSGIndex :=
    ((Finset.range (c1 * (d + 1) + 1)).attach.image fun m =>
      if h : 5 ≤ m.1 then TauCeti.CFSGIndex.alternating m.1 h
      else TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.M11)
  let U : Finset TauCeti.CFSGIndex :=
    A ∪ S.image TauCeti.CFSGIndex.lie ∪ Finset.univ.image TauCeti.CFSGIndex.sporadic
  have hUne : U.Nonempty := ⟨TauCeti.CFSGIndex.sporadic TauCeti.SporadicName.M11, by simp [U]⟩
  have hpow : ∀ n : ℕ, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  have hqp : ∀ a b : ℕ, a ≤ b → q ^ a ≤ q ^ b := fun a b h => Nat.pow_le_pow_right (by omega) h
  have h2q : ∀ n : ℕ, 2 ^ n ≤ q ^ n := fun n => Nat.pow_le_pow_left hq2 n
  have hA : A.card ≤ q ^ ((2 * c1 + 1) * d) := by
    refine Finset.card_image_le.trans ?_
    simp only [Finset.card_attach, Finset.card_range]
    calc c1 * (d + 1) + 1 ≤ 2 ^ ((2 * c1 + 1) * d) := by
          have : c1 * (d + 1) + 1 ≤ (2 * c1 + 1) * d + 1 := by nlinarith
          exact (Nat.succ_le_of_lt (hpow _)).trans' this |>.trans' le_rfl
      _ ≤ _ := h2q _
  have hSp : (Finset.univ.image TauCeti.CFSGIndex.sporadic).card ≤ q ^ (5 * d) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, TauCeti.card_sporadicName]
    calc 26 ≤ 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (5 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := h2q _
  have hLi : (S.image TauCeti.CFSGIndex.lie).card ≤ q ^ (c2 * d) :=
    Finset.card_image_le.trans hS
  have hU : U.card ≤ q ^ (((2 * c1 + 1) + c2 + 5 + 2) * d) := by
    have h3 : U.card ≤ A.card + (S.image TauCeti.CFSGIndex.lie).card +
        (Finset.univ.image TauCeti.CFSGIndex.sporadic).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have e1 := hqp ((2 * c1 + 1) * d) (((2 * c1 + 1) + c2 + 5) * d) (by nlinarith)
    have e2 := hqp (c2 * d) (((2 * c1 + 1) + c2 + 5) * d) (by nlinarith)
    have e3 := hqp (5 * d) (((2 * c1 + 1) + c2 + 5) * d) (by nlinarith)
    have e4 : 3 * q ^ (((2 * c1 + 1) + c2 + 5) * d) ≤
        q ^ (((2 * c1 + 1) + c2 + 5 + 2) * d) := by
      have : q ^ (((2 * c1 + 1) + c2 + 5 + 2) * d) =
          q ^ (((2 * c1 + 1) + c2 + 5) * d) * q ^ (2 * d) := by
        rw [← pow_add]; congr 1; ring
      rw [this]
      have : 3 ≤ q ^ (2 * d) :=
        calc 3 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * d) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ _ := h2q _
      nlinarith
    omega
  let g : Fin (q ^ (((2 * c1 + 1) + c2 + 5 + 2) * d)) → TauCeti.CFSGIndex := fun j =>
    if h : j.1 < U.card then (U.equivFin.symm ⟨j.1, h⟩).1 else hUne.choose
  have hg : ∀ i ∈ U, ∃ j, g j = i := by
    intro i hi
    let k := U.equivFin ⟨i, hi⟩
    refine ⟨⟨k.1, k.2.trans_le hU⟩, ?_⟩
    simp [g, k]
  refine ⟨fun j => GrpCat.of (g j).Group, fun T _ _ hs hn hemb => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := TauCeti.classificationStatement_iff.mp hCFSG T
  obtain ⟨f, hf⟩ := hemb
  have hiU : i ∈ U := by
    cases i with
    | cyclic p hp =>
      exfalso; apply hn
      exact ⟨⟨fun a b => e.injective (by simp [map_mul, mul_comm])⟩⟩
    | alternating m hm =>
      have hinj : Function.Injective (f.comp e.symm.toMonoidHom) := hf.comp e.symm.injective
      have := h1 d K m ⟨f.comp e.symm.toMonoidHom, hinj⟩ hm
      simp only [U, A, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and]
      left; left
      refine ⟨⟨m, Finset.mem_range.mpr (by omega)⟩, ?_⟩
      simp [hm]
    | lie i' =>
      have hinj : Function.Injective (f.comp e.symm.toMonoidHom) := hf.comp e.symm.injective
      have := hS' i' ⟨f.comp e.symm.toMonoidHom, hinj⟩
      simp only [U, Finset.mem_union, Finset.mem_image]
      left; right
      exact ⟨i', this, rfl⟩
    | sporadic n => simp [U]
  obtain ⟨j, hj⟩ := hg i hiU
  subst hj
  exact ⟨j, ⟨e⟩⟩

/-- Reindexing a dependent product of groups along an equivalence of index types. -/
def piCongrLeftMul {ι ι' : Type*} (H : ι' → Type*) [∀ j, Mul (H j)] (e : ι ≃ ι') :
    (∀ i, H (e i)) ≃* ∀ j, H j :=
  { Equiv.piCongrLeft H e with
    map_mul' := fun a b => by
      funext j
      obtain ⟨i, rfl⟩ := e.surjective j
      simp [Equiv.piCongrLeft_apply_apply] }

/-- **Codes for products of simple groups.**  A finite family of codes with `≤ |K|^{c n}` members,
each giving a group, such that every product `∏ T i` of non-abelian simple groups `T i ↪ PGL_{d i}(K)`
with `d i ≥ 2`, `∏ d i ≤ n` is isomorphic to the group of some code. -/
theorem exists_codes (hCFSG : TauCeti.ClassificationStatement.{0}) :
    ∃ c : ℕ, ∀ (n : ℕ) (K : Type) [Field K] [Fintype K],
      ∃ (Code : Type) (_ : Finite Code) (G : Code → GrpCat.{0}),
        Nat.card Code ≤ Fintype.card K ^ (c * n) ∧
        ∀ (m : ℕ) (T : Fin m → Type) [∀ i, Group (T i)] [∀ i, Finite (T i)],
          (∀ i, IsSimpleGroup (T i)) → (∀ i, ¬ IsMulCommutative (T i)) →
          ∀ d : Fin m → ℕ, (∀ i, 2 ≤ d i) → ∏ i, d i ≤ n →
          (∀ i, ∃ f : T i →* PGLq (d i) K, Function.Injective f) →
          ∃ x : Code, Nonempty ((∀ i, T i) ≃* G x) := by
  classical
  obtain ⟨c0, h0⟩ := exists_simple_types hCFSG
  refine ⟨c0 + 1, fun n K _ _ => ?_⟩
  set q := Fintype.card K with hq
  have hq1 : 1 ≤ q := Fintype.card_pos
  set Q := q ^ c0 with hQ
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ hq1
  choose G0 hG0 using fun d => h0 d K
  have hcast : ∀ d, Q ^ d = q ^ (c0 * d) := fun d => by rw [hQ, ← pow_mul]
  let G1 : (x : Σ d : ℕ, Fin (Q ^ d)) → GrpCat.{0} := fun x =>
    G0 x.1 (Fin.cast (hcast x.1) x.2)
  obtain ⟨F, hF, hFc⟩ := exists_finset_lists Q hQ1 n
  let Code := {l : List (Σ d : ℕ, Fin (Q ^ d)) // ValidList Q n l}
  haveI : Finite Code := Finite.of_injective (fun l : Code => (⟨l.1, hF _ l.2⟩ : F))
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
  refine ⟨Code, inferInstance, fun l => GrpCat.of (∀ k : Fin l.1.length, G1 (l.1.get k)), ?_, ?_⟩
  · have h1 : Nat.card Code ≤ F.card := by
      have := Nat.card_le_card_of_injective (fun l : Code => (⟨l.1, hF _ l.2⟩ : F))
        (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))
      simpa using this
    refine h1.trans (hFc.trans ?_)
    have : 2 * Q ≤ q ^ (c0 + 1) := by
      rw [pow_succ, hQ]
      have : 2 ≤ q := Fintype.one_lt_card
      nlinarith [Nat.one_le_pow c0 q hq1]
    calc (2 * Q) ^ n ≤ (q ^ (c0 + 1)) ^ n := Nat.pow_le_pow_left this n
      _ = q ^ ((c0 + 1) * n) := (pow_mul _ _ _).symm
  · intro m T _ _ hs hn d hd hprod hemb
    have hj := fun i => hG0 (d i) (T i) (hs i) (hn i) (hemb i)
    choose j hj using hj
    let e : ∀ i, T i ≃* G1 ⟨d i, Fin.cast (hcast (d i)).symm (j i)⟩ := fun i => (hj i).some
    let f : Fin m → Σ d : ℕ, Fin (Q ^ d) := fun i => ⟨d i, Fin.cast (hcast (d i)).symm (j i)⟩
    have hvalid : ValidList Q n (List.ofFn f) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hd i
      · rw [List.map_ofFn, List.sum_ofFn]
        exact (sum_le_prod d hd).trans hprod
    have hG : ∀ x y : (Σ d : ℕ, Fin (Q ^ d)), x = y → Nonempty (G1 x ≃* G1 y) := by
      rintro x _ rfl; exact ⟨MulEquiv.refl _⟩
    refine ⟨⟨List.ofFn f, hvalid⟩, ⟨?_⟩⟩
    refine (MulEquiv.piCongrRight e).trans ?_
    refine (MulEquiv.piCongrRight fun i => (hG _ _ ?_).some).trans
      (piCongrLeftMul (fun k : Fin (List.ofFn f).length => G1 ((List.ofFn f).get k))
        (finCongr (List.length_ofFn).symm))
    simp [f]

end NikolovSegal.MS.PSL.IsoCount
