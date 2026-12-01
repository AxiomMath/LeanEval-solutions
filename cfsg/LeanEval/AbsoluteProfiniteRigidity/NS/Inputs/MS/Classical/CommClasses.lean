module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesDefs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesData
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.MS.Classical.CommClassesConj

/-!
# Orbit count for commutants of semisimple matrix sets

For a set `S` of `n × n` matrices over a finite field `K` such that `K^n` is a semisimple module
over the algebra `B = K[S]`, the conjugacy class of the commutant `C = End_B(K^n)` under `GL_n(K)`
is determined by the *simple-module data* `simpleData S : ℕ × ℕ × ℕ → ℕ`, recording for each
triple `(d, e, μ)` the number of isomorphism classes of simple `B`-submodules `T` of `K^n` with
`dim T = d`, `dim End_B T = e` and multiplicity `μ` (`dim Hom_B(T, K^n) / e`).
Sorried sub-lemmas (each with its own task):
* `dataSet_card` : the set `dataSet n` of admissible data has `≤ 6^n` elements;
* `simpleData_mem_dataSet` : the data of a semisimple `S` is admissible
  (`Σ d μ = n`, `e ∣ d`);
* `exists_conj_of_simpleData_eq` : equal data ⇒ commutants are `GL_n`-conjugate.
-/

@[expose] public section

namespace NikolovSegal.MS.PSL.CommClasses

open Matrix Module

variable {n : ℕ} {K : Type} [Field K]

/-- Admissible triples. -/
def GoodTriple (t : ℕ × ℕ × ℕ) : Prop := 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.2.1 ∣ t.1

/-- Weight of a triple. -/
def tripleWeight (t : ℕ × ℕ × ℕ) : ℕ := t.1 * t.2.2

lemma geometric_aux (n : ℕ) :
    ∑ j ∈ Finset.range n, 3 ^ (j + 1) * 6 ^ (n - (j + 1)) + 3 ^ n = 6 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : ∑ j ∈ Finset.range n, 3 ^ (j + 1) * 6 ^ (n + 1 - (j + 1)) =
        6 * ∑ j ∈ Finset.range n, 3 ^ (j + 1) * 6 ^ (n - (j + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      have : n + 1 - (j + 1) = (n - (j + 1)) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [this]
    simp only [Nat.sub_self, pow_zero, mul_one, pow_succ] at *
    omega

lemma sq_le_three_pow (m : ℕ) : m * m ≤ 3 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.lt_or_ge m 3 with h | h
    · obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals norm_num
    · rw [pow_succ]; nlinarith

lemma exists_cover (n : ℕ) : ∃ F : Finset (Multiset (ℕ × ℕ × ℕ)), F.card ≤ 6 ^ n ∧
    ∀ M : Multiset (ℕ × ℕ × ℕ), (∀ t ∈ M, GoodTriple t) → (M.map tripleWeight).sum = n →
      M ∈ F := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  choose! Fam hc hm using ih
  rcases n.eq_zero_or_pos with rfl | hn
  · refine ⟨{0}, by simp, fun M hM hw => ?_⟩
    rw [Multiset.sum_eq_zero_iff] at hw
    have : M = 0 := by
      by_contra h
      obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero h
      have := hw _ (Multiset.mem_map_of_mem _ ht)
      obtain ⟨h1, -, h3, -⟩ := hM t ht
      simp only [tripleWeight] at this
      exact absurd this (Nat.mul_pos h1 h3).ne'
    simp [this]
  · let Tm : ℕ → Finset (ℕ × ℕ × ℕ) := fun m =>
      (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).image fun p => (p.1, p.2, m / p.1)
    refine ⟨(Finset.range n).biUnion fun j =>
      ((Tm (j + 1)) ×ˢ (Fam (n - (j + 1)))).image fun p => p.1 ::ₘ p.2, ?_, ?_⟩
    · calc _ ≤ ∑ j ∈ Finset.range n, (((Tm (j + 1)) ×ˢ (Fam (n - (j + 1)))).image
              fun p => p.1 ::ₘ p.2).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ Finset.range n, 3 ^ (j + 1) * 6 ^ (n - (j + 1)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj := Finset.mem_range.1 hj
          refine Finset.card_image_le.trans ?_
          rw [Finset.card_product]
          refine Nat.mul_le_mul ?_ (hc _ (by omega))
          refine (Finset.card_image_le).trans ?_
          simpa using sq_le_three_pow (j + 1)
        _ ≤ 6 ^ n := (Nat.le_add_right _ _).trans (geometric_aux n).le
    · intro M hM hw
      have hne : M ≠ 0 := by rintro rfl; simp at hw; omega
      obtain ⟨⟨d, e, μ⟩, ht⟩ := Multiset.exists_mem_of_ne_zero hne
      obtain ⟨h1, h2, h3, h4⟩ := hM _ ht
      simp only at h1 h2 h3 h4
      have hM' : ∀ x ∈ M.erase (d, e, μ), GoodTriple x := fun x hx =>
        hM x (Multiset.mem_of_mem_erase hx)
      rw [← Multiset.cons_erase ht, Multiset.map_cons, Multiset.sum_cons] at hw
      have hm1 : 0 < d * μ := by positivity
      have hmn : d * μ ≤ n := by simp only [tripleWeight] at hw; omega
      have hw' : ((M.erase (d, e, μ)).map tripleWeight).sum = n - d * μ := by
        simp only [tripleWeight] at hw; omega
      have hmem := hm (n - d * μ) (by omega) _ hM' hw'
      rw [Finset.mem_biUnion]
      refine ⟨d * μ - 1, Finset.mem_range.2 (by omega), ?_⟩
      rw [Finset.mem_image]
      refine ⟨((d, e, μ), M.erase (d, e, μ)), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · simp only [Tm, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
        refine ⟨(d, e), ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩, ?_⟩
        · exact Nat.le_mul_of_pos_right _ h3 |>.trans_eq' rfl |> fun h => by
            rw [Nat.sub_add_cancel hm1]; exact h
        · rw [Nat.sub_add_cancel hm1]
          exact (Nat.le_of_dvd h1 h4).trans (Nat.le_mul_of_pos_right _ h3)
        · rw [Nat.sub_add_cancel hm1, Nat.mul_div_cancel_left _ h1]
      · have : n - (d * μ - 1 + 1) = n - d * μ := by rw [Nat.sub_add_cancel hm1]
        rw [this]; exact hmem
      · simp [Multiset.cons_erase ht]

/-- **Counting.**  At most `6^n` admissible data. -/
theorem dataSet_card (n : ℕ) : (dataSet n).Finite ∧ (dataSet n).ncard ≤ 6 ^ n := by
  classical
  obtain ⟨F, hF, hmem⟩ := exists_cover n
  have hsub : dataSet n ⊆ ↑(F.image fun M : Multiset (ℕ × ℕ × ℕ) => fun t => M.count t) := by
    rintro f ⟨s, hs0, hs1, hs2⟩
    classical
    let M : Multiset (ℕ × ℕ × ℕ) := ∑ t ∈ s, Multiset.replicate (f t) t
    have hcount : ∀ t, M.count t = f t := by
      intro t
      simp only [M, Multiset.count_sum', Multiset.count_replicate]
      by_cases ht : t ∈ s
      · rw [Finset.sum_eq_single t]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd ht h
      · rw [Finset.sum_eq_zero]
        · by_contra h; exact ht (hs0 t (Ne.symm h))
        · intro b hb; have : t ≠ b := fun h => ht (h ▸ hb)
          simp [this.symm]
    have hgood : ∀ t ∈ M, GoodTriple t := by
      intro t ht
      have : f t ≠ 0 := by rw [← hcount]; exact (Multiset.count_pos.2 ht).ne'
      exact hs1 t (hs0 t this)
    have hw : (M.map tripleWeight).sum = n := by
      rw [← hs2]
      simp only [M, tripleWeight]
      rw [show Multiset.map tripleWeight (∑ t ∈ s, Multiset.replicate (f t) t) =
        ∑ t ∈ s, Multiset.map tripleWeight (Multiset.replicate (f t) t) from
        map_sum (Multiset.mapAddMonoidHom tripleWeight) _ s, Multiset.sum_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp [Multiset.map_replicate, Multiset.sum_replicate, tripleWeight]
      ring
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨M, hmem M hgood hw, ?_⟩)
    funext t; exact hcount t
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc (dataSet n).ncard ≤ (↑(F.image fun M : Multiset (ℕ × ℕ × ℕ) => fun t => M.count t) :
        Set _).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ F.card := Finset.card_image_le
    _ ≤ _ := hF

/-- **Admissibility.**  The simple-module data of a semisimple `S` lies in `dataSet n`. -/
theorem simpleData_mem_dataSet [Finite K] {S : Set (Matrix (Fin n) (Fin n) K)}
    (hS : SemisimpleSet S) : simpleData S ∈ dataSet n :=
  simpleData_mem_dataSet_aux hS

/-- **Conjugacy from data.** -/
theorem exists_conj_of_simpleData_eq [Finite K] {S S' : Set (Matrix (Fin n) (Fin n) K)}
    (hS : SemisimpleSet S) (hS' : SemisimpleSet S') (h : simpleData S = simpleData S') :
    ∃ A : (Matrix (Fin n) (Fin n) K)ˣ, ∀ x : Matrix (Fin n) (Fin n) K,
      x ∈ Subalgebra.centralizer K S ↔
        ((A⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * x *
        (A : Matrix (Fin n) (Fin n) K) ∈ Subalgebra.centralizer K S' := by
  exact exists_conj_of_simpleData_eq' hS hS' h

/-- The orbit count in matrix-set form. -/
theorem exists_classes (n : ℕ) (K : Type) [Field K] [Finite K] :
    ∃ R : Set (Subalgebra K (Matrix (Fin n) (Fin n) K)), Nat.card R ≤ 6 ^ n ∧
      ∀ S : Set (Matrix (Fin n) (Fin n) K), SemisimpleSet S →
        ∃ C₀ ∈ R, ∃ A : (Matrix (Fin n) (Fin n) K)ˣ, ∀ x : Matrix (Fin n) (Fin n) K,
          x ∈ Subalgebra.centralizer K S ↔ ((A⁻¹ : (Matrix (Fin n) (Fin n) K)ˣ) : Matrix (Fin n) (Fin n) K) * x *
        (A : Matrix (Fin n) (Fin n) K) ∈ C₀ := by
  classical
  obtain ⟨hfin, hcard⟩ := dataSet_card n
  let P : Set (Set (Matrix (Fin n) (Fin n) K)) := {S | SemisimpleSet S}
  let F : P → dataSet n := fun S => ⟨simpleData S.1, simpleData_mem_dataSet S.2⟩
  -- representative for each realised datum
  let rep : dataSet n → Set (Matrix (Fin n) (Fin n) K) := fun f =>
    if h : ∃ S : P, F S = f then (h.choose).1 else ∅
  refine ⟨Set.range fun f : dataSet n => Subalgebra.centralizer K (rep f), ?_, ?_⟩
  · haveI : Finite (dataSet n) := hfin.to_subtype
    calc Nat.card (Set.range fun f : dataSet n => Subalgebra.centralizer K (rep f))
        ≤ Nat.card (dataSet n) := Finite.card_range_le _
      _ ≤ 6 ^ n := by rw [Nat.card_coe_set_eq]; exact hcard
  · intro S hS
    have hex : ∃ S' : P, F S' = F ⟨S, hS⟩ := ⟨⟨S, hS⟩, rfl⟩
    have hrep : rep (F ⟨S, hS⟩) = hex.choose.1 := by simp only [rep, dif_pos hex]
    obtain ⟨A, hA⟩ := exists_conj_of_simpleData_eq hS (hex.choose.2)
      (by have := hex.choose_spec; exact (congrArg Subtype.val this).symm)
    refine ⟨_, ⟨F ⟨S, hS⟩, rfl⟩, A, fun x => ?_⟩
    show _ ↔ _ ∈ Subalgebra.centralizer K (rep (F ⟨S, hS⟩))
    rw [hrep]
    exact hA x

end NikolovSegal.MS.PSL.CommClasses
