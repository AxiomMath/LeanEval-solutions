module

public import Mathlib
public import CFSG.LocalAnalysis.GLTheoremB.MovingAround.Proofs.SchurFacts
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.ClassSDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.ClassicalForms.ClassS.AschLinSDefs
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.PSLAbsIrr.AltDegree

/-!
# Alternating-group inputs for the class-number bound

`alt_degree_le'` (embedding bound) and `classNumber_alt_le'` (class number bound).

We prove `k(G) ≤ 96 · 2^m` for a quasisimple `G` with `G / Z(G) ≅ A_m`, via
`k(G) ≤ |Z| k(G/Z)`, `|Z| ≤ 6`, `k(A_m) ≤ 2 k(S_m) ≤ 2 p(m)` and `p(m) ≤ 8 · 2^m`.

## Blueprint

BLUEPRINT.md node **NS** (Nikolov–Segal), in the absolutely irreducible scheme of `BLUEPRINT-AbsIrr.md` (§6: the sorry-free replacement of the leaves of `PSL.exists_reps`)

## References

* Nikolov–Segal, *On finitely generated profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. 165 (2007), 171–238 (the `PSL_n(K)` absolutely irreducible case of the class-number / isomorphism-type bounds)
* Alternating groups: Schur multiplier of `A_m` has order `≤ 2` (`≤ 6` for `m = 6, 7`): Kleidman–Liebeck, *The subgroup structure of the finite classical groups*, LMS Lecture Notes 129 (1990), Table 5.1.D (Schur 1911; Hopf formula); `k(S_m) = p(m)`.
-/

@[expose] public section

namespace NikolovSegal.MS.APR

open Finset

/-- **Embedding bound.**  A quasisimple `T ≤ SL_n(K)` over a finite field with
`T / Z(T) ≅ A_m`, `m ≥ 9`, has `m ≤ 5n + 4` (any linear bound suffices; see `alt_degree_le_lin`). -/
theorem alt_degree_le' {K : Type} [Field K] [Finite K] {n : ℕ}
    (T : Subgroup (Matrix.SpecialLinearGroup (Fin n) K)) (_hT : RandomGeneration.AschLinS.IsQuasisimpleSL T)
    (m : ℕ) (_hm : 9 ≤ m)
    (e : (T ⧸ Subgroup.center T) ≃* alternatingGroup (Fin m)) : m ≤ 5 * n + 4 :=
  alt_degree_le_lin T m e

/-- `k(G) ≤ |Z(G)| · k(G/Z(G))`. -/
theorem card_conjClasses_le_center_mul (G : Type*) [Group G] [Finite G] :
    Nat.card (ConjClasses G) ≤
      Nat.card (Subgroup.center G) * Nat.card (ConjClasses (G ⧸ Subgroup.center G)) := by
  classical
  let Z := Subgroup.center G
  choose r hr using fun c : ConjClasses (G ⧸ Z) => ConjClasses.mk_surjective c
  let f : ConjClasses (G ⧸ Z) × Z → ConjClasses G := fun p =>
    ConjClasses.mk ((r p.1).out * (p.2 : G))
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨y, rfl⟩ := ConjClasses.mk_surjective c
    set c' : ConjClasses (G ⧸ Z) := ConjClasses.mk (QuotientGroup.mk y) with hc'
    have hconj : IsConj (r c') (QuotientGroup.mk y) := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj]; exact hr c'
    obtain ⟨h, hh⟩ := isConj_iff.1 hconj
    obtain ⟨h0, rfl⟩ := QuotientGroup.mk_surjective h
    set o := (r c').out with ho
    have e1 : ((o : G) : G ⧸ Z) = r c' := QuotientGroup.out_eq' _
    have hmk : (QuotientGroup.mk (h0 * o * h0⁻¹) : G ⧸ Z) = QuotientGroup.mk y := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, e1, hh]
    have hz := QuotientGroup.eq.1 hmk
    refine ⟨(c', ⟨(h0 * o * h0⁻¹)⁻¹ * y, hz⟩), ?_⟩
    simp only [f]
    rw [ConjClasses.mk_eq_mk_iff_isConj]
    refine isConj_iff.2 ⟨h0, ?_⟩
    have hc := Subgroup.mem_center_iff.1 hz h0⁻¹
    show h0 * (o * ((h0 * o * h0⁻¹)⁻¹ * y)) * h0⁻¹ = y
    set z := (h0 * o * h0⁻¹)⁻¹ * y with hzdef
    calc h0 * (o * z) * h0⁻¹ = h0 * o * (z * h0⁻¹) := by group
      _ = h0 * o * (h0⁻¹ * z) := by rw [← hc]
      _ = (h0 * o * h0⁻¹) * z := by group
      _ = y := by rw [hzdef, mul_inv_cancel_left]
  have := Nat.card_le_card_of_surjective _ hf
  rwa [Nat.card_prod, mul_comm] at this

/-- If `N ⊴ G` has index `2` then `k(N) ≤ 2 k(G)`. -/
theorem card_conjClasses_le_two_mul (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : N.index = 2) : Nat.card (ConjClasses N) ≤ 2 * Nat.card (ConjClasses G) := by
  classical
  obtain ⟨a, ha⟩ := Subgroup.index_eq_two_iff.1 hN
  let x : ConjClasses G → N := fun c =>
    if h : ∃ x : N, ConjClasses.mk (x : G) = c then h.choose else 1
  have hx : ∀ n : N, ConjClasses.mk ((x (ConjClasses.mk (n : G)) : N) : G) =
      ConjClasses.mk (n : G) := by
    intro n
    have h : ∃ x : N, ConjClasses.mk (x : G) = ConjClasses.mk (n : G) := ⟨n, rfl⟩
    simp only [x, dif_pos h]
    exact h.choose_spec
  let g : ConjClasses G × Bool → ConjClasses N := fun p =>
    ConjClasses.mk (if p.2 then MulAut.conjNormal (H := N) a⁻¹ (x p.1) else x p.1)
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨n', rfl⟩ := ConjClasses.mk_surjective c
    have hc : IsConj ((x (ConjClasses.mk (n' : G)) : N) : G) (n' : G) := by
      rw [← ConjClasses.mk_eq_mk_iff_isConj]; exact hx n'
    obtain ⟨h, hh⟩ := isConj_iff.1 hc
    set x0 := x (ConjClasses.mk (n' : G)) with hx0
    rcases ha h with ⟨hk, -⟩ | ⟨hn, -⟩
    · refine ⟨(ConjClasses.mk (n' : G), true), ?_⟩
      simp only [g, if_true]
      rw [← hx0]
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      refine isConj_iff.2 ⟨⟨h * a, hk⟩, Subtype.ext ?_⟩
      simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
      convert hh using 1
      group
    · refine ⟨(ConjClasses.mk (n' : G), false), ?_⟩
      simp only [g, Bool.false_eq_true, if_false]
      rw [← hx0]
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      refine isConj_iff.2 ⟨⟨h, hn⟩, Subtype.ext ?_⟩
      simpa using hh
  have := Nat.card_le_card_of_surjective _ hg
  rwa [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm] at this

/-- Class numbers are invariant under isomorphism. -/
private theorem card_conjClasses_eq_of_mulEquiv {G H : Type*} [Group G] [Group H] [Finite G]
    [Finite H] (e : G ≃* H) : Nat.card (ConjClasses G) = Nat.card (ConjClasses H) :=
  le_antisymm
    (Nat.card_le_card_of_surjective _
      (ConjClasses.map_surjective (f := e.symm.toMonoidHom) e.symm.surjective))
    (Nat.card_le_card_of_surjective _
      (ConjClasses.map_surjective (f := e.toMonoidHom) e.surjective))

/-- `k(S_m) ≤ p(m)`. -/
theorem card_conjClasses_perm_le (m : ℕ) :
    Nat.card (ConjClasses (Equiv.Perm (Fin m))) ≤ Fintype.card (Nat.Partition m) := by
  classical
  have h : Nat.card (ConjClasses (Equiv.Perm (Fin m))) ≤
      Nat.card (Nat.Partition (Fintype.card (Fin m))) := by
    let F : ConjClasses (Equiv.Perm (Fin m)) → Nat.Partition (Fintype.card (Fin m)) :=
      Quotient.lift (fun σ => σ.partition) (fun a b hab => Equiv.Perm.partition_eq_of_isConj.1 hab)
    refine Nat.card_le_card_of_injective F ?_
    intro c d hcd
    obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
    obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective d
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (Equiv.Perm.partition_eq_of_isConj.2 hcd)
  rw [Fintype.card_fin, Nat.card_eq_fintype_card (α := Nat.Partition m)] at h
  exact h

/-- The weighted count of partitions of `m` is bounded by a product of geometric sums. -/
theorem card_partition_mul_pow_le (m : ℕ) :
    (Fintype.card (Nat.Partition m) : ℝ) * (1 / 2 : ℝ) ^ m ≤
      ∏ j : Fin m, ∑ a ∈ range (m + 1), (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ a := by
  classical
  rw [Finset.prod_univ_sum]
  let F : Nat.Partition m → (Fin m → ℕ) := fun l j => l.parts.count ((j : ℕ) + 1)
  have hle : ∀ l : Nat.Partition m, ∀ a ∈ l.parts, a ≤ m := fun l a ha => by
    have := Multiset.le_sum_of_mem ha
    rwa [l.parts_sum] at this
  have hFinj : Function.Injective F := by
    intro l l' h
    refine Nat.Partition.ext (Multiset.ext.2 fun a => ?_)
    by_cases ha : a ∈ l.parts ∨ a ∈ l'.parts
    · have ha1 : 1 ≤ a ∧ a ≤ m := by
        rcases ha with ha | ha
        · exact ⟨l.parts_pos ha, hle l a ha⟩
        · exact ⟨l'.parts_pos ha, hle l' a ha⟩
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, a = j + 1 := ⟨a - 1, by omega⟩
      exact congrFun h ⟨j, by omega⟩
    · push Not at ha
      rw [Multiset.count_eq_zero_of_notMem ha.1, Multiset.count_eq_zero_of_notMem ha.2]
  have hFmem : ∀ l, F l ∈ Fintype.piFinset (fun _ : Fin m => range (m + 1)) := by
    intro l
    rw [Fintype.mem_piFinset]
    intro j
    rw [mem_range, Nat.lt_succ_iff]
    calc l.parts.count ((j : ℕ) + 1) ≤ Multiset.card l.parts := Multiset.count_le_card _ _
      _ = Multiset.card l.parts • 1 := by simp
      _ ≤ l.parts.sum := Multiset.card_nsmul_le_sum (fun y hy => l.parts_pos hy)
      _ = m := l.parts_sum
  have hsum : ∀ l : Nat.Partition m, ∑ j : Fin m, ((j : ℕ) + 1) * F l j = m := by
    intro l
    have h1 : l.parts.sum = ∑ a ∈ range (m + 1), l.parts.count a • a :=
      Finset.sum_multiset_count_of_subset _ _ (fun a ha => mem_range.2
        (Nat.lt_succ_of_le (hle l a (Multiset.mem_toFinset.1 ha))))
    rw [l.parts_sum, Finset.sum_range_succ'] at h1
    simp only [smul_eq_mul, zero_smul, mul_zero, add_zero] at h1
    show ∑ j : Fin m, ((j : ℕ) + 1) * l.parts.count ((j : ℕ) + 1) = m
    rw [Fin.sum_univ_eq_sum_range (fun i => (i + 1) * l.parts.count (i + 1)) m]
    exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm _ _) h1.symm
  have hw : ∀ l : Nat.Partition m,
      ∏ j : Fin m, (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ (F l j) = (1 / 2 : ℝ) ^ m := by
    intro l
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, hsum l]
  calc (Fintype.card (Nat.Partition m) : ℝ) * (1 / 2 : ℝ) ^ m
      = ∑ l : Nat.Partition m, ∏ j : Fin m, (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ (F l j) := by
        rw [Finset.sum_congr rfl (fun l _ => hw l), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
    _ = ∑ f ∈ univ.image F, ∏ j : Fin m, (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ (f j) := by
        rw [Finset.sum_image (fun a _ b _ h => hFinj h)]
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
        intro f hf
        obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hf
        exact hFmem l

/-- `p(m) ≤ 8 · 2^m`. -/
theorem card_partition_le (m : ℕ) : (Fintype.card (Nat.Partition m) : ℝ) ≤ 8 * 2 ^ m := by
  have h := card_partition_mul_pow_le m
  have hS : ∀ j : Fin m, ∑ a ∈ range (m + 1), (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ a ≤
      Real.exp ((1 / 2 : ℝ) ^ (j : ℕ)) := by
    intro j
    set y : ℝ := (1 / 2 : ℝ) ^ ((j : ℕ) + 1) with hy
    have hy0 : 0 ≤ y := by positivity
    have hy1 : y ≤ 1 / 2 := by
      rw [hy]
      calc (1 / 2 : ℝ) ^ ((j : ℕ) + 1) ≤ (1 / 2) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 2 := by norm_num
    have hS0 : 0 ≤ ∑ a ∈ range (m + 1), y ^ a := Finset.sum_nonneg fun _ _ => by positivity
    have hm := mul_neg_geom_sum y (m + 1)
    have hS1 : (∑ a ∈ range (m + 1), y ^ a) * (1 - y) ≤ 1 := by
      rw [mul_comm, hm]; have : 0 ≤ y ^ (m + 1) := by positivity
      linarith
    have hyj : y = (1 / 2 : ℝ) ^ (j : ℕ) / 2 := by rw [hy]; ring
    have : ∑ a ∈ range (m + 1), y ^ a ≤ 1 + (1 / 2 : ℝ) ^ (j : ℕ) := by
      nlinarith
    exact this.trans (by linarith [Real.add_one_le_exp ((1 / 2 : ℝ) ^ (j : ℕ))])
  have h2 : ∏ j : Fin m, ∑ a ∈ range (m + 1), (((1 / 2 : ℝ)) ^ ((j : ℕ) + 1)) ^ a ≤ Real.exp 2 := by
    calc _ ≤ ∏ j : Fin m, Real.exp ((1 / 2 : ℝ) ^ (j : ℕ)) := by
          gcongr with j _
          exact hS j
      _ = Real.exp (∑ j : Fin m, (1 / 2 : ℝ) ^ (j : ℕ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.2
          rw [Fin.sum_univ_eq_sum_range (fun i => (1 / 2 : ℝ) ^ i) m]
          exact sum_geometric_two_le m
  have he : Real.exp 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
  have : (Fintype.card (Nat.Partition m) : ℝ) * (1 / 2) ^ m ≤ 8 := h.trans (h2.trans he)
  rw [one_div, inv_pow] at this
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ h2m] at this
  linarith

/-- **Class number of a quasisimple group with alternating socle.**  A quasisimple `G` with
`G / Z(G) ≅ A_m` (`m ≥ 5`) has at most `96 · 2^m` conjugacy classes:
`k(G) ≤ |Z| k(A_m)`, `|Z| ≤ 6`, `k(A_m) ≤ 2 k(S_m) ≤ 2 p(m)`, `p(m) ≤ 8 · 2^m`. -/
theorem classNumber_alt_le' (m : ℕ) (hm : 5 ≤ m) (G : Type) [Group G] [Finite G]
    (hG : RandomGeneration.ClassS.IsQuasisimpleGrp G)
    (e : (G ⧸ Subgroup.center G) ≃* alternatingGroup (Fin m)) :
    (Nat.card (ConjClasses G) : ℝ) ≤ 96 * 2 ^ m := by
  have hZ : Nat.card (Subgroup.center G) ≤ 6 := by
    have := CFSG.LocalAnalysis.GLTheoremB.MovingAround.SchurFacts.card_center_dvd_of_isAltType
      (n := m) (Y := G) ⟨hG.1, hG.2⟩ ⟨e⟩
    refine (Nat.le_of_dvd (by split_ifs <;> norm_num) this).trans ?_
    split_ifs <;> norm_num
  haveI : Nontrivial (Fin m) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  have h1 := card_conjClasses_le_center_mul G
  rw [card_conjClasses_eq_of_mulEquiv e] at h1
  have h2 := card_conjClasses_le_two_mul (Equiv.Perm (Fin m)) (alternatingGroup (Fin m))
    alternatingGroup.index_eq_two
  have h3 := card_conjClasses_perm_le m
  have h4 := card_partition_le m
  have h5 : Nat.card (ConjClasses G) ≤ 6 * (2 * Fintype.card (Nat.Partition m)) :=
    h1.trans (Nat.mul_le_mul hZ (h2.trans (Nat.mul_le_mul_left 2 h3)))
  have h6 : (Nat.card (ConjClasses G) : ℝ) ≤ 6 * (2 * (Fintype.card (Nat.Partition m) : ℝ)) := by
    exact_mod_cast h5
  linarith

end NikolovSegal.MS.APR
