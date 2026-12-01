module

public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.Defs
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.Interface
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.TwoGen
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.UnionBound
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.Sum
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.LiftNonab.PerM
public import LeanEval.AbsoluteProfiniteRigidity.NS.Inputs.RelComm.KT.perfect.DenseQuot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Perfect case: a dense set of generating conjugating perturbations (NS12 Prop `prop5.1new`(ii))

Counting form of `exists_gen_conj_lift_nonab` (NS07 I, Prop 5.1(ii), proved by the union bound
`#{a : yᵃ ∉ generating} ≤ ∑_M #{a : yᵃ ∈ M}`): the proportion of non-generating tuples
`(a_j⁻¹ y_j a_j)` is `≤ 2^{2-kε}`, i.e. `≤ δ` once `kε ≥ C(d,δ)`. -/

@[expose] public section

namespace NikolovSegal.RelComm

universe u

open KeyThm

/-- Proportion form of the union bound with polynomially many supplements:  if there are at most
`e ^ K` coatoms of index `e` supplementing `N`, and each `v(M; wⱼ) ≤ |N| · [G:M]^{-σ}` for `j ∈ J`
with `K + 2 + t ≤ |J| σ`, then all but a `2⁻ᵗ`-proportion of the conjugate tuples generate. -/
theorem card_gen_ge_of_counts {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {L : ℕ} (w : Fin L → G) (hw : Subgroup.closure (Set.range w) ⊔ N = ⊤) (K t : ℕ) (σ : ℝ)
    (hcount : ∀ e : ℕ, Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} ≤ e ^ K)
    (hbound : ∀ M : Subgroup G, IsCoatom M → M ⊔ N = ⊤ → ∃ J : Finset (Fin L),
      (K : ℝ) + 2 + t ≤ J.card * σ ∧ ∀ j ∈ J,
      (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) ≤
        Nat.card N * (M.index : ℝ) ^ (-σ))
    (hσ0 : 0 ≤ σ) :
    (1 - (1 / 2 : ℝ) ^ t) * (Nat.card N : ℝ) ^ L ≤
      Nat.card {a : Fin L → N //
        Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) = ⊤} := by
  classical
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  haveI : Fintype (Subgroup G) := Fintype.ofFinite _
  have h1 := card_nongen_le_sum N w hw
  set P : (Fin L → N) → Prop := fun a =>
    Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * w j * (a j : G)) = ⊤ with hP
  have h2 : Nat.card {a : Fin L → N // P a} +
      Nat.card {a : Fin L → N // ¬ P a} = Nat.card N ^ L := by
    rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl P), Nat.card_fun]
    simp
  set S : Finset (Subgroup G) :=
    Finset.univ.filter (fun M => IsCoatom M ∧ M ⊔ N = ⊤) with hS
  have hfs : ∀ f : Subgroup G → ℕ,
      ∑ᶠ (M : Subgroup G) (_ : IsCoatom M ∧ M ⊔ N = ⊤), f M = ∑ M ∈ S, f M := by
    intro f
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · refine Finset.sum_congr rfl fun M hM => ?_
      have : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
      simp [finsum_eq_if, this]
    · intro M hM
      by_contra hnot
      apply hM
      have : ¬ (IsCoatom M ∧ M ⊔ N = ⊤) := by simpa [hS] using hnot
      simp [finsum_eq_if, this]
  rw [hfs] at h1
  have h1' : (Nat.card {a : Fin L → N // ¬ P a} : ℝ) ≤
      ∑ M ∈ S, ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) := by
    exact_mod_cast h1
  have hNpos : (0 : ℝ) < Nat.card N := by exact_mod_cast Nat.card_pos
  have hper : ∀ M ∈ S, ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ) ≤
      (Nat.card N : ℝ) ^ L * (M.index : ℝ) ^ (-((K : ℝ) + 2 + t)) := by
    intro M hM
    have hM' : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
    obtain ⟨J, hσ, hJ⟩ := hbound M hM'.1 hM'.2
    have hi1 : (1 : ℝ) ≤ M.index := by
      have : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have hi0 : (0 : ℝ) < M.index := lt_of_lt_of_le one_pos hi1
    calc ∏ j, (Nat.card {a : N // ((a : G))⁻¹ * w j * (a : G) ∈ M} : ℝ)
        ≤ ∏ j : Fin L, ((Nat.card N : ℝ) * (if j ∈ J then (M.index : ℝ) ^ (-σ) else 1)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => ?_)
          split_ifs with hj
          · exact hJ j hj
          · rw [mul_one]; exact_mod_cast Finite.card_subtype_le _
      _ = (Nat.card N : ℝ) ^ L * ((M.index : ℝ) ^ (-σ)) ^ J.card := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite_mem]
          simp
      _ = (Nat.card N : ℝ) ^ L * (M.index : ℝ) ^ (-σ * J.card) := by
          congr 1
          rw [← Real.rpow_natCast ((M.index : ℝ) ^ (-σ)) J.card, ← Real.rpow_mul hi0.le]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by nlinarith)
  have hsum : ∑ M ∈ S, (M.index : ℝ) ^ (-((K : ℝ) + 2 + t)) ≤ (1 / 2 : ℝ) ^ t := by
    have hmaps : ∀ M ∈ S, M.index ∈ Finset.Icc 2 (Nat.card G) := by
      intro M hM
      have hM' : IsCoatom M ∧ M ⊔ N = ⊤ := by simpa [hS] using hM
      rw [Finset.mem_Icc]
      refine ⟨?_, Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card M)⟩
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : M.index ≠ 1 := fun h => hM'.1.1 (Subgroup.index_eq_one.1 h)
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ e ∈ Finset.Icc 2 (Nat.card G),
        ∑ M ∈ S with M.index = e, (M.index : ℝ) ^ (-((K : ℝ) + 2 + t)) ≤
          (1 / 2 : ℝ) ^ t * (1 / (e : ℝ) ^ 2) := by
      intro e he
      have he2 : 2 ≤ e := (Finset.mem_Icc.1 he).1
      have he0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
      have hcard : (Finset.card {M ∈ S | M.index = e} : ℝ) ≤ (e : ℝ) ^ K := by
        have : Finset.card {M ∈ S | M.index = e} ≤ e ^ K := by
          refine le_trans (le_of_eq ?_) (hcount e)
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          congr 1
          ext M
          simp [hS, and_assoc]
        exact_mod_cast this
      have htt : (e : ℝ) ^ (-(t : ℝ)) ≤ (1 / 2 : ℝ) ^ t := by
        rw [Real.rpow_neg he0.le, Real.rpow_natCast, ← one_div, ← one_div_pow]
        gcongr
        exact_mod_cast he2
      calc ∑ M ∈ S with M.index = e, (M.index : ℝ) ^ (-((K : ℝ) + 2 + t))
          = (Finset.card {M ∈ S | M.index = e} : ℝ) * (e : ℝ) ^ (-((K : ℝ) + 2 + t)) := by
            rw [Finset.sum_congr rfl (g := fun _ => (e : ℝ) ^ (-((K : ℝ) + 2 + t)))
              (fun M hM => by rw [(Finset.mem_filter.1 hM).2])]
            simp
        _ ≤ (e : ℝ) ^ K * (e : ℝ) ^ (-((K : ℝ) + 2 + t)) := by
            gcongr
        _ = (e : ℝ) ^ (-(t : ℝ)) * (1 / (e : ℝ) ^ 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast e 2, one_div, ← Real.rpow_neg he0.le,
              ← Real.rpow_add he0, ← Real.rpow_add he0]
            congr 1
            push_cast
            ring
        _ ≤ _ := by gcongr
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.mul_sum]
    have := sum_inv_sq_le (Nat.card G) Nat.card_pos
    have h1G : (0:ℝ) ≤ 1 / (Nat.card G : ℝ) := by positivity
    calc (1 / 2 : ℝ) ^ t * ∑ e ∈ Finset.Icc 2 (Nat.card G), 1 / (e : ℝ) ^ 2
        ≤ (1 / 2 : ℝ) ^ t * 1 := by gcongr; linarith
      _ = _ := mul_one _
  have hfin : (Nat.card {a : Fin L → N // ¬ P a} : ℝ) ≤ (Nat.card N : ℝ) ^ L * (1 / 2 : ℝ) ^ t := by
    refine le_trans h1' (le_trans (Finset.sum_le_sum hper) ?_)
    rw [← Finset.mul_sum]
    gcongr
  have h2' : (Nat.card {a : Fin L → N // P a} : ℝ) +
      Nat.card {a : Fin L → N // ¬ P a} = (Nat.card N : ℝ) ^ L := by exact_mod_cast h2
  nlinarith

/-- Coatoms contain a subgroup of the Frattini subgroup. -/
theorem le_of_le_frattini {G : Type u} [Group G] {Z M : Subgroup G} (hZ : Z ≤ frattini G)
    (hM : IsCoatom M) : Z ≤ M := by
  refine hZ.trans ?_
  unfold frattini Order.radical
  exact (sInf_le (Set.mem_range_self M)).trans (iInf_le _ hM)

/-- **Complement-type supplements.** At most `e ^ d` coatoms of index `e` supplement `N` with
`M ⊓ N = Z`. -/
theorem card_supp_compl_le {G : Type u} [Group G] [Finite G] {d : ℕ} (g : Fin d → G)
    (hg : Subgroup.closure (Set.range g) = ⊤) (N Z : Subgroup G) (hS : PerfSetup N Z) (e : ℕ) :
    Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e} ≤ e ^ d := by
  haveI := hS.qmn.1
  haveI := hS.zof.1
  have hfr := hS.zof.le_frattini hS.qmn
  let f : {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e} →
      {K : Subgroup G // Z ≤ K ∧ K ⊓ N = Z ∧ K ⊔ N = ⊤} :=
    fun M => ⟨M.1, le_of_le_frattini hfr M.2.1, M.2.2.2.1, M.2.2.1⟩
  have hinj : Function.Injective f := by intro a b h; have h2 := congrArg Subtype.val h; exact Subtype.ext h2
  by_cases hne : Nonempty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e}
  · obtain ⟨M⟩ := hne
    refine (Nat.card_le_card_of_injective f hinj).trans ?_
    refine (card_complements_le g hg N Z).trans ?_
    have h1 := index_mul_card_inf N M.1 M.2.2.1
    rw [M.2.2.2.1, M.2.2.2.2] at h1
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Z.subgroupOf N)
    have h3 : Nat.card (Z.subgroupOf N) = Nat.card Z := by
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hS.zof.2.1.le)).toEquiv
    rw [h3] at h2
    have hZ : 0 < Nat.card Z := Nat.card_pos
    have : e = Nat.card (N ⧸ Z.subgroupOf N) := by
      refine Nat.eq_of_mul_eq_mul_right hZ ?_
      rw [h1, h2]
    rw [this]
  · rw [not_nonempty_iff] at hne
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- **Counting non-complement supplements** (NS07 I §5, `prop5.1`(ii), step 1, product and
diagonal types).  Under `PerfSetup`, the number of maximal subgroups of index `e` supplementing `N`
with `M ⊓ N ≠ Z` is at most `e ^ K`, `K = K(d)`: for product type use Mann–Shalev `hM` on
`N_G(T₁)/C_G(T₁)`; for diagonal type use Scott's lemma (`subdirect_simple_eq_diag`) and
`|Aut T| ≤ |T|^c` (`autBound_of_boundedGen`). -/
theorem dense_count_supp_noncompl (hM : MaxSubgroupGrowthASWeak.{u})
    (hB : NikolovSegal.BoundedGenSimple.{u}) (d : ℕ) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (N Z : Subgroup G), PerfSetup N Z →
      ∀ e : ℕ, Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} ≤
        e ^ K := by
  obtain ⟨K1, h1⟩ := card_prodType_le hM
  obtain ⟨K2, h2⟩ := card_diagType_le hB
  refine ⟨max K1 K2 + 1, fun G _ _ g hg N Z hS e => ?_⟩
  classical
  haveI := hS.qmn.1
  haveI := hS.zof.1
  obtain ⟨n, T, -, hT, -⟩ := hS.exists_nonabSetup
  have hfr := hS.zof.le_frattini hS.qmn
  have hZN : Z ≤ N := hS.zof.2.1.le
  set π := QuotientGroup.mk' Z with hπ
  set N' := N.map π with hN'
  by_cases he : e ≤ 1
  · have : IsEmpty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} := by
      refine ⟨fun ⟨M, hM', _, _, hi⟩ => ?_⟩
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have : M.index = 1 := by omega
      exact hM'.1 (Subgroup.index_eq_one.1 this)
    rw [Nat.card_of_isEmpty]; exact Nat.zero_le _
  have he2 : 2 ≤ e := by omega
  let f : {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} →
      {M : Subgroup (G ⧸ Z) // IsCoatom M ∧ M ⊔ N' = ⊤ ∧ M ⊓ N' ≠ ⊥ ∧ IsProdType N' T M ∧
        M.index = e} ⊕
      {M : Subgroup (G ⧸ Z) // IsCoatom M ∧ M ⊔ N' = ⊤ ∧ ¬ IsProdType N' T M ∧ M.index = e} :=
    fun M =>
      have hp := quot_map_props hZN (le_of_le_frattini hfr M.2.1) M.2.1 M.2.2.1 M.2.2.2.1
      if h : IsProdType N' T (M.1.map π) then
        Sum.inl ⟨M.1.map π, hp.1, hp.2.1, hp.2.2.1, h, hp.2.2.2.trans M.2.2.2.2⟩
      else Sum.inr ⟨M.1.map π, hp.1, hp.2.1, h, hp.2.2.2.trans M.2.2.2.2⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hcomap : ∀ M : {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e},
        (M.1.map π).comap π = M.1 := fun M =>
      Subgroup.comap_map_eq_self (by simpa [hπ] using le_of_le_frattini hfr M.2.1)
    have : a.1.map π = b.1.map π := by
      by_cases ha : IsProdType N' T (a.1.map π) <;> by_cases hb : IsProdType N' T (b.1.map π) <;>
        simp only [f, ha, hb, dite_true, dite_false, reduceCtorEq, Sum.inl.injEq,
          Sum.inr.injEq] at hab
      · exact congrArg Subtype.val hab
      · exact congrArg Subtype.val hab
    apply Subtype.ext
    rw [← hcomap a, ← hcomap b, this]
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Nat.card_sum]
  have hb1 := h1 (G ⧸ Z) N' n T hT e
  have hb2 := h2 (G ⧸ Z) N' n T hT e
  have hm1 : e ^ K1 ≤ e ^ (max K1 K2) := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hm2 : e ^ K2 ≤ e ^ (max K1 K2) := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc _ ≤ e ^ max K1 K2 + e ^ max K1 K2 := Nat.add_le_add (hb1.trans hm1) (hb2.trans hm2)
    _ = 2 * e ^ max K1 K2 := by ring
    _ ≤ e * e ^ max K1 K2 := Nat.mul_le_mul_right _ he2
    _ = e ^ (max K1 K2 + 1) := by ring

/-- **Counting supplements** (NS07 I §5, `prop5.1`(ii), step 1).  Under `PerfSetup`, the number of
maximal subgroups of index `e` supplementing `N` is at most `e ^ K`, `K = K(d)`: those with
`M ⊓ N = Z` are complements mod `Z`, at most `|N/Z|^d = e^d` of them
(`card_supp_compl_le`); the others are `dense_count_supp_noncompl`. -/
theorem dense_count_supp (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (d : ℕ) :
    ∃ K : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (N Z : Subgroup G), PerfSetup N Z →
      ∀ e : ℕ, Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} ≤ e ^ K := by
  obtain ⟨K, hK⟩ := dense_count_supp_noncompl hM hB d
  refine ⟨max d K + 1, fun G _ _ g hg N Z hS e => ?_⟩
  classical
  haveI := hS.qmn.1
  let f : {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M.index = e} →
      {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e} ⊕
      {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} :=
    fun M => if h : M.1 ⊓ N = Z then Sum.inl ⟨M.1, M.2.1, M.2.2.1, h, M.2.2.2⟩
      else Sum.inr ⟨M.1, M.2.1, M.2.2.1, h, M.2.2.2⟩
  have hinj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    by_cases ha : a.1 ⊓ N = Z <;> by_cases hb : b.1 ⊓ N = Z <;> simp only [f, ha, hb, dite_true,
      dite_false, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h
    · exact Subtype.mk.inj h
    · exact Subtype.mk.inj h
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Nat.card_sum]
  have h1 := card_supp_compl_le g hg N Z hS e
  have h2 := hK G g hg N Z hS e
  by_cases he : e ≤ 1
  · have hge : ∀ M : Subgroup G, IsCoatom M → M.index ≠ e := by
      intro M hM hMe
      have h0 : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have h1 : M.index ≠ 1 := fun h => hM.1 (Subgroup.index_eq_one.1 h)
      omega
    have hA : Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e} = 0 :=
      have : IsEmpty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N = Z ∧ M.index = e} :=
        ⟨fun M => hge M.1 M.2.1 M.2.2.2.2⟩
      Nat.card_of_isEmpty
    have hB : Nat.card {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} = 0 :=
      have : IsEmpty {M : Subgroup G // IsCoatom M ∧ M ⊔ N = ⊤ ∧ M ⊓ N ≠ Z ∧ M.index = e} :=
        ⟨fun M => hge M.1 M.2.1 M.2.2.2.2⟩
      Nat.card_of_isEmpty
    rw [hA, hB]; exact Nat.zero_le _
  · have he2 : 2 ≤ e := by omega
    calc _ ≤ e ^ d + e ^ K := Nat.add_le_add h1 h2
      _ ≤ e ^ max d K + e ^ max d K := Nat.add_le_add (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
      _ = 2 * e ^ max d K := by ring
      _ ≤ e * e ^ max d K := Nat.mul_le_mul_right _ he2
      _ = e ^ (max d K + 1) := by ring

/-- Counting a predicate pulled back along a surjective homomorphism of finite groups. -/
theorem card_subtype_comp_surj {A B : Type*} [Group A] [Group B] [Finite A] (φ : A →* B)
    (hφ : Function.Surjective φ) (Q : B → Prop) :
    Nat.card {a : A // Q (φ a)} = Nat.card φ.ker * Nat.card {b : B // Q b} := by
  haveI : Finite B := Finite.of_surjective φ hφ
  haveI : Fintype {b : B // Q b} := Fintype.ofFinite _
  have hfib : ∀ b : B, Nat.card {a : A // φ a = b} = Nat.card φ.ker := by
    intro b
    obtain ⟨a0, rfl⟩ := hφ b
    exact Nat.card_congr
      { toFun := fun a => ⟨a0⁻¹ * a.1, by simp [MonoidHom.mem_ker, map_mul, a.2]⟩
        invFun := fun k => ⟨a0 * k.1, by simp [map_mul, (MonoidHom.mem_ker.1 k.2)]⟩
        left_inv := fun a => by ext; simp
        right_inv := fun k => by ext; simp }
  let e : {a : A // Q (φ a)} ≃ Σ b : {b : B // Q b}, {a : A // φ a = b.1} :=
    { toFun := fun a => ⟨⟨φ a.1, a.2⟩, ⟨a.1, rfl⟩⟩
      invFun := fun s => ⟨s.2.1, by rw [s.2.2]; exact s.1.2⟩
      left_inv := fun a => rfl
      right_inv := by
        rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩
        simp only at ha
        subst ha
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp [hfib, Nat.card_eq_fintype_card, mul_comm]

/-- **Conjugate count** (NS07 I §5, step 2).  For every maximal supplement `M` of `N` there is a
`G`-invariant block system `β` of the components of `N` mod `Z` (with `b ≥ 2` blocks: singletons
for complement/product type, the diagonal blocks for diagonal type) such that whenever `y` moves
at least a `p/q`-proportion of the blocks, `#{a ∈ N : yᵃ ∈ M} ≤ |N| · [G:M]^{-p/(c q)}`, with
`c = c(d)`.  (With "moves ≥ p/q of the *components*" only, this is false: diagonal-type supplements.
Via `card_conj_mem_eq` and `card_fix_mul_card_comm_le`; `Z ≤ Φ(G)` gives `Z ≤ M`, work in
`N/Z = T₁ × ⋯ × Tₙ`.  Overlaps `exists_gen_conj_lift_nonab`.) -/
theorem dense_conj_count (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (d : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (N Z : Subgroup G) [N.Normal] [Z.Normal],
      PerfSetup N Z → ∀ M : Subgroup G, IsCoatom M → M ⊔ N = ⊤ →
      ∃ (b : ℕ) (β : Comps N Z → Fin b), 2 ≤ b ∧ Function.Surjective β ∧ CompBlockInv N Z β ∧
        ∀ (y : G) (p q : ℕ), 0 < p → 0 < q → p * b ≤ q * compMovedBlocks N Z β y →
          (Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} : ℝ) ≤
            Nat.card N * (M.index : ℝ) ^ (-((p : ℝ) / (c * q))) := by
  refine ⟨4, by norm_num, ?_⟩
  intro G _ _ g hg N Z _ _ hS M hMc hMN
  classical
  have hfr := hS.zof.le_frattini hS.qmn
  have hZN : Z ≤ N := hS.zof.2.1.le
  have hZM : Z ≤ M := le_of_le_frattini hfr hMc
  obtain ⟨n, T, e, hT, hperm⟩ := hS.exists_nonabSetup
  set π := QuotientGroup.mk' Z with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective Z
  set N' := N.map π with hN'
  set M' := M.map π with hM'
  obtain ⟨hMc', hMN', hidx⟩ := quot_map_basic (N := N) hZM hMc hMN
  haveI : N'.Normal := hT.normal
  obtain ⟨b, β', hb, hβs, hβi, hbound⟩ : ∃ (b : ℕ) (β' : Fin n → Fin b), 2 ≤ b ∧
      Function.Surjective β' ∧ BlockInvariant T β' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∀ y : G ⧸ Z, ε * b ≤ movedBlocks T β' y →
        (Nat.card {a : N' // ((a : G ⧸ Z))⁻¹ * y * (a : G ⧸ Z) ∈ M'} : ℝ) ≤
          Nat.card N' * (M'.index : ℝ) ^ (-(ε / 2)) := by
    by_cases hP : IsProdType N' T M'
    · exact exists_block_bound_prod hT M' hMc' hMN' hP
    · exact exists_block_bound_diag hT M' hMc' hMN' hP
  have hperm' : ∀ (x : G) (i : Comps N Z), (T (e.symm i)).map (MulAut.conj (π x)).toMonoidHom =
      T (e.symm (compCj N Z x i)) := fun x i => by simpa using hperm x (e.symm i)
  refine ⟨b, fun i => β' (e.symm i), hb, fun c => ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := hβs c
    exact ⟨e j, by simp⟩
  · intro x i i' h
    exact hβi (π x) (e.symm i) (e.symm i') (e.symm (compCj N Z x i)) (e.symm (compCj N Z x i'))
      h (hperm' x i) (hperm' x i')
  intro y p q hp hq hy
  have hmv : compMovedBlocks N Z (fun i => β' (e.symm i)) y = movedBlocks T β' (π y) := by
    unfold compMovedBlocks movedBlocks
    refine Nat.card_congr (Equiv.subtypeEquivRight fun c => ?_)
    constructor
    · rintro ⟨i, hi, hne⟩
      exact ⟨e.symm i, e.symm (compCj N Z y i), hi, hperm' y i, hne⟩
    · rintro ⟨i, j, hi, hj, hne⟩
      have hj' : j = e.symm (compCj N Z y (e i)) := by
        refine hT.t_injective (hj.symm.trans ?_)
        simpa using hperm y i
      subst hj'
      exact ⟨e i, by simpa using hi, by simpa using hne⟩
  rw [hmv] at hy
  have hmle : movedBlocks T β' (π y) ≤ b := by
    unfold movedBlocks
    refine (Finite.card_subtype_le _).trans ?_
    simp
  have hpq : p ≤ q := by
    have h1 : p * b ≤ q * b := hy.trans (Nat.mul_le_mul_left _ hmle)
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hpqR : (p : ℝ) ≤ q := by exact_mod_cast hpq
  set ε : ℝ := min ((p : ℝ) / q) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  have hyR : (p : ℝ) * b ≤ q * movedBlocks T β' (π y) := by exact_mod_cast hy
  have hεb : ε * b ≤ movedBlocks T β' (π y) := by
    calc ε * b ≤ ((p : ℝ) / q) * b := by gcongr; exact min_le_left _ _
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ hqR]; linarith
  have h1 := hbound ε hε0 hε2 (π y) hεb
  -- transfer the count
  set φ : N →* N' := (π.comp N.subtype).codRestrict N' (fun a => ⟨a, a.2, rfl⟩) with hφ
  have hφs : Function.Surjective φ := by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, Subtype.ext rfl⟩
  have hc1 : Nat.card {a : N // ((a : G))⁻¹ * y * (a : G) ∈ M} =
      Nat.card {a : N // ((φ a : N') : G ⧸ Z)⁻¹ * π y * ((φ a : N') : G ⧸ Z) ∈ M'} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
    have hcm : M'.comap π = M := Subgroup.comap_map_eq_self (by simpa [hπ] using hZM)
    rw [← hcm, Subgroup.mem_comap]
    simp [hφ, map_mul, map_inv]
    exact Iff.rfl
  have hc2 := card_subtype_comp_surj φ hφs
    (fun b' : N' => ((b' : N') : G ⧸ Z)⁻¹ * π y * (b' : G ⧸ Z) ∈ M')
  have hc3 := card_subtype_comp_surj φ hφs (fun _ => True)
  have hc4 : ∀ (A : Type _), Nat.card {a : A // True} = Nat.card A := fun A =>
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)
  rw [hc4, hc4] at hc3
  have hidx' : M'.index = M.index := hidx
  rw [hidx'] at h1
  have hidxR : (1 : ℝ) ≤ M.index := by
    have : M.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have hp2 : (p : ℝ) ≤ 2 * ε * q := by
    rcases le_total ((p : ℝ) / q) (1 / 2) with h | h
    · have : ε * q = p := by rw [hε, min_eq_left h]; field_simp
      nlinarith
    · have : ε = 1 / 2 := by rw [hε, min_eq_right h]
      rw [this]; linarith
  have hexp : (M.index : ℝ) ^ (-(ε / 2)) ≤ (M.index : ℝ) ^ (-((p : ℝ) / (((4 : ℕ) : ℝ) * q))) := by
    apply Real.rpow_le_rpow_of_exponent_le hidxR
    have : (p : ℝ) / (((4 : ℕ) : ℝ) * q) ≤ ε / 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      nlinarith
    linarith
  rw [hc1, hc2, hc3]
  push_cast
  have hK : (0 : ℝ) ≤ Nat.card φ.ker := Nat.cast_nonneg _
  calc (Nat.card φ.ker : ℝ) * (Nat.card {b' : N' // ((b' : N') : G ⧸ Z)⁻¹ * π y * (b' : G ⧸ Z) ∈ M'} : ℝ)
      ≤ Nat.card φ.ker * (Nat.card N' * (M.index : ℝ) ^ (-(ε / 2))) := by gcongr
    _ = (Nat.card φ.ker * Nat.card N') * (M.index : ℝ) ^ (-(ε / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)


/-- **Dense lift** (NS12 Prop `prop5.1new`(ii), counting form).  `N` perfect quasi-minimal normal with
`Z` central, `N/Z` a product of `≥ 3` non-abelian simple groups, `⟨y⟩N = G`, `0 < q` (needed: for `q = 0`, `J = ∅` the statement is false), and for every `G`-invariant block system
(with `b ≥ 2` blocks) at least `C q / p` of the `y_j` move a proportion `≥ p/q` of the blocks.
Since `Z ≤ Φ(G)`, generation modulo `Z` is generation; apply the proposition in `G/Z`. -/
theorem dense_conj_gen (hM : MaxSubgroupGrowthASWeak.{u}) (hB : NikolovSegal.BoundedGenSimple.{u})
    (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℕ, ∀ (G : Type u) [Group G] [Finite G] (g : Fin d → G),
      Subgroup.closure (Set.range g) = ⊤ → ∀ (N Z : Subgroup G) [N.Normal] [Z.Normal],
      PerfSetup N Z →
      ∀ (L : ℕ) (y : Fin L → G), Subgroup.closure (Set.range y) ⊔ N = ⊤ →
      ∀ (p q : ℕ), 0 < p → 0 < q →
        (∀ (b : ℕ) (β : Comps N Z → Fin b), 2 ≤ b → Function.Surjective β →
          CompBlockInv N Z β → ∃ J : Finset (Fin L), C * q ≤ p * J.card ∧
            ∀ j ∈ J, p * b ≤ q * compMovedBlocks N Z β (y j)) →
        (1 - δ) * (Nat.card N : ℝ) ^ L ≤
          Nat.card {a : Fin L → N //
            Subgroup.closure (Set.range fun j => ((a j : G))⁻¹ * y j * (a j : G)) = ⊤} := by
  obtain ⟨K, hK⟩ := dense_count_supp hM hB d
  obtain ⟨c, hc, hcc⟩ := dense_conj_count hM hB d
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨c * (K + 2 + t), ?_⟩
  intro G _ _ g hg N Z _ _ hS L y hy p q hp hq hJ
  haveI := hS.qmn.1
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hmain := card_gen_ge_of_counts N y hy K t ((p : ℝ) / (c * q)) (hK G g hg N Z hS)
    (fun M hM1 hM2 => by
      obtain ⟨b, β, hb, hs, hinv, hcnt⟩ := hcc G g hg N Z hS M hM1 hM2
      obtain ⟨J, hJC, hJj⟩ := hJ b β hb hs hinv
      refine ⟨J, ?_, fun j hj => hcnt (y j) p q hp hq (hJj j hj)⟩
      have hC' : ((c * (K + 2 + t) : ℕ) : ℝ) * q ≤ p * J.card := by exact_mod_cast hJC
      push_cast at hC'
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith)
    (by positivity)
  have hNL : (0 : ℝ) ≤ (Nat.card N : ℝ) ^ L := by positivity
  nlinarith

end NikolovSegal.RelComm
