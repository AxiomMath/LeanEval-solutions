module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.ProjectiveGeometry.VariantTuple

set_option maxSynthPendingDepth 3

/-!
# Zariski input for the variant fundamental theorem (KLOS Z1–Z5, as used in §2.2)

From `IsOpenLines L` we derive the one-parameter cofiniteness property `hcof` (Z5) and the
extension property for admissible tuples (Z3(a)).
-/

@[expose] public noncomputable section

namespace KLOS.Variant

open Module Projectivization
open scoped LinearAlgebra.Projectivization

section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem goodL_mk_iff {L : Set (Submodule K V)} {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) :
    GoodL L (mk K u hu) (mk K w hw) ↔ GoodPair L u w := by
  unfold GoodL GoodPair
  rw [← li2_iff_ne hu hw]
  have : ln (mk K u hu) (mk K w hw) = Submodule.span K {u, w} := by
    simp [ln, submodule_mk, Submodule.span_insert]
  rw [this]

theorem goodL_rep_mk_iff {L : Set (Submodule K V)} (A : ℙ K V) {w : V} (hw : w ≠ 0) :
    GoodL L A (mk K w hw) ↔ GoodPair L A.rep w := by
  conv_lhs => rw [← mk_rep A]
  exact goodL_mk_iff (rep_nonzero A) hw

theorem goodL_iff_goodPair {L : Set (Submodule K V)} (A B : ℙ K V) :
    GoodL L A B ↔ GoodPair L A.rep B.rep := by
  conv_lhs => rw [← mk_rep B]
  exact goodL_rep_mk_iff A (rep_nonzero B)

theorem li2_of_notMem_span {u w : V} (hu : u ≠ 0) (hw : w ∉ K ∙ u) : LI2 K u w := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero, smul_eq_zero] at hab
    exact ⟨hab.resolve_right hu, rfl⟩
  · exfalso
    apply hw
    have : b • w = -(a • u) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hab
    have hw' : w = (-(b⁻¹ * a)) • u := by
      calc w = b⁻¹ • (b • w) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = _ := by rw [this, smul_neg, smul_smul, ← neg_smul]
    rw [hw']; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)

/-- A Zariski open subset of the line is empty or cofinite. -/
theorem isZariskiOpen_dichotomy {S : Set K} (h : IsZariskiOpen (k := K) S) :
    S = ∅ ∨ Sᶜ.Finite := by
  obtain ⟨T, hT⟩ := IsZariskiClosed.closedWrt h (Basis.singleton (Fin 1) K)
  let ψ : MvPolynomial (Fin 1) K →ₐ[K] Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X)
  have key : ∀ (x : K) (p : MvPolynomial (Fin 1) K),
      MvPolynomial.eval (fun _ => x) p = (ψ p).eval x := by
    intro x p
    induction p using MvPolynomial.induction_on with
    | C a => simp [ψ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, ψ]
  have hT' : Sᶜ = {x | ∀ p ∈ T, (ψ p).eval x = 0} := by
    rw [hT]; ext x; simp only [Set.mem_setOf_eq, Basis.singleton_repr, key]
  by_cases hall : ∀ p ∈ T, ψ p = 0
  · left
    have : Sᶜ = Set.univ := by
      rw [hT']; ext x
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      intro p hp; simp [hall p hp]
    simpa using this
  · right
    push Not at hall
    obtain ⟨p, hp, hp0⟩ := hall
    refine (Polynomial.finite_setOfPred_isRoot hp0).subset ?_
    intro x hx
    rw [hT'] at hx
    exact hx p hp

variable [FiniteDimensional K V]

theorem hcof_of_isOpenLines {L : Set (Submodule K V)} (hL : IsOpenLines L) (A : ℙ K V)
    (m : Submodule K V) (hm : finrank K m = 2) (_hA : ¬ A.submodule ≤ m)
    (hX : ∃ X0 : ℙ K V, X0.submodule ≤ m ∧ GoodL L A X0) :
    (projPoints m \ {X | GoodL L A X}).Finite := by
  obtain ⟨X0, hX0m, hX0g⟩ := hX
  have hu' : X0.rep ≠ 0 := rep_nonzero X0
  have hu'm : X0.rep ∈ m := submodule_le_iff.1 hX0m
  have hlt : K ∙ X0.rep < m := by
    refine lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 hu'm) ?_
    intro heq
    have h1 : finrank K (K ∙ X0.rep) = 2 := by rw [heq]; exact hm
    rw [finrank_span_singleton hu'] at h1
    omega
  obtain ⟨w', hw'm, hw'u⟩ := SetLike.exists_of_lt hlt
  have hw'0 : w' ≠ 0 := fun h => hw'u (h ▸ Submodule.zero_mem _)
  have hli : LI2 K X0.rep w' := li2_of_notMem_span hu' hw'u
  have hne : ∀ t : K, X0.rep + t • w' ≠ 0 := fun t h0 => by
    have := hli 1 t (by simpa using h0); exact one_ne_zero this.1
  let W' : ℙ K V := mk K w' hw'0
  have hX0W' : X0 ≠ W' := by
    have := (li2_iff_ne hu' hw'0).1 hli
    rwa [mk_rep] at this
  have hW'm : W'.submodule ≤ m := by
    rw [submodule_mk]; exact (Submodule.span_singleton_le_iff_mem _ _).2 hw'm
  have hln : ln X0 W' = m := eq_ln_of_le hm hX0W' hX0m hW'm
  -- the open set of good parameters
  let S : Set K := {t | GoodPair L A.rep (X0.rep + t • w')}
  have hSopen : IsZariskiOpen (k := K) S := by
    have := IsZariskiOpen.preimage_affine (isZariskiOpen_goodPair hL A.rep 1 0)
      (LinearMap.toSpanSingleton K V w') X0.rep
    convert this using 1
    ext t
    simp [S, add_comm]
  have hS0 : (0 : K) ∈ S := by
    have := (goodL_iff_goodPair (L := L) A X0).1 hX0g
    simpa [S] using this
  have hfin : Sᶜ.Finite := (isZariskiOpen_dichotomy hSopen).resolve_left
    (fun h => by rw [h] at hS0; exact hS0)
  refine ((Set.finite_singleton W').union (hfin.image fun t => mk K (X0.rep + t • w') (hne t))).subset ?_
  rintro X ⟨hXm, hXbad⟩
  have hXm' : X.submodule ≤ ln X0 W' := hln ▸ hXm
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (submodule_le_iff.1 hXm')
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 (by rw [submodule_eq] at hy; exact hy)
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 (by simp only [W', submodule_mk] at hz; exact hz)
  have hXrep : α • X0.rep + β • w' = X.rep := hyz
  by_cases hα : α = 0
  · left
    show X = W'
    calc X = mk K X.rep (rep_nonzero X) := (mk_rep X).symm
      _ = W' := (mk_eq_mk_iff' K _ _ _ _).2 ⟨β, by rw [← hXrep, hα]; simp⟩
  · right
    have hXeq : mk K (X0.rep + (β / α) • w') (hne _) = X := by
      calc mk K (X0.rep + (β / α) • w') (hne _) = mk K X.rep (rep_nonzero X) :=
            (mk_eq_mk_iff' K _ _ _ _).2 ⟨α⁻¹, by
              rw [← hXrep, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul,
                div_eq_inv_mul]⟩
        _ = X := mk_rep X
    refine ⟨β / α, ?_, hXeq⟩
    intro hg
    apply hXbad
    show GoodL L A X
    rw [← hXeq, goodL_rep_mk_iff]
    exact hg

theorem exists_extension [Infinite K] {L : Set (Submodule K V)} (hL : IsOpenLines L)
    {D : ℕ → ℙ K V} {s : ℕ} (hs : finrank K (spn D s) < finrank K V)
    (hY : ∀ i ≤ s, ∃ Y : ℙ K V, GoodL L (D i) Y) :
    ∃ X : ℙ K V, ¬ X.submodule ≤ spn D s ∧ ∀ i ≤ s, GoodL L (D i) X := by
  classical
  have hlt : spn D s < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    rw [h, finrank_top] at hs
    exact lt_irrefl _ hs
  obtain ⟨f, hf0, hfle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨v0, hv0⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hf0 (LinearMap.ext h)
  let U : ℕ → Set V := fun i =>
    if i ≤ s then {z | GoodPair L (D i).rep z} else {z | f z ≠ 0}
  have hUopen : ∀ i ∈ Finset.range (s + 2), IsZariskiOpen (k := K) (U i) := by
    intro i _
    by_cases hi : i ≤ s
    · simp only [U, if_pos hi]
      simpa using isZariskiOpen_goodPair hL (D i).rep 1 0
    · simp only [U, if_neg hi]
      exact isZariskiOpen_ne_zero f
  have hUne : ∀ i ∈ Finset.range (s + 2), (U i).Nonempty := by
    intro i _
    by_cases hi : i ≤ s
    · obtain ⟨Y, hY'⟩ := hY i hi
      simp only [U, if_pos hi]
      exact ⟨Y.rep, (goodL_iff_goodPair _ _).1 hY'⟩
    · simp only [U, if_neg hi]
      exact ⟨v0, hv0⟩
  obtain ⟨x, hx⟩ := exists_mem_iInter_of_isZariskiOpen (Finset.range (s + 2)) U hUopen hUne
  have hxs : f x ≠ 0 := by
    have := hx (s + 1) (Finset.mem_range.2 (by omega))
    simpa [U] using this
  have hxg : ∀ i ≤ s, GoodPair L (D i).rep x := by
    intro i hi
    have := hx i (Finset.mem_range.2 (by omega))
    simpa [U, hi] using this
  have hx0 : x ≠ 0 := fun h => hxs (by simp [h])
  refine ⟨mk K x hx0, ?_, fun i hi => (goodL_rep_mk_iff (D i) hx0).2 (hxg i hi)⟩
  intro hle
  rw [submodule_mk] at hle
  exact hxs (hfle (hle (Submodule.mem_span_singleton_self x)))

theorem exists_goodL {L : Set (Submodule K V)} (hL2 : ∀ l ∈ L, finrank K l = 2) [Infinite K]
    (hne : L.Nonempty) : ∃ p q : ℙ K V, GoodL L p q := by
  obtain ⟨l, hl⟩ := hne
  obtain ⟨p, hp, q, hq, hpq⟩ := (infinite_projPoints (by rw [hL2 l hl]) : (projPoints l).Infinite).nontrivial
  exact ⟨p, q, hpq, by rw [eq_ln_of_le (hL2 l hl) hpq hp hq]; exact hl⟩

end

end KLOS.Variant

end
