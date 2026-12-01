module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.QS2DA5
public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.Sl25Rep

/-! # Absolutely irreducible subgroups: `quasisimple_two_dim` (Dickson, `n = 2`)

Node 11 of `BLUEPRINT-AbsIrr.md` (case B5 with `m = 2`; split from `CaseB.lean`).  We bound the number
of `GL_2(F)`-conjugacy classes of quasisimple absolutely irreducible subgroups of `SL_2(F)`.
By Dickson's theorem such a subgroup is either `SL_2(K)` for a subfield `K ≤ F` or is isomorphic to
`SL_2(5)`, and the faithful `2`-dimensional representations of `SL_2(5)` with spanning image form a
single `GL_2(F)`-class (a pair of generators is determined up to conjugacy by the traces of `A`,
`B` and `AB`; see `Sl25Rep.lean`, `TwoDimPair.lean`).  Since `F` has at most `e` subfields when
`|F| = p ^ e`, there are at most `e + 2 ≤ log₂ |F| + 3` classes.

## Main results

* `qs_two_dim_dickson` : classification part (`SL_2(K)` or `≅ SL_2(5)`).
* `sl25_two_dim_classes` : conjugacy part for `SL_2(5)` (at most two classes).
* `subfield_eq_of_card_eq`, `subfield_card_le` : subfields of a finite field.
* `quasisimple_two_dim` : `#(glClass '' QS F 2) ≤ log₂ |F| + 3`.

## References

* Dickson, *Linear groups* (1901); Huppert, *Endliche Gruppen I*, II.8.27.
* Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984).
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open scoped Pointwise
open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

/-- **Dickson (classification part).**  A quasisimple absolutely irreducible
`T ≤ SL_2(F)` is `GL_2(F)`-conjugate to `SL_2(K)` for a subfield `K`, or is `≅ SL_2(5)`. -/
theorem qs_two_dim_dickson [Finite F] (T : Subgroup (SpecialLinearGroup (Fin 2) F))
    (hT : T ∈ QS F 2) :
    (∃ K : Subfield F, glClass T = glClass (sl2Sub K)) ∨
      Nonempty (T ≃* SpecialLinearGroup (Fin 2) (ZMod 5)) := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  haveI := Fintype.ofFinite F
  obtain ⟨e, hpe, hcard⟩ := FiniteField.card F p
  have hF : Nat.card F = p ^ (e : ℕ) := by simpa [Nat.card_eq_fintype_card] using hcard
  obtain ⟨hs, hn⟩ := qsImage_simple T hT
  rcases simple_psl2_subgroup_list hF _ hs hn with ⟨m, hm, hmf, ⟨iso⟩⟩ | h
  · exact Or.inl (qs_psl2_subfield T hT hF hm hmf iso)
  · obtain ⟨iso⟩ := h
    exact qs_a5 T hT hF iso

/-- Two faithful `2`-dimensional representations of `SL_2(5)` over `F` with spanning image and the
same trace on `A₀ B₀` have `GL_2(F)`-conjugate images. -/
theorem glClass_eq_of_rep {ρ ρ' : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F}
    (hρ : Function.Injective ρ) (hρ' : Function.Injective ρ')
    (hs : Submodule.span F (((↑) : SpecialLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F) ''
      (ρ.range : Set (SpecialLinearGroup (Fin 2) F))) = ⊤)
    (hs' : Submodule.span F (((↑) : SpecialLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F) ''
      (ρ'.range : Set (SpecialLinearGroup (Fin 2) F))) = ⊤)
    (hc : trace (repMat ρ (sl25A * sl25B)) = trace (repMat ρ' (sl25A * sl25B))) :
    glClass ρ.range = glClass ρ'.range := by
  obtain ⟨g, h1, h2⟩ := exists_conj_of_trace_eq (A := repMat ρ sl25A) (B := repMat ρ sl25B)
    (A' := repMat ρ' sl25A) (B' := repMat ρ' sl25B) (ρ _).2 (ρ _).2 (ρ' _).2 (ρ' _).2
    (by rw [rep_trace_A hρ', rep_trace_A hρ]) (by rw [rep_trace_B hρ', rep_trace_B hρ])
    (by simpa [repMat, map_mul] using hc.symm) (rep_span_top hs) (rep_span_top hs')
  set π : SpecialLinearGroup (Fin 2) (ZMod 5) →* GL (Fin 2) F :=
    SpecialLinearGroup.toGL.comp ρ with hπ
  set π' : SpecialLinearGroup (Fin 2) (ZMod 5) →* GL (Fin 2) F :=
    SpecialLinearGroup.toGL.comp ρ' with hπ'
  have hgen : ∀ x ∈ ({sl25A, sl25B} : Set (SpecialLinearGroup (Fin 2) (ZMod 5))),
      g * π x * g⁻¹ = π' x := by
    intro x hx
    apply Units.ext
    rcases hx with rfl | rfl
    · simpa [hπ, hπ', repMat] using h1
    · simpa [hπ, hπ', repMat] using h2
  have hall : ∀ x, g * π x * g⁻¹ = π' x := fun x =>
    MonoidHom.eqOn_closure (f := (MulAut.conj g).toMonoidHom.comp π) (g := π')
      (s := {sl25A, sl25B}) (fun y hy => by simpa using hgen y hy)
      (x := x) (by rw [sl25_closure_eq_top]; trivial)
  have hmap : ∀ ρ'' : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F,
      ρ''.range.map SpecialLinearGroup.toGL = (SpecialLinearGroup.toGL.comp ρ'').range :=
    fun ρ'' => MonoidHom.map_range _ _
  unfold glClass
  apply Quotient.sound
  refine (MulAction.orbitRel_apply (G := ConjAct (GL (Fin 2) F))).2 ?_
  refine ⟨ConjAct.toConjAct g⁻¹, ?_⟩
  rw [hmap, hmap]
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have hy' : g * π y * g⁻¹ = g * x * g⁻¹ := by rw [hall y]; exact hy
    exact mul_left_cancel (mul_right_cancel hy')
  · rintro ⟨y, rfl⟩
    exact ⟨y, (hall y).symm⟩

/-- Every subgroup of `SL_2(F)` isomorphic to `SL_2(5)` is the range of a faithful representation. -/
theorem exists_rep_of_equiv (T : Subgroup (SpecialLinearGroup (Fin 2) F))
    (e : SpecialLinearGroup (Fin 2) (ZMod 5) ≃* T) :
    ∃ ρ : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F,
      Function.Injective ρ ∧ ρ.range = T := by
  refine ⟨T.subtype.comp e.toMonoidHom, T.subtype_injective.comp e.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩; exact (e y).2
  · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩

/-- **Dickson (conjugacy part).**  The subgroups of `SL_2(F)` that are quasisimple,
absolutely irreducible and isomorphic to `SL_2(5)` form at most two `GL_2(F)`-classes. -/
theorem sl25_two_dim_classes [Finite F] :
    {c | ∃ T ∈ QS F 2, Nonempty (T ≃* SpecialLinearGroup (Fin 2) (ZMod 5)) ∧ glClass T = c}.ncard
      ≤ 2 := by
  classical
  set S := {c | ∃ T ∈ QS F 2, Nonempty (T ≃* SpecialLinearGroup (Fin 2) (ZMod 5)) ∧ glClass T = c}
  -- a faithful representation for every class
  have hrep : ∀ c ∈ S, ∃ ρ : SpecialLinearGroup (Fin 2) (ZMod 5) →* SpecialLinearGroup (Fin 2) F,
      Function.Injective ρ ∧ glClass ρ.range = c ∧
      Submodule.span F (((↑) : SpecialLinearGroup (Fin 2) F → Matrix (Fin 2) (Fin 2) F) ''
        (ρ.range : Set (SpecialLinearGroup (Fin 2) F))) = ⊤ := by
    rintro c ⟨T, hT, ⟨e⟩, rfl⟩
    obtain ⟨ρ, hρ, hr⟩ := exists_rep_of_equiv T e.symm
    exact ⟨ρ, hρ, by rw [hr], by rw [hr]; exact hT.2⟩
  choose! ρ hρ hρc hρs using hrep
  let f : Set.Elem S → F := fun c => trace (repMat (ρ c.1) (sl25A * sl25B))
  have hroots : ((Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial F).roots.toFinset : Set F).ncard
      ≤ 2 := by
    rw [Set.ncard_coe_finset]
    refine (Multiset.toFinset_card_le _).trans ?_
    refine (Polynomial.card_roots' _).trans ?_
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simp only [Polynomial.natDegree_one]
    refine max_le ?_ (by omega)
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp
  refine le_trans ?_ hroots
  have := Set.ncard_le_ncard_of_injOn (s := (Set.univ : Set (Set.Elem S)))
    (t := ((Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial F).roots.toFinset : Set F)) f
    (fun c _ => by
      have h := rep_trace_AB (hρ c.1 c.2)
      have hne : (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial F) ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      simp [Polynomial.mem_roots hne, f, h])
    (fun c1 _ c2 _ h => by
      apply Subtype.ext
      rw [← hρc c1.1 c1.2, ← hρc c2.1 c2.2]
      exact glClass_eq_of_rep (hρ _ c1.2) (hρ _ c2.2) (hρs _ c1.2) (hρs _ c2.2) h)
    (Set.toFinite _)
  rw [Set.ncard_univ, Nat.card_coe_set_eq] at this
  exact this

/-- A subfield of a finite field is determined by its cardinality. -/
theorem subfield_eq_of_card_eq [Finite F] (K K' : Subfield F) (h : Nat.card K = Nat.card K') :
    K = K' := by
  classical
  haveI := Fintype.ofFinite F
  set m := Nat.card K with hm
  have hm1 : 2 ≤ m := Finite.one_lt_card
  set S : Finset F := Finset.univ.filter (fun x : F => x ^ m = x) with hS
  have hle : S.card ≤ m := by
    have : S ⊆ insert 0 (Polynomial.nthRoots (m - 1) (1 : F)).toFinset := by
      intro x hx
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      by_cases h0 : x = 0
      · simp [h0]
      · refine Finset.mem_insert_of_mem ?_
        rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]
        have : x * x ^ (m - 1) = x * 1 := by
          rw [← pow_succ' x (m - 1), show m - 1 + 1 = m by omega, mul_one]; exact hx
        exact mul_left_cancel₀ h0 this
    refine (Finset.card_le_card this).trans ((Finset.card_insert_le _ _).trans ?_)
    have := (Multiset.toFinset_card_le (Polynomial.nthRoots (m - 1) (1 : F))).trans
      (Polynomial.card_nthRoots (m - 1) (1 : F))
    omega
  have key : ∀ L : Subfield F, Nat.card L = m → (L : Set F) = ↑S := by
    intro L hL
    have hsub : (L : Set F) ⊆ ↑S := by
      intro x hx
      have := FiniteField.pow_card (⟨x, hx⟩ : L)
      have h2 : x ^ m = x := by
        have := congrArg Subtype.val this
        simpa [← hL, Nat.card_eq_fintype_card] using this
      simpa [hS] using h2
    have hfin : (L : Set F).ncard = m := by
      rw [← hL]; exact (Nat.card_coe_set_eq _).symm
    have : (↑S : Set F).ncard ≤ m := by rw [Set.ncard_coe_finset]; exact hle
    exact Set.eq_of_subset_of_ncard_le hsub (by omega) (Set.toFinite _)
  ext x
  exact (Set.ext_iff.mp ((key K rfl).trans (key K' h.symm).symm)) x

/-- If `|F| = p ^ e`, the number of subfields of `F` is at most `e`. -/
theorem subfield_card_le (p e : ℕ) [Fact p.Prime] [Finite F] (h : Nat.card F = p ^ e) :
    Nat.card (Subfield F) ≤ e := by
  classical
  haveI := Fintype.ofFinite F
  obtain ⟨p', hp'⟩ := CharP.exists F
  haveI := hp'
  haveI : Fact p'.Prime := ⟨CharP.char_is_prime F p'⟩
  have hpp : p' = p := by
    obtain ⟨n, hn, hn2⟩ := FiniteField.card F p'
    have : Nat.card F = p' ^ (n : ℕ) := by simpa [Nat.card_eq_fintype_card] using hn2
    have hp1 : p ∣ p' ^ (n : ℕ) := by
      rw [← this, h]; exact dvd_pow_self p (fun h0 => by
        subst h0
        have : Nat.card F = 1 := by simpa using h
        exact absurd this (Finite.one_lt_card.ne'))
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) hn).1
      (Nat.Prime.dvd_of_dvd_pow (Fact.out) hp1)).symm
  subst hpp
  have hcardK : ∀ K : Subfield F, ∃ d, 1 ≤ d ∧ d ≤ e ∧ Nat.card K = p' ^ d := by
    intro K
    haveI : CharP K p' := ⟨fun x => by
      rw [← CharP.cast_eq_zero_iff F p' x, ← map_natCast K.subtype x,
        map_eq_zero_iff K.subtype K.subtype.injective]⟩
    obtain ⟨n, hn, hn2⟩ := FiniteField.card K p'
    have hK : Nat.card K = p' ^ (n : ℕ) := by simpa [Nat.card_eq_fintype_card] using hn2
    refine ⟨n, n.pos, ?_, hK⟩
    have hle : Nat.card K ≤ Nat.card F := Nat.card_le_card_of_injective _ K.subtype.injective
    rw [hK, h] at hle
    exact (Nat.pow_le_pow_iff_right (Fact.out : p'.Prime).one_lt).1 hle
  let g : Subfield F → Set.Icc 1 e := fun K =>
    ⟨(hcardK K).choose, (hcardK K).choose_spec.1, (hcardK K).choose_spec.2.1⟩
  have hg : Function.Injective g := by
    intro K K' hKK
    apply subfield_eq_of_card_eq
    rw [(hcardK K).choose_spec.2.2, (hcardK K').choose_spec.2.2]
    have := congrArg Subtype.val hKK
    simp only [g] at this
    rw [this]
  have := Nat.card_le_card_of_injective g hg
  simpa using this

/-- **Node 11 (B5, `n = 2`; Dickson).**  The quasisimple absolutely irreducible subgroups of
`SL_2(F)` are `SL_2(F')` (`F'` a subfield) and `SL_2(5)`; a subgroup of `PGL_2(F)` isomorphic to
`PSL_2(q')` is unique up to conjugacy (Dickson).  Hence `≤ log₂ q + 3` classes.  (Alternatively
obtained from S1 if the random generation development extends it to `n ≥ 2`.) -/
theorem quasisimple_two_dim (F : Type) [Field F] [Fintype F] :
    ((glClass '' QS F 2).ncard : ℝ) ≤ Real.logb 2 (Fintype.card F) + 3 := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  haveI := hp
  haveI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨e, hpe, hcard⟩ := FiniteField.card F p
  have hsub : glClass '' QS F 2 ⊆
      Set.range (fun K : Subfield F => glClass (sl2Sub K)) ∪
      {c | ∃ T ∈ QS F 2, Nonempty (T ≃* SpecialLinearGroup (Fin 2) (ZMod 5)) ∧ glClass T = c} := by
    rintro _ ⟨T, hT, rfl⟩
    rcases qs_two_dim_dickson T hT with ⟨K, hK⟩ | h
    · exact Or.inl ⟨K, hK.symm⟩
    · exact Or.inr ⟨T, hT, h, rfl⟩
  have h1 : (glClass '' QS F 2).ncard ≤
      (Set.range (fun K : Subfield F => glClass (sl2Sub K))).ncard + 2 :=
    (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      ((Set.ncard_union_le _ _).trans (by have := sl25_two_dim_classes (F := F); omega))
  have h2 : (Set.range (fun K : Subfield F => glClass (sl2Sub K))).ncard ≤ Nat.card (Subfield F) := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
  have h3 := subfield_card_le (F := F) p e (by simpa [Nat.card_eq_fintype_card] using hcard)
  have hlog : (e : ℝ) ≤ Real.logb 2 (Fintype.card F) := by
    rw [hcard, Nat.cast_pow, Real.logb_pow]
    have : (1 : ℝ) ≤ Real.logb 2 p := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).pos)]
      simpa using (by exact_mod_cast (Fact.out : p.Prime).two_le : (2:ℝ) ≤ p)
    nlinarith [Nat.cast_nonneg (α := ℝ) (e : ℕ)]
  have : (glClass '' QS F 2).ncard ≤ e + 2 := by omega
  have : ((glClass '' QS F 2).ncard : ℝ) ≤ e + 2 := by exact_mod_cast this
  linarith

end NikolovSegal.MS.Forms.AbsIrr
