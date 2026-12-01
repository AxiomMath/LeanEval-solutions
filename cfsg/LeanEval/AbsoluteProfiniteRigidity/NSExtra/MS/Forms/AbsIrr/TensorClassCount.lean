module

public import LeanEval.AbsoluteProfiniteRigidity.NSExtra.MS.Forms.AbsIrr.TensorClassCountAux

/-! # Absolutely irreducible subgroups: `tensor_class_count` (B4)

Node 10 of `BLUEPRINT-AbsIrr.md` (step B4; split from `CaseB.lean`).  The `GL ι F`-class of a tensor
product `⊗ Q̄_i` of quasisimple subgroups `Q̄_i ≤ SL_{n_i}(F)` depends only on the list `(n_i)` and the
`GL_{n_i}(F)`-classes of the `Q̄_i` (conjugate componentwise by `⊗ g_i`; see `TensorClassCountAux.lean`).
Hence if `B m` bounds the number of classes in `QS F m`, the tensor products fall into at most
`factCount B |ι|` classes.  The sum over ordered factorisations of `|ι|` into factors `≥ 2` is
rewritten as a finite sum in `tcc_factCount_eq`, using the finiteness `tcc_lists_finite`.

## Main results

* `tensor_class_count` : the orbit bound `SubgroupOrbitBound ⊤ {tensor products} (factCount B |ι|)`.
* `tccRep`, `tccRepAny` : canonical representative of a class of tensor subgroups.
* `tcc_core` : tensor subgroups with componentwise-conjugate factors are `GL`-conjugate.
* `tcc_exists_reps` : a finite set of representatives of the classes in `QS F m`.

## References

* Aschbacher, *On the maximal subgroups of the finite classical groups*, Invent. Math. 76 (1984), §5
  (tensor product decompositions); Kleidman–Liebeck, *The subgroup structure of the finite classical
  groups*, §4.4.
-/

@[expose] public section

namespace NikolovSegal.MS.Forms.AbsIrr

open Matrix RandomGeneration RandomGeneration.ClassS RandomGeneration.AschLinS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]

section Aux

variable {k : ℕ} {n : Fin k → ℕ}

/-- The canonical representative: `⊗ Q'_i` transported along a fixed bijection. -/
noncomputable def tccRep (e0 : ι ≃ ∀ j, Fin (n j))
    (Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)) : Subgroup (GL ι F) :=
  (tensorSub n Q').map (simHom (tccPermP F e0) (tccPermQ F e0) (tccPermP_mul F e0)
    (tccPermQ_mul F e0))

open Classical in
/-- `tccRep` for a canonical choice of bijection (and `⊥` if there is none). -/
noncomputable def tccRepAny (ι : Type) [Fintype ι] [DecidableEq ι] {k : ℕ} (n : Fin k → ℕ)
    (Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)) : Subgroup (GL ι F) :=
  if h : Nonempty (ι ≃ ∀ j, Fin (n j)) then tccRep h.some Q' else ⊥

/-- If `D` is a tensor product of the `Q i` and `glClass (Q i) = glClass (Q' i)` for all `i`, then `D` is `GL ι F`-conjugate to the canonical representative `tccRepAny ι n Q'`. -/
theorem tcc_core {D : Subgroup (GL ι F)}
    {Q Q' : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)}
    (hT : IsTensorOf D n Q) (hcl : ∀ i, glClass (Q i) = glClass (Q' i)) :
    ∃ g : GL ι F, (tccRepAny ι n Q').map (MulAut.conj g).toMonoidHom = D := by
  have hne : Nonempty (ι ≃ ∀ j, Fin (n j)) := by
    obtain ⟨e, _⟩ := hT; exact ⟨e⟩
  have hsim : Sim D (tensorSub n Q) := tcc_sim_of_isTensorOf hT
  choose g hg using fun i => tcc_glClass_conj (hcl i)
  -- `hg i : (∀ s ∈ Q i, ∃ s' ∈ Q' i, s' = g s g⁻¹) ∧ ...`
  have hs2 : Sim (tensorSub n Q') (tensorSub n Q) :=
    tcc_sim_tensorSub g (fun i => (hg i).1) (fun i => (hg i).2)
  have hr : Sim (tccRepAny ι n Q') (tensorSub n Q) := by
    rw [tccRepAny, dif_pos hne]
    exact sim_trans _ _ _ _ rfl hs2
  exact tcc_sim_conj hsim hr

end Aux

section Count

variable [Fintype F]

/-- If `QS F m` has at most `b` `GL_m(F)`-classes, there is a finite set of at most `b` subgroups representing every class. -/
theorem tcc_exists_reps (m b : ℕ) (hb : (glClass '' QS F m).ncard ≤ b) :
    ∃ S : Finset (Subgroup (Matrix.SpecialLinearGroup (Fin m) F)), S.card ≤ b ∧
      ∀ T ∈ QS F m, ∃ T' ∈ S, glClass T = glClass T' := by
  classical
  have hfin : (glClass '' QS F m).Finite := (Set.toFinite (QS F m)).image _
  haveI := hfin.fintype
  choose f hf using fun c : (glClass '' QS F m) => c.2
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · calc _ ≤ (Finset.univ : Finset (glClass '' QS F m)).card := Finset.card_image_le
      _ = (glClass '' QS F m).ncard := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
      _ ≤ b := hb
  · intro T hT
    refine ⟨f ⟨glClass T, ⟨T, hT, rfl⟩⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    exact (hf ⟨glClass T, ⟨T, hT, rfl⟩⟩).2.symm

end Count


section Arith

/-- For each `N` the set of lists of natural numbers `≥ 2` with product `N` is finite (such lists have length at most `N`). -/
theorem tcc_lists_finite (N : ℕ) : {l : List ℕ | l.prod = N ∧ ∀ x ∈ l, 2 ≤ x}.Finite := by
  refine ((List.finite_length_le (Fin (N + 1)) N).image (List.map Fin.val)).subset ?_
  rintro l ⟨hp, h2⟩
  have hN : 0 < N := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [← hp, List.prod_eq_zero_iff] at h0
    exact absurd (h2 0 h0) (by norm_num)
  have hx : ∀ x ∈ l, x ≤ N := fun x hx => by
    rw [← hp]; exact Nat.le_of_dvd (hp ▸ hN) (List.dvd_prod hx)
  refine ⟨l.map (fun x : ℕ => (⟨x % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1))), ?_, ?_⟩
  · show (List.map _ l).length ≤ N
    rw [List.length_map]
    have h1 := List.pow_length_le_prod l 2 h2
    have h3 := Nat.lt_two_pow_self (n := l.length)
    omega
  · rw [List.map_map]
    have : ∀ x ∈ l, (Fin.val ∘ fun x : ℕ => (⟨x % (N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : Fin (N + 1))) x = id x := fun x hxl => by
      simp only [Function.comp_apply, id]
      exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hx x hxl))
    rw [List.map_congr_left this]; exact List.map_id l

/-- `factCount B N` equals an explicit finite sum over the lists of factors `≥ 2` with product `N`, reindexed as sigma-tuples, of `∏ B (s i)`. -/
theorem tcc_factCount_eq (B : ℕ → ℕ) (N : ℕ) :
    factCount B N = ∑ s ∈ (tcc_lists_finite N).toFinset.image
      (List.equivSigmaTuple (α := ℕ)), ∏ i : Fin s.1, B (s.2 i) := by
  unfold factCount
  change ∑ᶠ l ∈ {l : List ℕ | l.prod = N ∧ ∀ x ∈ l, 2 ≤ x}, (l.map B).prod = _
  rw [finsum_mem_eq_finite_toFinset_sum _ (tcc_lists_finite N),
    Finset.sum_image (fun a _ b _ h => (List.equivSigmaTuple (α := ℕ)).injective h)]
  refine Finset.sum_congr rfl fun l _ => ?_
  show _ = ∏ i : Fin l.length, B (l.get i)
  rw [← List.prod_ofFn]
  congr 1
  exact (List.ofFn_getElem_eq_map l B).symm

end Arith


/-- **Node 10 (B4).**  The `GL ι F`-class of a tensor product `⊗ Q̄_i` depends only on the
list `(n_i)` and the `GL_{n_i}(F)`-classes of the `Q̄_i` (conjugate componentwise by `⊗ g_i`).
So if `B m` bounds the number of classes in `QS F m`, the tensor products fall into at most
`factCount B |ι|` classes. -/
theorem tensor_class_count [Fintype F] (B : ℕ → ℕ)
    (hB : ∀ m, 2 ≤ m → (glClass '' QS F m).ncard ≤ B m) :
    SubgroupOrbitBound (⊤ : Subgroup (GL ι F))
      {D | ∃ (k : ℕ) (n : Fin k → ℕ) (Q : ∀ i, Subgroup (Matrix.SpecialLinearGroup (Fin (n i)) F)),
        (∀ i, 2 ≤ n i) ∧ (∀ i, Q i ∈ QS F (n i)) ∧ IsTensorOf D n Q}
      (factCount B (Fintype.card ι)) := by
  classical
  set N := Fintype.card ι with hN
  have hreps : ∀ m, ∃ S : Finset (Subgroup (Matrix.SpecialLinearGroup (Fin m) F)),
      (2 ≤ m → S.card ≤ B m ∧ ∀ T ∈ QS F m, ∃ T' ∈ S, glClass T = glClass T') := by
    intro m
    by_cases hm : 2 ≤ m
    · obtain ⟨S, h1, h2⟩ := tcc_exists_reps m (B m) (hB m hm)
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hm⟩
  choose repsF hrepsF using hreps
  let σ := List.equivSigmaTuple (α := ℕ)
  let Jf : Finset (Σ k, Fin k → ℕ) := (tcc_lists_finite N).toFinset.image σ
  let Rs : (Σ k, Fin k → ℕ) → Finset (Subgroup (GL ι F)) := fun s =>
    (Fintype.piFinset fun i : Fin s.1 => repsF (s.2 i)).image (fun Q' => tccRepAny ι s.2 Q')
  refine ⟨↑(Jf.biUnion Rs), ?_, ?_⟩
  · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset, tcc_factCount_eq]
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun s hs => ?_)
    refine Finset.card_image_le.trans ?_
    rw [Fintype.card_piFinset]
    refine Finset.prod_le_prod' fun i _ => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hs
    have h2 : 2 ≤ l.get i := (Set.Finite.mem_toFinset _ |>.1 hl).2 _ (List.get_mem _ _)
    exact (hrepsF _ h2).1
  · rintro D ⟨k, n, Q, h2, hQS, hT⟩
    have hcard : N = ∏ i, n i := by
      obtain ⟨e, _⟩ := hT
      rw [hN, Fintype.card_congr e, Fintype.card_pi]
      simp
    have hJ : (⟨k, n⟩ : Σ k, Fin k → ℕ) ∈ Jf := by
      refine Finset.mem_image.2 ⟨List.ofFn n, ?_, ?_⟩
      · rw [Set.Finite.mem_toFinset]
        refine ⟨by rw [List.prod_ofFn, hcard], fun x hx => ?_⟩
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact h2 i
      · exact σ.apply_symm_apply ⟨k, n⟩
    have hex : ∀ i, ∃ T' ∈ repsF (n i), glClass (Q i) = glClass T' := fun i =>
      ((hrepsF (n i) (h2 i)).2 (Q i) (hQS i))
    choose Q' hQ'1 hQ'2 using hex
    obtain ⟨g, hg⟩ := tcc_core hT hQ'2
    refine ⟨tccRepAny ι n Q', ?_, g, Subgroup.mem_top _, hg⟩
    simp only [Finset.coe_biUnion, Set.mem_iUnion]
    refine ⟨⟨k, n⟩, hJ, ?_⟩
    simp only [Finset.mem_coe, Rs, Finset.mem_image]
    exact ⟨Q', Fintype.mem_piFinset.2 hQ'1, rfl⟩

end NikolovSegal.MS.Forms.AbsIrr
