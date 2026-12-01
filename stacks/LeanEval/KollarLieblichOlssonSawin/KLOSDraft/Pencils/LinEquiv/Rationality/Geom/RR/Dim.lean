module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Arch
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Rationality.Geom.RR.Count

set_option maxSynthPendingDepth 3

/-!
# Riemann–Roch lower bound: dimension count

Let `t` be transcendental, `Z = {W place : t⁻¹ ∉ W}` (places where `t` has a zero).
* `card_le`: any finite set of such places has at most `[F:k(t)]` elements; so `Z` is finite.
* `count_main`: for `A` a finite dimensional subspace with `t^N A` regular on `S ∋ V`,
  `dim A + N ≤ dim {f ∈ A regular on S∖{V}} + [F:k(t)]·N`.
-/

@[expose] public noncomputable section

universe u

namespace KLOS.Rat.RR

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

section helpers

variable {W : ValuationSubring F}

lemma val_le_one_of_pl (hW : IsPl k W) (a : k) : W.valuation (algebraMap k F a) ≤ 1 :=
  (W.valuation_le_one_iff _).2 (hW.2 a)

lemma val_alg_eq_one (hW : IsPl k W) {a : k} (ha : a ≠ 0) :
    W.valuation (algebraMap k F a) = 1 := by
  apply le_antisymm (val_le_one_of_pl hW a)
  have h := val_le_one_of_pl hW a⁻¹
  have h2 : W.valuation (algebraMap k F a) * W.valuation (algebraMap k F a⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
  calc (1 : W.ValueGroup) = _ := h2.symm
    _ ≤ W.valuation (algebraMap k F a) := mul_le_of_le_one_right' h

lemma val_t_lt_one {t : F} (h : t⁻¹ ∉ W) : t ≠ 0 ∧ W.valuation t < 1 := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h (by simpa using W.zero_mem)
  refine ⟨ht0, ?_⟩
  have h1 : ¬ W.valuation t⁻¹ ≤ 1 := fun h' => h ((W.valuation_le_one_iff _).1 h')
  rw [not_le, map_inv₀] at h1
  have hpos : 0 < W.valuation t := zero_lt_iff.2 (by simpa using ht0)
  exact (one_lt_inv₀ hpos).1 h1

lemma val_le_one_of_sub_one {e : F} (h : W.valuation (e - 1) ≤ 1) : W.valuation e ≤ 1 := by
  have := W.valuation.map_add_le h (le_of_eq (map_one W.valuation))
  rwa [sub_add_cancel] at this

/-- The subalgebra of elements regular at all places of `S`. -/
def sub (S : Finset (ValuationSubring F)) (hS : ∀ W ∈ S, IsPl k W) : Subalgebra k F where
  carrier := {x | ∀ W ∈ S, x ∈ W}
  mul_mem' := fun ha hb W hW => W.mul_mem _ _ (ha W hW) (hb W hW)
  one_mem' := fun W _ => W.one_mem
  add_mem' := fun ha hb W hW => W.add_mem _ _ (ha W hW) (hb W hW)
  zero_mem' := fun W _ => W.zero_mem
  algebraMap_mem' := fun a W hW => (hS W hW).2 a

lemma val_of_mem_tPow {S : Finset (ValuationSubring F)} (hS : ∀ W ∈ S, IsPl k W) {t : F} {N : ℕ}
    {x : F} (hx : x ∈ tPow t N (sub S hS)) {W : ValuationSubring F} (hW : W ∈ S) :
    W.valuation x ≤ W.valuation t ^ N := by
  obtain ⟨m, hm, rfl⟩ := mem_tPow.1 hx
  rw [map_mul, map_pow]
  exact mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (hm W hW))

lemma indep_of {ι : Type*} [Fintype ι] {t : F} {N : ℕ} {M : Subalgebra k F} (z : ι → F)
    (h : ∀ g : ι → k, ∑ i, g i • z i ∈ tPow t N M → ∀ i, g i = 0) :
    LinearIndependent k (fun i => (tPow t N M).mkQ (z i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  apply h g
  have : (tPow t N M).mkQ (∑ i, g i • z i) = 0 := by simpa [map_sum] using hg
  rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this

lemma poly_val (hW : IsPl k W) {t : F} (ht0 : t ≠ 0) (htv : W.valuation t < 1) {N : ℕ}
    (d : Fin N → k)
    (h : W.valuation (∑ j : Fin N, algebraMap k F (d j) * t ^ (j : ℕ)) ≤ W.valuation t ^ N) :
    ∀ j, d j = 0 := by
  classical
  by_contra hne
  push Not at hne
  have hFs : (Finset.univ.filter (fun j => d j ≠ 0)).Nonempty := by
    obtain ⟨j, hj⟩ := hne
    exact ⟨j, by simpa using hj⟩
  set j0 := (Finset.univ.filter (fun j => d j ≠ 0)).min' hFs with hj0
  have hd0 : d j0 ≠ 0 := by
    have := Finset.min'_mem _ hFs
    simpa using this
  have hmin : ∀ j, d j ≠ 0 → j0 ≤ j := fun j hj =>
    Finset.min'_le _ _ (by simpa using hj)
  have hpos : 0 < W.valuation t := zero_lt_iff.2 (by simpa using ht0)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at h
  have hrest : W.valuation (∑ j ∈ Finset.univ.erase j0, algebraMap k F (d j) * t ^ (j : ℕ))
      ≤ W.valuation t ^ ((j0 : ℕ) + 1) := by
    apply Valuation.map_sum_le
    intro j hj
    by_cases hd : d j = 0
    · simp [hd]
    · have h1 : j0 ≤ j := hmin j hd
      have h2 : j ≠ j0 := Finset.ne_of_mem_erase hj
      have h3 : (j0 : ℕ) + 1 ≤ j := by
        have : j0 < j := lt_of_le_of_ne h1 (Ne.symm h2)
        exact this
      rw [map_mul, val_alg_eq_one hW hd, one_mul, map_pow]
      exact pow_le_pow_of_le_one hpos.le htv.le h3
  have hfirst : W.valuation (algebraMap k F (d j0) * t ^ (j0 : ℕ)) = W.valuation t ^ (j0 : ℕ) := by
    rw [map_mul, val_alg_eq_one hW hd0, one_mul, map_pow]
  have hlt : W.valuation t ^ ((j0 : ℕ) + 1) < W.valuation t ^ (j0 : ℕ) :=
    pow_lt_pow_right_of_lt_one₀ hpos htv (Nat.lt_succ_self _)
  have heq := Valuation.map_add_eq_of_lt_left W.valuation (hrest.trans_lt hlt |>.trans_eq hfirst.symm)
  rw [heq, hfirst] at h
  have : W.valuation t ^ N < W.valuation t ^ (j0 : ℕ) :=
    pow_lt_pow_right_of_lt_one₀ hpos htv j0.2
  exact absurd h (not_le.2 this)

end helpers

theorem card_le (htr : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (S : Finset (ValuationSubring F))
    (hS : ∀ W ∈ S, IsPl k W ∧ t⁻¹ ∉ W) :
    S.card ≤ Module.finrank (IntermediateField.adjoin k {t}) F := by
  classical
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hpl : ∀ W ∈ S, IsPl k W := fun W hW => (hS W hW).1
  have htv : ∀ W ∈ S, W.valuation t < 1 := fun W hW => (val_t_lt_one (hS W hW).2).2
  have hex : ∀ W ∈ S, ∃ e : F, W.valuation (e - 1) ≤ W.valuation t ^ 1 ∧
      ∀ W' ∈ S.erase W, W'.valuation e ≤ W'.valuation t ^ 1 := fun W hW =>
    exists_idem htr (hpl W hW) (S.erase W)
      (fun W' h' => ⟨hpl W' (Finset.mem_of_mem_erase h'), Finset.ne_of_mem_erase h'⟩) ht0 1
  choose! e he1 he2 using hex
  have htM : t ∈ sub S hpl := fun W hW => (W.valuation_le_one_iff t).1 (htv W hW).le
  have heM : ∀ W ∈ S, e W ∈ sub S hpl := by
    intro W hW W' hW'
    rw [← W'.valuation_le_one_iff]
    by_cases h : W' = W
    · subst h
      exact val_le_one_of_sub_one ((he1 W' hW').trans (by simpa using (htv W' hW').le))
    · exact (he2 W hW W' (Finset.mem_erase.2 ⟨h, hW'⟩)).trans (by simpa using (htv W' hW').le)
  have hind0 : LinearIndependent k
      (fun W : S => (tPow t 1 (sub S hpl)).mkQ (e W)) := by
    apply indep_of
    intro g hg
    have hs : ∀ W ∈ S, W.valuation (∑ W' : S, g W' • e W') ≤ W.valuation t ^ 1 :=
      fun W hW => val_of_mem_tPow hpl hg hW
    intro W0
    by_contra hg0
    have hv := val_alg_eq_one (hpl W0 W0.2) hg0
    have hid : algebraMap k F (g W0) = (∑ W' : S, g W' • e W') -
        ∑ W' ∈ Finset.univ.erase W0, algebraMap k F (g W') * e W' -
        algebraMap k F (g W0) * (e W0 - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ W0)]
      simp only [Algebra.smul_def]
      ring
    have hle : W0.1.valuation (algebraMap k F (g W0)) ≤ W0.1.valuation t ^ 1 := by
      rw [hid]
      refine W0.1.valuation.map_sub_le (W0.1.valuation.map_sub_le (hs W0 W0.2) ?_) ?_
      · apply Valuation.map_sum_le
        intro W hW
        have hne : (W : ValuationSubring F) ≠ W0 := fun h => Finset.ne_of_mem_erase hW (Subtype.ext h)
        rw [map_mul]
        exact (mul_le_mul' (val_le_one_of_pl (hpl W0 W0.2) _)
          (he2 W W.2 W0 (Finset.mem_erase.2 ⟨hne.symm, W0.2⟩))).trans_eq (one_mul _)
      · rw [map_mul]
        exact (mul_le_mul' (val_le_one_of_pl (hpl W0 W0.2) _) (he1 W0 W0.2)).trans_eq (one_mul _)
    rw [hv] at hle
    exact absurd (htv W0 W0.2) (not_lt.2 (by simpa using hle))
  have := count_le ht (sub S hpl) htM 1 (fun i : Fin S.card => e (S.equivFin.symm i))
    (fun i => heM _ (S.equivFin.symm i).2) (hind0.comp S.equivFin.symm (Equiv.injective _))
  simpa using this

theorem finite_zeros (htr : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] :
    {W : ValuationSubring F | IsPl k W ∧ t⁻¹ ∉ W}.Finite := by
  by_contra hinf
  obtain ⟨T, hT, hc⟩ := Set.Infinite.exists_subset_card_eq hinf
    (Module.finrank (IntermediateField.adjoin k {t}) F + 1)
  have := card_le htr ht T (fun W hW => hT hW)
  omega

theorem count_key (htr : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (S : Finset (ValuationSubring F))
    (hS : ∀ W ∈ S, IsPl k W ∧ t⁻¹ ∉ W) {V : ValuationSubring F} (hVS : V ∈ S) (N : ℕ)
    {r : ℕ} (c : Fin r → F) (hcW : ∀ i, ∀ W ∈ S, t ^ N * c i ∈ W)
    (hc : ∀ a : Fin r → k, (∀ W ∈ S, W ≠ V → ∑ i, a i • c i ∈ W) → ∀ i, a i = 0) :
    r + N ≤ Module.finrank (IntermediateField.adjoin k {t}) F * N := by
  classical
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hpl : ∀ W ∈ S, IsPl k W := fun W hW => (hS W hW).1
  have htv : ∀ W ∈ S, W.valuation t < 1 := fun W hW => (val_t_lt_one (hS W hW).2).2
  have hS' : ∀ W ∈ S.erase V, IsPl k W ∧ W ≠ V := fun W hW =>
    ⟨hpl W (Finset.mem_of_mem_erase hW), Finset.ne_of_mem_erase hW⟩
  obtain ⟨e, he1, he2⟩ := exists_idem htr (hpl V hVS) (S.erase V) hS' ht0 N
  have htM : t ∈ sub S hpl := fun W hW => (W.valuation_le_one_iff t).1 (htv W hW).le
  have hvt1 : ∀ W ∈ S, W.valuation t ^ N ≤ 1 := fun W hW => pow_le_one₀ zero_le' (htv W hW).le
  have hvtj : ∀ W ∈ S, ∀ j : ℕ, W.valuation t ^ j ≤ 1 :=
    fun W hW j => pow_le_one₀ zero_le' (htv W hW).le
  have hev : ∀ W ∈ S, W.valuation e ≤ 1 := by
    intro W hW
    by_cases h : W = V
    · subst h
      exact val_le_one_of_sub_one (he1.trans (hvt1 W hW))
    · exact (he2 W (Finset.mem_erase.2 ⟨h, hW⟩)).trans (hvt1 W hW)
  let z : Fin r ⊕ Fin N → F := Sum.elim (fun i => t ^ N * c i) (fun j => t ^ (j : ℕ) * e)
  have hz : ∀ u, z u ∈ sub S hpl := by
    rintro (i | j) W hW
    · exact hcW i W hW
    · show t ^ (j : ℕ) * e ∈ W
      rw [← W.valuation_le_one_iff, map_mul, map_pow]
      exact mul_le_one' (hvtj W hW j) (hev W hW)
  have hind : LinearIndependent k (fun u => (tPow t N (sub S hpl)).mkQ (z u)) := by
    apply indep_of
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [z, Sum.elim_inl, Sum.elim_inr] at hg
    have hs := fun W hW => val_of_mem_tPow hpl hg (W := W) hW
    have hY : ∀ W ∈ S, W ≠ V →
        W.valuation (∑ j : Fin N, g (Sum.inr j) • (t ^ (j : ℕ) * e)) ≤ W.valuation t ^ N := by
      intro W hW hne
      apply Valuation.map_sum_le
      intro j _
      rw [Algebra.smul_def, map_mul, map_mul, map_pow]
      have h1 := he2 W (Finset.mem_erase.2 ⟨hne, hW⟩)
      exact (mul_le_mul' (val_le_one_of_pl (hpl W hW) _)
        (mul_le_mul' (hvtj W hW j) h1)).trans_eq (by simp)
    have hcoef : ∀ i, g (Sum.inl i) = 0 := by
      apply hc
      intro W hW hne
      have hpos : 0 < W.valuation t ^ N := pow_pos (zero_lt_iff.2 (by simpa using ht0)) _
      have heq : t ^ N * ∑ i, g (Sum.inl i) • c i =
          (∑ i, g (Sum.inl i) • (t ^ N * c i) + ∑ j : Fin N, g (Sum.inr j) • (t ^ (j : ℕ) * e))
            - ∑ j : Fin N, g (Sum.inr j) • (t ^ (j : ℕ) * e) := by
        rw [add_sub_cancel_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Algebra.smul_def]; ring
      have hb : W.valuation (t ^ N * ∑ i, g (Sum.inl i) • c i) ≤ W.valuation t ^ N := by
        rw [heq]
        exact W.valuation.map_sub_le (hs W hW) (hY W hW hne)
      rw [map_mul, map_pow] at hb
      have hb' : W.valuation t ^ N * W.valuation (∑ i, g (Sum.inl i) • c i) ≤
          W.valuation t ^ N * 1 := by simpa using hb
      exact (W.valuation_le_one_iff _).1 ((mul_le_mul_iff_right₀ hpos).1 hb')
    have hzero : ∑ i, g (Sum.inl i) • (t ^ N * c i) = 0 := by simp [hcoef]
    rw [hzero, zero_add] at hg
    have hP : V.valuation (∑ j : Fin N, algebraMap k F (g (Sum.inr j)) * t ^ (j : ℕ)) ≤
        V.valuation t ^ N := by
      have hid : ∑ j : Fin N, algebraMap k F (g (Sum.inr j)) * t ^ (j : ℕ) =
          (∑ j : Fin N, g (Sum.inr j) • (t ^ (j : ℕ) * e)) -
          ∑ j : Fin N, algebraMap k F (g (Sum.inr j)) * (t ^ (j : ℕ) * (e - 1)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Algebra.smul_def]; ring
      rw [hid]
      refine V.valuation.map_sub_le (val_of_mem_tPow hpl hg hVS) ?_
      apply Valuation.map_sum_le
      intro j _
      rw [map_mul, map_mul, map_pow]
      exact (mul_le_mul' (val_le_one_of_pl (hpl V hVS) _)
        (mul_le_mul' (hvtj V hVS j) he1)).trans_eq (by simp)
    have hd := poly_val (hpl V hVS) ht0 (htv V hVS) _ hP
    rintro (i | j)
    · exact hcoef i
    · exact hd j
  have := count_le ht (sub S hpl) htM N (fun i : Fin (r + N) => z (finSumFinEquiv.symm i))
    (fun i => hz _) (hind.comp finSumFinEquiv.symm (Equiv.injective _))
  exact this

theorem count_main (htr : Algebra.trdeg k F = 1) {t : F} (ht : Transcendental k t)
    [Module.Finite (IntermediateField.adjoin k {t}) F] (S : Finset (ValuationSubring F))
    (hS : ∀ W ∈ S, IsPl k W ∧ t⁻¹ ∉ W) {V : ValuationSubring F} (hVS : V ∈ S) (N : ℕ)
    (A : Submodule k F) [Module.Finite k A] (hA : ∀ f ∈ A, ∀ W ∈ S, t ^ N * f ∈ W) :
    ∃ B : Submodule k F, B ≤ A ∧ (∀ f ∈ B, ∀ W ∈ S, W ≠ V → f ∈ W) ∧
      Module.finrank k A + N ≤
        Module.finrank k B + Module.finrank (IntermediateField.adjoin k {t}) F * N := by
  classical
  let B : Submodule k F :=
    { carrier := {f | f ∈ A ∧ ∀ W ∈ S, W ≠ V → f ∈ W}
      add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1, fun W hW hne => W.add_mem _ _ (ha.2 W hW hne) (hb.2 W hW hne)⟩
      zero_mem' := ⟨A.zero_mem, fun W _ _ => W.zero_mem⟩
      smul_mem' := fun a f hf => ⟨A.smul_mem a hf.1, fun W hW hne => by
        rw [Algebra.smul_def]
        exact W.mul_mem _ _ ((hS W hW).1.2 a) (hf.2 W hW hne)⟩ }
  have hBA : B ≤ A := fun f hf => hf.1
  refine ⟨B, hBA, fun f hf W hW hne => hf.2 W hW hne, ?_⟩
  let B' : Submodule k A := B.comap A.subtype
  have hfB : Module.finrank k B' = Module.finrank k B :=
    (Submodule.comapSubtypeEquivOfLe hBA).finrank_eq
  have hq := Submodule.finrank_quotient_add_finrank B'
  let bs := Module.finBasis k (A ⧸ B')
  choose c hc using fun i => Submodule.Quotient.mk_surjective B' (bs i)
  have key := count_key htr ht S hS hVS N (fun i => (c i : F)) (fun i W hW => hA _ (c i).2 W hW)
    (by
      intro a ha
      have hX : (∑ i, a i • c i : A) ∈ B' := by
        show ((∑ i, a i • c i : A) : F) ∈ B
        refine ⟨(∑ i, a i • c i : A).2, ?_⟩
        intro W hW hne
        simpa using ha W hW hne
      have h0 : B'.mkQ (∑ i, a i • c i) = 0 := by
        rw [Submodule.mkQ_apply]; exact (Submodule.Quotient.mk_eq_zero B').2 hX
      have h1 : ∑ i, a i • bs i = 0 := by
        rw [map_sum] at h0
        convert h0 using 2 with i
        rw [map_smul, Submodule.mkQ_apply, hc]
      exact Fintype.linearIndependent_iff.1 bs.linearIndependent a h1)
  omega

end KLOS.Rat.RR

end
