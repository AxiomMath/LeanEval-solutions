module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilNeron
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilRankCurve
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.NeronProofs.Restrict

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# The rank-one condition from the fibre relation (G5): the linear algebra

`rankOne_aux`: abstract form of `rankOneData_of_fibre` (any closed immersion `ι : C ⟶ S` of a smooth
curve satisfying the geometric hypotheses `hRange`, `hInter`, `hnot`).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense.Rk

section

variable {S : Scheme.{u}} [IsIntegral S] [IsLocallyNoetherian S] [IsNormal S] {K : Type u} [Field K]
  {gS : S ⟶ Spec (.of K)} {W : Type u}
  {L : S.Modules} [SheafOfModules.IsInvertible S.presheaf S.ringCatSheaf.2 L]
  {s₀ s₁ : Γ(L, ⊤)} {c : Option W → CodimOne S}

theorem rankOne_aux [Fintype W] (P : PencilData gS L s₀ s₁ c)
    {C : Scheme.{u}} [IsIntegral C] [IsLocallyNoetherian C] [CompactSpace C] (ι : C ⟶ S)
    [IsClosedImmersion ι] (f : C ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    (hCV : Set.range ι ⊆ P.V)
    (hRange : ∀ q, P.p q ∈ Set.range ι)
    (hInter : ∀ i, closure {(c i).1} ∩ Set.range ι ⊆ Set.range P.p)
    (hnot : ∀ i, ¬ Set.range ι ⊆ closure {(c i).1})
    (hfib : ∃ (μ : ℕ) (e : Option W → ℕ), 0 < μ ∧ ∀ y : C, ι y ∈ Set.range P.p →
        μ * (intersMult ι y P.b.1).toNat = ∑ i, e i * (intersMult ι y (c i).1).toNat)
    (hrel : RelStmt P.V P.BF P.p ι hCV) (hbad : P.badDiv = ∅) (i : Option W) :
    RankOneData P.V ι hCV (c i) := by
  classical
  obtain ⟨μ, e, hμ, hfib⟩ := hfib
  have hemb : Topology.IsClosedEmbedding ι := ι.isClosedEmbedding
  have hclosed : ∀ q (y : C), ι y = P.p q → IsClosed ({y} : Set C) := fun q y hy =>
    hemb.isClosed_iff_image_isClosed.2 (by rw [Set.image_singleton, hy]; exact P.p_closed q)
  choose y hy using hRange
  let pu : Fin P.r → CodimOne C := fun q =>
    ⟨y q, coheight_eq_one_of_isClosed f (y q) (hclosed q (y q) (hy q))⟩
  have hpu : ∀ q, ι (pu q).1 = P.p q := hy
  -- the set of base points on `D_i`
  set R : Finset (Fin P.r) := Finset.univ.filter (fun q => P.p q ∈ closure {(c i).1}) with hR
  have hmemR : ∀ q, q ∈ R ↔ P.p q ∈ closure {(c i).1} := fun q => by simp [hR]
  let eR : R ≃ Fin R.card := R.equivFin
  have hRpos : 0 < R.card := by
    obtain ⟨q, hq, -⟩ := P.private_pt i
    exact Finset.card_pos.2 ⟨q, (hmemR q).2 hq⟩
  let pts : Fin R.card → CodimOne C := fun j => pu (eR.symm j).1
  have hpts_inj : Function.Injective pts := by
    intro j j' h
    have h1 : P.p (eR.symm j).1 = P.p (eR.symm j').1 := by
      rw [← hpu, ← hpu]; exact congrArg (fun z : CodimOne C => ι z.1) h
    exact eR.symm.injective (Subtype.ext (P.p_inj h1))
  have hpts : closure {(c i).1} ∩ Set.range ι = ι '' Set.range (fun j => (pts j).1) := by
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      obtain ⟨q, rfl⟩ := hInter i ⟨hx1, hx2⟩
      refine ⟨(pts (eR ⟨q, (hmemR q).2 hx1⟩)).1, ⟨_, rfl⟩, ?_⟩
      simp only [pts, Equiv.symm_apply_apply]
      exact hpu q
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨?_, ⟨_, rfl⟩⟩
      have := (hmemR (eR.symm j).1).1 (eR.symm j).2
      simpa [pts, hpu] using this
  refine ⟨R.card, hRpos, pts, hpts_inj, hpts, fun j => ((intersMult ι (pts j).1 (c i).1).toNat : ℤ), ?_⟩
  rintro a ⟨q0, hq0, hmem⟩
  -- extend `a` by zero
  let a' : Fin P.r → ℤ := fun q => if h : q ∈ R then a (eR ⟨q, h⟩) else 0
  have hsum : ∑ q, a' q • ptClass (pu q) = ∑ j, a j • ptClass (pts j) := by
    have h1 : ∑ q, a' q • ptClass (pu q) = ∑ q ∈ R, a' q • ptClass (pu q) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_
      simp [a', hq]
    rw [h1, ← Finset.sum_coe_sort R, ← Equiv.sum_comp eR.symm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a', pts]
  have hmem' : (q0 : ℤ) • ∑ q, a' q • ptClass (pu q) ∈ ImCl P.V (liftV P.V ι hCV) := by
    rw [hsum]; exact hmem
  obtain ⟨b, hb⟩ := (hrel a' pu hpu).1 ⟨q0, hq0, hmem'⟩
  -- reindex `b`
  haveI hemp : IsEmpty ↥P.badDiv := ⟨fun y => Finset.eq_empty_iff_forall_notMem.1 hbad y.1 y.2⟩
  let M : Fin P.r → Option (Option W) → ℕ :=
    fun q o => (intersMult ι (pu q).1 (P.B (Sum.inl o)).1).toNat
  let b' : Option (Option W) → ℚ := fun o => b ((Fintype.equivFin P.Idx) (Sum.inl o))
  have hb' : ∀ q, (a' q : ℚ) = ∑ o, (M q o : ℚ) * b' o := by
    intro q
    rw [hb q, ← Equiv.sum_comp (Fintype.equivFin P.Idx), Fintype.sum_sum_type]
    have h0 : ∑ y : ↥P.badDiv, ((intersMult ι (pu q).1
        (P.BF ((Fintype.equivFin P.Idx) (Sum.inr y))).1).toNat : ℚ) *
        b ((Fintype.equivFin P.Idx) (Sum.inr y)) = 0 :=
      Finset.sum_eq_zero fun y _ => (hemp.false y).elim
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp [M, b', PencilData.BF]
  have hMzero : ∀ q i'', P.p q ∉ closure {(c i'').1} → M q (some i'') = 0 := by
    intro q i'' h
    have : ¬ (c i'').1 ⤳ ι (pu q).1 := by
      rw [specializes_iff_mem_closure, hpu]; exact h
    simp [M, PencilData.B, intersMult_eq_zero_of_not_specializes ι _ _ this]
  have hMpos : ∀ q i'', P.p q ∈ closure {(c i'').1} → 1 ≤ M q (some i'') := by
    intro q i'' h
    have hsp : (c i'').1 ⤳ ι (pu q).1 := by
      rw [specializes_iff_mem_closure, hpu]; exact h
    exact (intersMult_pos_X P.V P.hV ι hCV (c i'') (hnot i'') (pu q) hsp).2
  have hMb : ∀ q, μ * M q none = ∑ i'', e i'' * M q (some i'') := by
    intro q
    exact hfib (pu q).1 ⟨q, (hpu q).symm⟩
  have hsplit : ∀ q, (a' q : ℚ) = (M q none : ℚ) * b' none +
      ∑ i'', (M q (some i'') : ℚ) * b' (some i'') := by
    intro q
    rw [hb' q, Fintype.sum_option]
  set β : ℚ := b' none with hβ
  -- Claim 1
  have hclaim1 : ∀ i'', i'' ≠ i → (μ : ℚ) * b' (some i'') = - (e i'' : ℚ) * β := by
    intro i'' hne
    obtain ⟨q, hq1, hq2⟩ := P.private_pt i''
    have hqR : q ∉ R := fun h => hq2 i (Ne.symm hne) ((hmemR q).1 h)
    have ha0 : a' q = 0 := by simp [a', hqR]
    have h0 := hsplit q
    rw [ha0] at h0
    have hsum0 : ∑ i', (M q (some i') : ℚ) * b' (some i') = (M q (some i'') : ℚ) * b' (some i'') := by
      refine Finset.sum_eq_single i'' (fun i' _ hi' => ?_) (by simp)
      rw [hMzero q i' (hq2 i' hi'), Nat.cast_zero, zero_mul]
    rw [hsum0] at h0
    have hMb' : (μ : ℚ) * M q none = (e i'' : ℚ) * M q (some i'') := by
      have := hMb q
      have h2 : ∑ i', e i' * M q (some i') = e i'' * M q (some i'') := by
        refine Finset.sum_eq_single i'' (fun i' _ hi' => ?_) (by simp)
        rw [hMzero q i' (hq2 i' hi'), mul_zero]
      rw [h2] at this
      exact_mod_cast this
    have hpos : (M q (some i'') : ℚ) ≠ 0 := by
      have := hMpos q i'' hq1
      positivity
    have : (M q (some i'') : ℚ) * ((μ : ℚ) * b' (some i'') + (e i'' : ℚ) * β) = 0 := by
      calc (M q (some i'') : ℚ) * ((μ : ℚ) * b' (some i'') + (e i'' : ℚ) * β)
          = (μ : ℚ) * ((M q none : ℚ) * β + (M q (some i'') : ℚ) * b' (some i'')) := by
            linear_combination (-β) * hMb'
        _ = 0 := by rw [← h0]; simp
    have := (mul_eq_zero.1 this).resolve_left hpos
    linarith
  set lam : ℚ := (e i : ℚ) * β + (μ : ℚ) * b' (some i) with hlam
  have hclaim2 : ∀ q, (μ : ℚ) * a' q = (M q (some i) : ℚ) * lam := by
    intro q
    have hMbQ : (μ : ℚ) * (M q none : ℚ) = ∑ i'', (e i'' : ℚ) * (M q (some i'') : ℚ) := by
      exact_mod_cast hMb q
    have h1 : (μ : ℚ) * a' q = ∑ i'', (M q (some i'') : ℚ) * ((e i'' : ℚ) * β + (μ : ℚ) * b' (some i'')) := by
      rw [hsplit q]
      calc (μ : ℚ) * ((M q none : ℚ) * β + ∑ i'', (M q (some i'') : ℚ) * b' (some i''))
          = ((μ : ℚ) * (M q none : ℚ)) * β + ∑ i'', (μ : ℚ) * ((M q (some i'') : ℚ) * b' (some i'')) := by
            rw [mul_add, ← mul_assoc, Finset.mul_sum]
        _ = (∑ i'', (e i'' : ℚ) * (M q (some i'') : ℚ)) * β + ∑ i'', (μ : ℚ) * ((M q (some i'') : ℚ) * b' (some i'')) := by
            rw [hMbQ]
        _ = _ := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i'' _ => ?_
            ring
    rw [h1]
    refine (Finset.sum_eq_single i (fun i'' _ hne => ?_) (by simp)).trans rfl
    have := hclaim1 i'' hne
    have h0 : (e i'' : ℚ) * β + (μ : ℚ) * b' (some i'') = 0 := by linarith
    rw [h0, mul_zero]
  refine ⟨lam.num, (μ : ℤ) * lam.den, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast hμ.ne') (by exact_mod_cast lam.den_ne_zero)
  · funext j
    have hq := hclaim2 (eR.symm j).1
    have hq1 : a' (eR.symm j).1 = a j := by simp [a']
    have hq2 : M (eR.symm j).1 (some i) = (intersMult ι (pts j).1 (c i).1).toNat := rfl
    rw [hq1, hq2] at hq
    have hnd : lam * lam.den = lam.num := Rat.mul_den_eq_num lam
    simp only [Pi.smul_apply, smul_eq_mul]
    have : (((μ : ℤ) * lam.den * a j : ℤ) : ℚ) = ((lam.num * (intersMult ι (pts j).1 (c i).1).toNat : ℤ) : ℚ) := by
      push_cast
      rw [← hnd]
      linear_combination (lam.den : ℚ) * hq
    exact_mod_cast this

end

end KLOS.Lsim.Dense.Rk

end
