module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Basic.DivisorGlue

set_option maxSynthPendingDepth 3

/-!
# Openness of the (ℚ-)Cartier locus

Helper lemmas for `KLOS.isOpen_cartierLocus`, `KLOS.isOpen_qCartierLocus`,
`KLOS.isQCartier_of_forall`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

theorem ord_pow' {f : X.functionField} (hf : f ≠ 0) (k : ℕ) (x : X) :
    X.ord (f ^ k) x = k * X.ord f x := by
  induction k with
  | zero => simpa using ord_one x
  | succ n ih =>
    rw [pow_succ, Scheme.ord_mul (pow_ne_zero n hf) hf, ih]
    push_cast; ring

theorem IsCartierAt.nsmul {D : Div X} {x : X} (h : IsCartierAt D x) (k : ℕ) :
    IsCartierAt (k • D) x := by
  obtain ⟨f, hf, hfD⟩ := h
  refine ⟨f ^ k, pow_ne_zero k hf, fun y hy => ?_⟩
  rw [ord_pow' hf, hfD y hy]
  simp

theorem locallyFinite_ord (f : X.functionField) (x : X) :
    ∃ V ∈ nhds x, {y : CodimOne X | X.ord f y.1 ≠ 0 ∧ (closure {y.1} ∩ V).Nonempty}.Finite := by
  have hloc := ord_mem_weilDivisor X f
  rw [mem_weilDivisor_iff] at hloc
  obtain ⟨V, hV, hfin⟩ := hloc x
  refine ⟨V, hV, ?_⟩
  refine (hfin.preimage (codimOneEquivPrimeDivisor X).injective.injOn).subset ?_
  rintro y ⟨hy, hne⟩
  simp only [Set.mem_preimage, Set.mem_setOf_eq, genericPoint_codimOneEquivPrimeDivisor, hy,
    if_false]
  rwa [PrimeDivisor.support_eq_closure, genericPoint_codimOneEquivPrimeDivisor]

theorem IsCartierAt.exists_open_nhd {D : Div X} (hD : D.IsFin) {x : X} (h : IsCartierAt D x) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ x' ∈ U, IsCartierAt D x' := by
  obtain ⟨f, hf, hfD⟩ := h
  obtain ⟨V, hV, hVfin⟩ := locallyFinite_ord f x
  obtain ⟨V', hV'V, hV'o, hxV'⟩ := mem_nhds_iff.1 hV
  set F : Set (CodimOne X) := {y | X.ord f y.1 ≠ 0 ∧ (closure {y.1} ∩ V').Nonempty} ∪
      Function.support D with hF
  have hFfin : F.Finite := by
    refine Set.Finite.union (hVfin.subset ?_) hD
    rintro y ⟨h1, z, hz1, hz2⟩
    exact ⟨h1, z, hz1, hV'V hz2⟩
  set B : Set (CodimOne X) := {y ∈ F | x ∉ closure {y.1}} with hB
  have hBfin : B.Finite := hFfin.subset fun y hy => hy.1
  refine ⟨V' ∩ ⋂ y ∈ B, (closure {y.1})ᶜ, ?_, ⟨hxV', ?_⟩, ?_⟩
  · exact hV'o.inter (hBfin.isOpen_biInter fun y _ => isClosed_closure.isOpen_compl)
  · simp only [Set.mem_iInter]
    intro y hy
    exact hy.2
  · rintro x' ⟨hx'V, hx'B⟩
    refine ⟨f, hf, fun y hy => ?_⟩
    by_contra hne
    have hyF : y ∈ F := by
      by_cases h0 : X.ord f y.1 = 0
      · right; intro h; apply hne; rw [h0, h]
      · left; exact ⟨h0, x', hy, hx'V⟩
    have : x ∈ closure {y.1} := by
      by_contra hxy
      simp only [Set.mem_iInter] at hx'B
      exact hx'B y ⟨hyF, hxy⟩ hy
    exact hne (hfD y this)

theorem isOpen_cartierLocus' {D : Div X} (hD : D.IsFin) : IsOpen {x | IsCartierAt D x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  obtain ⟨U, hU, hxU, hUc⟩ := IsCartierAt.exists_open_nhd hD hx
  exact ⟨U, fun x' hx' => hUc x' hx', hU, hxU⟩

theorem isFin_nsmul {D : Div X} (hD : D.IsFin) (m : ℕ) : (m • D).IsFin :=
  hD.subset fun y hy h => hy (by simp [h])

theorem isOpen_qCartierLocus' {D : Div X} (hD : D.IsFin) :
    IsOpen {x | ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x} := by
  have : {x | ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x} =
      ⋃ m : {m : ℕ // 0 < m}, {x | IsCartierAt ((m : ℕ) • D) x} := by
    ext x; simp
  rw [this]
  exact isOpen_iUnion fun m => isOpen_cartierLocus' (isFin_nsmul hD m)

theorem isQCartier_of_forall' [CompactSpace X] {D : Div X} (hD : D.IsFin)
    (h : ∀ x : X, ∃ m : ℕ, 0 < m ∧ IsCartierAt (m • D) x) : IsQCartier D := by
  choose m hm hc using h
  have hcov : (⋃ x, {z | IsCartierAt (m x • D) z}) = Set.univ :=
    Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 ⟨z, hc z⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun x => isOpen_cartierLocus' (isFin_nsmul hD (m x))) hcov.ge
  refine ⟨∏ x ∈ t, m x, Finset.prod_pos fun x _ => hm x, fun z => ?_⟩
  obtain ⟨x, hxt, hz⟩ : ∃ x ∈ t, z ∈ {z | IsCartierAt (m x • D) z} := by
    have := ht (Set.mem_univ z)
    simpa using this
  have hdvd : m x ∣ ∏ x ∈ t, m x := Finset.dvd_prod_of_mem _ hxt
  obtain ⟨k, hk⟩ := hdvd
  have := (hz : IsCartierAt (m x • D) z).nsmul k
  rw [smul_smul, mul_comm, ← hk] at this
  exact this

end KLOS

end
