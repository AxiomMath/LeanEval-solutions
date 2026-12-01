module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.ResidueProofs.BertiniPoint.DimCountSpec

set_option maxSynthPendingDepth 3
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Two-row version of `bpDim_isGeneral_prime_avoid` (algebraic core of `leaf_pair_general`)

`A` a finitely generated `k`-algebra, `T ⊂ Spec A` closed of dimension `≤ d`, `φ₁ φ₂ : V → A`
`k`-linear such that at every `𝔭 ∈ T` some `2×2` minor `φ₁ v · φ₂ w - φ₁ w · φ₂ v` is a unit mod `𝔭`
(i.e. `(φ₁, φ₂) : V ⊗ A → A²` is onto at `𝔭`).  For `d < 2c`, a general `(s_i) ∈ V^c` satisfies:
for every `𝔭 ∈ T` some `φ₁ (s_i) ∉ 𝔭` or `φ₂ (s_i) ∉ 𝔭`.

Proof: as `bpDim_isGeneral_prime_avoid` (`BertiniPoint/DimCountSpec.lean`, `DimCountAlgebra.lean`):
in `R = A/I(T)` the `2×2` minors of the `M × 2` matrix `(a_j, a'_j)` generate the unit ideal; for the
generic combinations `B_i = Σ y_ij a_j`, `B'_i = Σ y_ij a'_j` the ideal `(B_i, B'_i)_i ⊂ R[y]` meets
`k[y]` in a nonzero `G`: otherwise some quotient domain `E` has `trdeg_k E ≥ cM` while a nonvanishing
minor `a_{j₀} a'_{j₁} - a_{j₁} a'_{j₀}` makes `y_{i j₀}, y_{i j₁}` algebraic over the other `y_{ij}` and
`R̄`, so `trdeg_k E ≤ d + c (M - 2)`, contradicting `d < 2c`.
-/

@[expose] public noncomputable section

open MvPolynomial KLOS.Bertini

universe u

namespace KLOS.Link.Res.BP


/-- Two-row transcendence degree count: the `y_{ij}` are algebraically independent in `E`, satisfy
the relations from both rows, and some `2×2` minor is nonzero in `E`. -/
theorem bpDim2_card_le (k : Type u) [Field k] {R E : Type u} [CommRing R] [CommRing E] [IsDomain E]
    [Algebra k R] [Algebra k E] [Algebra.FiniteType k R] {M c d : ℕ} (ρ : R →ₐ[k] E)
    (Y : Fin c × Fin M → E) (hY : AlgebraicIndependent k Y) (a a' : Fin M → R) (j0 j1 : Fin M)
    (hj : ρ (a j0) * ρ (a' j1) - ρ (a j1) * ρ (a' j0) ≠ 0)
    (hrel : ∀ i : Fin c, ∑ j, Y (i, j) * ρ (a j) = 0)
    (hrel' : ∀ i : Fin c, ∑ j, Y (i, j) * ρ (a' j) = 0)
    (hgen : ∀ e : E, ∃ q : MvPolynomial (Fin c × Fin M) R,
      e = MvPolynomial.eval₂ (ρ : R →+* E) Y q)
    (hdim : ringKrullDim R ≤ d) : 2 * c ≤ d := by
  classical
  have hne : j0 ≠ j1 := by
    rintro rfl
    apply hj
    ring
  let Rb : Subalgebra k E := ρ.range
  have hsurj : Function.Surjective ρ.rangeRestrict := AlgHom.rangeRestrict_surjective ρ
  haveI : Algebra.FiniteType k Rb := Algebra.FiniteType.of_surjective ρ.rangeRestrict hsurj
  have hRb : ringKrullDim Rb ≤ d :=
    (ringKrullDim_le_of_surjective (ρ.rangeRestrict : R →+* Rb) hsurj).trans hdim
  have htr : Algebra.trdeg k Rb ≤ d := bpDim_trdeg_le_of_ringKrullDim_le k Rb hRb
  let S : Finset (Fin M) := Finset.univ \ {j0, j1}
  let s : Set E := Y '' {p | p.2 ∈ S}
  let A0 : Subalgebra Rb E := Algebra.adjoin Rb s
  have hA0 : ∀ e : E, e ∈ A0 → e ∈ Subalgebra.algebraicClosure A0 E := fun e he =>
    (Subalgebra.algebraicClosure A0 E).algebraMap_mem (⟨e, he⟩ : A0)
  have hRbA : ∀ r : R, ρ r ∈ A0 := fun r =>
    A0.algebraMap_mem (⟨ρ r, ⟨r, rfl⟩⟩ : Rb)
  have hYs : ∀ p : Fin c × Fin M, p.2 ∈ S → Y p ∈ A0 := fun p hp =>
    Algebra.subset_adjoin ⟨p, hp, rfl⟩
  have hYj : ∀ i : Fin c, Y (i, j0) ∈ Subalgebra.algebraicClosure A0 E ∧
      Y (i, j1) ∈ Subalgebra.algebraicClosure A0 E := by
    intro i
    have hsum := hrel i
    have hsum' := hrel' i
    have e0 : ∑ j, Y (i, j) * ρ (a j) = Y (i, j0) * ρ (a j0) + Y (i, j1) * ρ (a j1) +
        ∑ l ∈ S, Y (i, l) * ρ (a l) := by
      have : (Finset.univ : Finset (Fin M)) = {j0, j1} ∪ S := by
        ext x; simp [S]
      rw [this, Finset.sum_union (by simp [S]), Finset.sum_pair hne]
    have e1 : ∑ j, Y (i, j) * ρ (a' j) = Y (i, j0) * ρ (a' j0) + Y (i, j1) * ρ (a' j1) +
        ∑ l ∈ S, Y (i, l) * ρ (a' l) := by
      have : (Finset.univ : Finset (Fin M)) = {j0, j1} ∪ S := by
        ext x; simp [S]
      rw [this, Finset.sum_union (by simp [S]), Finset.sum_pair hne]
    set T0 := ∑ l ∈ S, Y (i, l) * ρ (a l) with hT0
    set T1 := ∑ l ∈ S, Y (i, l) * ρ (a' l) with hT1
    have hT0m : T0 ∈ A0 := A0.sum_mem fun l hl => A0.mul_mem (hYs _ hl) (hRbA _)
    have hT1m : T1 ∈ A0 := A0.sum_mem fun l hl => A0.mul_mem (hYs _ hl) (hRbA _)
    set Δ := ρ (a j0) * ρ (a' j1) - ρ (a j1) * ρ (a' j0) with hΔ
    have hΔm : Δ ∈ A0 := A0.sub_mem (A0.mul_mem (hRbA _) (hRbA _)) (A0.mul_mem (hRbA _) (hRbA _))
    have hy0 : Δ * Y (i, j0) = -T0 * ρ (a' j1) + T1 * ρ (a j1) := by
      rw [e0] at hsum; rw [e1] at hsum'; rw [hΔ]
      linear_combination (ρ (a' j1)) * hsum - (ρ (a j1)) * hsum'
    have hy1 : Δ * Y (i, j1) = T0 * ρ (a' j0) - T1 * ρ (a j0) := by
      rw [e0] at hsum; rw [e1] at hsum'; rw [hΔ]
      linear_combination -(ρ (a' j0)) * hsum + (ρ (a j0)) * hsum'
    have hmk : ∀ (u : E) (hu : u ∈ A0) (y : E), Δ * y = u → y ∈ Subalgebra.algebraicClosure A0 E := by
      intro u hu y hy
      let r : A0 := ⟨Δ, hΔm⟩
      let u' : A0 := ⟨u, hu⟩
      have hr : r ≠ 0 := fun h => hj (congrArg Subtype.val h)
      have halg : IsAlgebraic A0 y := by
        refine ⟨Polynomial.C r * Polynomial.X - Polynomial.C u', ?_, ?_⟩
        · intro h
          have := congrArg (fun q => Polynomial.coeff q 1) h
          simp at this
          exact hr this
        · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
          rw [sub_eq_zero]
          exact hy
      exact halg
    refine ⟨hmk _ ?_ _ hy0, hmk _ ?_ _ hy1⟩
    · exact A0.add_mem (A0.mul_mem (A0.neg_mem hT0m) (hRbA _)) (A0.mul_mem hT1m (hRbA _))
    · exact A0.sub_mem (A0.mul_mem hT0m (hRbA _)) (A0.mul_mem hT1m (hRbA _))
  have hAlg : Algebra.IsAlgebraic A0 E := by
    refine ⟨fun e => ?_⟩
    obtain ⟨q, rfl⟩ := hgen e
    suffices h : MvPolynomial.eval₂ (ρ : R →+* E) Y q ∈ Subalgebra.algebraicClosure A0 E from h
    induction q using MvPolynomial.induction_on with
    | C r => simpa using hA0 _ (hRbA r)
    | add p q hp hq => rw [MvPolynomial.eval₂_add]; exact add_mem hp hq
    | mul_X p n hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
      refine mul_mem hp ?_
      by_cases hn : n.2 ∈ S
      · exact hA0 _ (hYs n hn)
      · have : n.2 = j0 ∨ n.2 = j1 := by
          by_contra h; push Not at h; exact hn (by simp [S, h.1, h.2])
        obtain ⟨i, j⟩ := n
        rcases this with h | h
        · simp only at h; subst h; exact (hYj i).1
        · simp only at h; subst h; exact (hYj i).2
  have h1 : Algebra.trdeg Rb E ≤ Cardinal.mk s :=
    Algebra.IsAlgebraic.trdeg_le_cardinalMk Rb s
  haveI : FaithfulSMul k Rb :=
    (faithfulSMul_iff_algebraMap_injective k Rb).2 (fun x y h => by
      have := congrArg Subtype.val h
      exact (algebraMap k E).injective this)
  haveI : FaithfulSMul Rb E :=
    (faithfulSMul_iff_algebraMap_injective Rb E).2 Subtype.val_injective
  have h2 : Algebra.trdeg k Rb + Algebra.trdeg Rb E = Algebra.trdeg k E := trdeg_add_eq k Rb
  have h3 : Cardinal.mk (ULift.{u} (Fin c × Fin M)) ≤ Algebra.trdeg k E :=
    (hY.comp (fun x : ULift.{u} (Fin c × Fin M) => x.down) ULift.down_injective).cardinalMk_le_trdeg
  have hcardS : S.card + 2 = M := by
    have : S.card = M - 2 := by
      simp only [S]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hne]
      simp
    have hM : 2 ≤ M := by
      have := Finset.card_le_univ ({j0, j1} : Finset (Fin M))
      rw [Finset.card_pair hne] at this
      simpa using this
    omega
  have h4 : Cardinal.mk s ≤ ((c * S.card : ℕ) : Cardinal.{u}) := by
    have h := Cardinal.mk_image_le_lift (f := Y) (s := {p : Fin c × Fin M | p.2 ∈ S})
    rw [Cardinal.lift_id'.{0, u}] at h
    refine h.trans (le_of_eq ?_)
    have : {p : Fin c × Fin M | p.2 ∈ S} = ↑(Finset.univ ×ˢ S : Finset (Fin c × Fin M)) := by
      ext p; simp
    rw [this]
    simp [Finset.card_product]
  have h5 : ((c * M : ℕ) : Cardinal) ≤ (d : Cardinal) + ((c * S.card : ℕ) : Cardinal) := by
    calc ((c * M : ℕ) : Cardinal) = Cardinal.mk (ULift.{u} (Fin c × Fin M)) := by simp
      _ ≤ Algebra.trdeg k E := h3
      _ = Algebra.trdeg k Rb + Algebra.trdeg Rb E := h2.symm
      _ ≤ (d : Cardinal) + ((c * S.card : ℕ) : Cardinal) := by
        gcongr
        exact h1.trans h4
  have h6 : c * M ≤ d + c * S.card := by
    exact_mod_cast h5
  have : c * M = c * S.card + 2 * c := by
    have : M = S.card + 2 := hcardS.symm
    calc c * M = c * (S.card + 2) := by rw [← this]
      _ = _ := by ring
  omega

/-- The `2×2` minors of the rows `a`, `a'` generate the unit ideal; then for `d < 2c` the `2c`
generic combinations generate an ideal meeting `k[y]` in a nonzero polynomial. -/
theorem bpDim2_exists_ne_zero_mem_span (k : Type u) [Field k] (R : Type u) [CommRing R]
    [Algebra k R] [Algebra.FiniteType k R] {M c d : ℕ} (a a' : Fin M → R)
    (ha : Ideal.span (Set.range fun jl : Fin M × Fin M => a jl.1 * a' jl.2 - a jl.2 * a' jl.1) = ⊤)
    (hdim : ringKrullDim R ≤ d) (hdc : d < 2 * c) :
    ∃ G : MvPolynomial (Fin c × Fin M) k, G ≠ 0 ∧
      MvPolynomial.map (algebraMap k R) G ∈
        Ideal.span (Set.range (bpDim_comb c a) ∪ Set.range (bpDim_comb c a')) := by
  classical
  by_contra hcon
  push Not at hcon
  let P := MvPolynomial (Fin c × Fin M) R
  let J : Ideal P := Ideal.span (Set.range (bpDim_comb c a) ∪ Set.range (bpDim_comb c a'))
  let g : MvPolynomial (Fin c × Fin M) k →ₐ[k] P ⧸ J :=
    (Ideal.Quotient.mkₐ k J).comp (MvPolynomial.aeval (fun p => (X p : P)))
  have hg : ∀ G, g G = Ideal.Quotient.mk J (MvPolynomial.map (algebraMap k R) G) := by
    intro G
    have : (MvPolynomial.aeval (fun p => (X p : P)) : MvPolynomial (Fin c × Fin M) k →ₐ[k] P) G
        = MvPolynomial.map (algebraMap k R) G := by
      induction G using MvPolynomial.induction_on with
      | C a => rw [MvPolynomial.aeval_C, MvPolynomial.map_C]; rfl
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p n hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X]
    simp only [g, AlgHom.comp_apply, this]
    rfl
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro G hG
    by_contra hne
    rw [hg] at hG
    exact hcon G hne (Ideal.Quotient.eq_zero_iff_mem.1 hG)
  let M0 : Submonoid (P ⧸ J) := Submonoid.map g (nonZeroDivisors (MvPolynomial (Fin c × Fin M) k))
  have hdisj : Disjoint ((⊥ : Ideal (P ⧸ J)) : Set (P ⧸ J)) M0 := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y, hy, rfl⟩
    have hy0 : g y = 0 := hx
    have : y = 0 := (map_eq_zero_iff g hginj).1 hy0
    subst this
    exact zero_notMem_nonZeroDivisors hy
  obtain ⟨𝔓, h𝔓, -, hd⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (P ⧸ J)) M0 hdisj
  haveI := h𝔓
  let E := (P ⧸ J) ⧸ 𝔓
  let ρ : R →ₐ[k] E := IsScalarTower.toAlgHom k R E
  let Y : Fin c × Fin M → E := fun p => Ideal.Quotient.mk 𝔓 (Ideal.Quotient.mk J (X p))
  have hπ : ∀ q : P, Ideal.Quotient.mk 𝔓 (Ideal.Quotient.mk J q) =
      MvPolynomial.eval₂ (ρ : R →+* E) Y q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.eval₂_C]; rfl
    | add p q hp hq => rw [MvPolynomial.eval₂_add, ← hp, ← hq, map_add, map_add]
    | mul_X p n hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp, map_mul, map_mul]
  have hgen : ∀ e : E, ∃ q : P, e = MvPolynomial.eval₂ (ρ : R →+* E) Y q := by
    intro e
    obtain ⟨e', rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective e'
    exact ⟨q, hπ q⟩
  have hY : AlgebraicIndependent k Y := by
    have hfac : (MvPolynomial.aeval Y : MvPolynomial (Fin c × Fin M) k →ₐ[k] E) =
        (Ideal.Quotient.mkₐ k 𝔓).comp g := by
      apply MvPolynomial.algHom_ext
      intro p
      simp [g, Y]
    show Function.Injective (MvPolynomial.aeval Y)
    rw [hfac, injective_iff_map_eq_zero]
    intro G hG
    by_contra hne
    have hmem : g G ∈ (𝔓 : Set (P ⧸ J)) := by
      have : Ideal.Quotient.mk 𝔓 (g G) = 0 := hG
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    exact Set.disjoint_left.1 hd hmem ⟨G, mem_nonZeroDivisors_of_ne_zero hne, rfl⟩
  have hrel : ∀ i : Fin c, ∑ j, Y (i, j) * ρ (a j) = 0 := by
    intro i
    have hmem : bpDim_comb c a i ∈ J := Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    have h0 : Ideal.Quotient.mk 𝔓 (Ideal.Quotient.mk J (bpDim_comb c a i)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
    rw [hπ] at h0
    simpa [bpDim_comb, MvPolynomial.eval₂_sum] using h0
  have hrel' : ∀ i : Fin c, ∑ j, Y (i, j) * ρ (a' j) = 0 := by
    intro i
    have hmem : bpDim_comb c a' i ∈ J := Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    have h0 : Ideal.Quotient.mk 𝔓 (Ideal.Quotient.mk J (bpDim_comb c a' i)) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero]
    rw [hπ] at h0
    simpa [bpDim_comb, MvPolynomial.eval₂_sum] using h0
  obtain ⟨jl, hjl⟩ : ∃ jl : Fin M × Fin M, ρ (a jl.1 * a' jl.2 - a jl.2 * a' jl.1) ≠ 0 := by
    by_contra hall
    push Not at hall
    have : Ideal.span (Set.range fun jl : Fin M × Fin M => a jl.1 * a' jl.2 - a jl.2 * a' jl.1)
        ≤ RingHom.ker (ρ : R →+* E) := by
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact hall j
    rw [ha] at this
    have h1 : (1 : R) ∈ RingHom.ker (ρ : R →+* E) := this trivial
    simp at h1
  have hjl' : ρ (a jl.1) * ρ (a' jl.2) - ρ (a jl.2) * ρ (a' jl.1) ≠ 0 := by
    simpa using hjl
  have := bpDim2_card_le k ρ Y hY a a' jl.1 jl.2 hjl' hrel hrel' hgen hdim
  omega

/-- Specialising the generic combinations of both rows at a point where `G` does not vanish. -/
theorem bpDim2_span_eq_top_of_eval {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
    {M c : ℕ} (a a' : Fin M → R) (G : MvPolynomial (Fin c × Fin M) k)
    (hG : MvPolynomial.map (algebraMap k R) G ∈
      Ideal.span (Set.range (bpDim_comb c a) ∪ Set.range (bpDim_comb c a')))
    (y : Fin c → Fin M → k) (hy : MvPolynomial.eval (fun p => y p.1 p.2) G ≠ 0) :
    Ideal.span (Set.range (fun i : Fin c => ∑ j, y i j • a j) ∪
      Set.range (fun i : Fin c => ∑ j, y i j • a' j)) = ⊤ := by
  classical
  let ev : MvPolynomial (Fin c × Fin M) R →+* R :=
    MvPolynomial.eval (fun p => algebraMap k R (y p.1 p.2))
  have h1 := Ideal.mem_map_of_mem ev hG
  rw [Ideal.map_span] at h1
  have h2 : Ideal.span (ev '' (Set.range (bpDim_comb c a) ∪ Set.range (bpDim_comb c a'))) ≤
      Ideal.span (Set.range (fun i : Fin c => ∑ j, y i j • a j) ∪
        Set.range (fun i : Fin c => ∑ j, y i j • a' j)) := by
    apply Ideal.span_mono
    rintro _ ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · exact Or.inl ⟨i, by simp [ev, bpDim_comb, Algebra.smul_def]⟩
    · exact Or.inr ⟨i, by simp [ev, bpDim_comb, Algebra.smul_def]⟩
  have h3 := h2 h1
  have h4 : ev (MvPolynomial.map (algebraMap k R) G) =
      algebraMap k R (MvPolynomial.eval (fun p => y p.1 p.2) G) := by
    simp only [ev]
    rw [MvPolynomial.eval_map]
    have := MvPolynomial.eval₂_comp_left (algebraMap k R) (RingHom.id k) (fun p => y p.1 p.2) G
    exact this.symm
  rw [h4] at h3
  exact Ideal.eq_top_of_isUnit_mem _ h3 ((isUnit_iff_ne_zero.2 hy).map _)

theorem bpDim2_isGeneral_prime_avoid {k : Type u} [Field k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {V : Type u} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (φ₁ φ₂ : V →ₗ[k] A) (T : Set (PrimeSpectrum A)) (hT : IsClosed T)
    {d : ℕ} (hd : topologicalKrullDim T ≤ d)
    (hgen : ∀ 𝔭 ∈ T, ∃ v w, φ₁ v * φ₂ w - φ₁ w * φ₂ v ∉ 𝔭.asIdeal) (c : ℕ) (hdc : d < 2 * c) :
    IsGeneral (k := k) (V := Fin c → V)
      (fun s => ∀ 𝔭 ∈ T, ∃ i, φ₁ (s i) ∉ 𝔭.asIdeal ∨ φ₂ (s i) ∉ 𝔭.asIdeal) := by
  classical
  let J0 : Ideal A := PrimeSpectrum.vanishingIdeal T
  let R := A ⧸ J0
  let mk : A →ₐ[k] R := Ideal.Quotient.mkₐ k J0
  have hmk : Function.Surjective mk := Ideal.Quotient.mk_surjective
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.of_surjective mk hmk
  have hJ0 : ∀ 𝔭 ∈ T, J0 ≤ 𝔭.asIdeal := fun 𝔭 h f hf =>
    (PrimeSpectrum.mem_vanishingIdeal _ _).1 hf 𝔭 h
  have hcomap : ∀ 𝔮 : PrimeSpectrum R, PrimeSpectrum.comap (mk : A →+* R) 𝔮 ∈ T := by
    intro 𝔮
    rw [← hT.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure]
    intro f hf
    show f ∈ (Ideal.comap (mk : A →+* R) 𝔮.asIdeal)
    show mk f ∈ 𝔮.asIdeal
    have : mk f = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
    rw [this]; exact zero_mem _
  have hdimR : ringKrullDim R ≤ d := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    refine le_trans ?_ hd
    have hind : Topology.IsInducing (PrimeSpectrum.comap (mk : A →+* R)) :=
      (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ (mk : A →+* R) hmk).isInducing
    exact (hind.codRestrict hcomap).topologicalKrullDim_le
  let b := Module.finBasis k V
  let a : Fin (Module.finrank k V) → R := fun j => mk (φ₁ (b j))
  let a' : Fin (Module.finrank k V) → R := fun j => mk (φ₂ (b j))
  have hexp : ∀ v, mk (φ₁ v) = ∑ j, b.repr v j • a j := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
  have hexp' : ∀ v, mk (φ₂ v) = ∑ j, b.repr v j • a' j := fun v => by
    conv_lhs => rw [← b.sum_repr v]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
  have ha : Ideal.span (Set.range fun jl : Fin (Module.finrank k V) × Fin (Module.finrank k V) =>
      a jl.1 * a' jl.2 - a jl.2 * a' jl.1) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    let 𝔮 : PrimeSpectrum R := ⟨𝔪, h𝔪.isPrime⟩
    obtain ⟨v, w, hvw⟩ := hgen _ (hcomap 𝔮)
    apply hvw
    show mk (φ₁ v * φ₂ w - φ₁ w * φ₂ v) ∈ 𝔪
    have hexpand : mk (φ₁ v * φ₂ w - φ₁ w * φ₂ v) =
        ∑ j, ∑ l, (b.repr v j * b.repr w l) • (a j * a' l - a l * a' j) := by
      rw [map_sub, map_mul, map_mul, hexp v, hexp' w, hexp w, hexp' v]
      simp only [Algebra.smul_def, map_mul]
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
      have e2 : ∑ j, ∑ l, algebraMap k R (b.repr v j) * algebraMap k R (b.repr w l) *
          (a l * a' j) = ∑ j, ∑ l, algebraMap k R (b.repr w j) * a j *
          (algebraMap k R (b.repr v l) * a' l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      have e1 : ∑ j, ∑ l, algebraMap k R (b.repr v j) * algebraMap k R (b.repr w l) *
          (a j * a' l) = ∑ j, ∑ l, algebraMap k R (b.repr v j) * a j *
          (algebraMap k R (b.repr w l) * a' l) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [e1, e2]
    rw [hexpand]
    refine Ideal.sum_mem _ fun j _ => Ideal.sum_mem _ fun l _ => ?_
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (hle (Ideal.subset_span ⟨(j, l), rfl⟩))
  obtain ⟨G, hG0, hG⟩ := bpDim2_exists_ne_zero_mem_span k R a a' ha hdimR hdc
  let b₁ : Module.Basis (Fin c × Fin (Module.finrank k V)) k (Fin c → V) :=
    (Pi.basis fun _ : Fin c => b).reindex (Equiv.sigmaEquivProd _ _)
  obtain ⟨F, hF0, hF⟩ := exists_poly_of_basis (Module.finBasis k (Fin c → V)) b₁ G hG0
  refine ⟨F, hF0, fun s hs => ?_⟩
  have hs' : MvPolynomial.eval (fun p : Fin c × Fin (Module.finrank k V) => b.repr (s p.1) p.2) G ≠ 0 := by
    have e : b₁.repr s = fun p : Fin c × Fin (Module.finrank k V) => b.repr (s p.1) p.2 := by
      ext p; simp [b₁]
    have h7 : MvPolynomial.eval (fun i => (Module.finBasis k (Fin c → V)).repr s i) F =
        MvPolynomial.eval (b₁.repr s) G := hF s
    rw [e] at h7
    exact h7 ▸ hs
  have key := bpDim2_span_eq_top_of_eval a a' G hG (fun i j => b.repr (s i) j) hs'
  intro 𝔭 h𝔭
  by_contra hcon
  push Not at hcon
  have h3 : Ideal.span (Set.range (fun i => mk (φ₁ (s i))) ∪ Set.range (fun i => mk (φ₂ (s i)))) = ⊤ := by
    simpa only [← hexp, ← hexp'] using key
  have h4 : Ideal.span (Set.range (fun i => φ₁ (s i)) ∪ Set.range (fun i => φ₂ (s i))) ⊔ J0 = ⊤ := by
    have := Ideal.comap_map_of_surjective (mk : A →+* R) hmk
      (Ideal.span (Set.range (fun i => φ₁ (s i)) ∪ Set.range (fun i => φ₂ (s i))))
    rw [Ideal.map_span] at this
    have h5 : (mk : A →+* R) '' (Set.range (fun i => φ₁ (s i)) ∪ Set.range (fun i => φ₂ (s i))) =
        Set.range (fun i => mk (φ₁ (s i))) ∪ Set.range (fun i => mk (φ₂ (s i))) := by
      rw [Set.image_union, ← Set.range_comp, ← Set.range_comp]; rfl
    have hker : Ideal.comap (mk : A →+* R) ⊥ = J0 := by
      ext x; simp only [Ideal.mem_comap, Ideal.mem_bot]; exact Ideal.Quotient.eq_zero_iff_mem
    rw [h5, h3, Ideal.comap_top, hker] at this
    exact this.symm
  have h6 : Ideal.span (Set.range (fun i => φ₁ (s i)) ∪ Set.range (fun i => φ₂ (s i))) ⊔ J0 ≤
      𝔭.asIdeal :=
    sup_le (Ideal.span_le.2 (by
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact (hcon i).1
      · exact (hcon i).2)) (hJ0 𝔭 h𝔭)
  rw [h4] at h6
  exact 𝔭.isPrime.ne_top (top_le_iff.1 h6)

end KLOS.Link.Res.BP

end
