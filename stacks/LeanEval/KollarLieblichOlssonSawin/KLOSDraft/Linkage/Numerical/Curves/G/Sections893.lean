module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.External
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.AmpleWire.Basic
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.PtsDeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Pencil
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S2Props
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S3Split
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S4Section
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S5Count
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S6Finite
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S7Aff
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.Defs

set_option maxSynthPendingDepth 3

/-!
# T-8.9.3 (book 8.9.3 with 6.2.1): sections of `L^m` on a reduced projective curve with completely
split zero scheme.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS

/-! ### T-8.9.3 -/

section N893

variable {C : Scheme.{u}} {k : Type u} [Field k] {fC : C ⟶ Spec (.of k)}

/-- `Σ_{z ∈ S} [κ(z):k] = #S · [K:k]` if all residue fields of the finite set `S` are `k`-isomorphic
to `K`. -/
theorem ptsDeg_eq_ncard_mul {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} (S : Set X) (hS : S.Finite)
    (K : Type u) [Field K] [Algebra k K]
    (hres : ∀ z ∈ S, letI := residueAlgebra f z; Nonempty (X.residueField z ≃ₐ[k] K)) :
    ptsDeg f S = S.ncard * Module.finrank k K := by
  haveI := hS.fintype
  unfold ptsDeg
  rw [finsum_eq_sum_of_fintype]
  have : ∀ z : S, (letI := residueAlgebra f z.1; Module.finrank k (X.residueField z.1)) =
      Module.finrank k K := by
    intro z
    letI := residueAlgebra f z.1
    obtain ⟨e⟩ := hres z.1 z.2
    exact e.toLinearEquiv.finrank_eq
  rw [Finset.sum_congr rfl (fun z _ => this z)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq]

/-- **T-8.9.3** (book 8.9.3). `C` a geometrically reduced (char 0: reduced) projective curve over
`k` (every irreducible component, i.e. every point of coheight `0`, has `height 1`), `L` ample
invertible, `Σ ⊂ C` finite. For infinitely many `m > 0` there are a finite separable field
extension `K/k` and `s ∈ H^0(C, L^m)` with (1) `Z(s)` disjoint from `Σ ∪ Sing C`; (2) for every
irreducible component `closure{c}`, `closure{c} ∩ Z(s)` is a reduced finite scheme all of whose
points have residue field `k`-isomorphic to `K`, and `#(closure{c} ∩ Z(s)) · [K:k] = m · deg_{C_c} L`
(i.e. it is `(m/[K:k]) · deg` copies of `Spec K`). -/
theorem exists_sections_curve [CharZero k] [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]
    (hL : Scheme.Modules.IsAmple C L) (Sg : Set C) (hSg : Sg.Finite) :
    {m : ℕ | 0 < m ∧ ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : Module.Finite k K)
      (_ : Algebra.IsSeparable k K)
      (_ : SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2
        (Stacks.Ample.tensorPowModule C L m))
      (s : Γ(Stacks.Ample.tensorPowModule C L m, ⊤)),
      Disjoint ((Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C L m) s).support :
        Set C) (Sg ∪ {x | ¬ IsRegPt x}) ∧
      ∀ c : C, coheight c = 0 →
        IsReduced (Limits.pullback (Stacks.Chow.integralComponentAt c).subschemeι
          (Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C L m) s).subschemeι) ∧
        (closure {c} ∩
          (Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C L m) s).support).Finite ∧
        (∀ z ∈ closure {c} ∩
          (Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C L m) s).support,
          letI := residueAlgebra fC z
          Nonempty (C.residueField z ≃ₐ[k] K)) ∧
        ((closure {c} ∩
          (Stacks.Chow.zeroSchemeOfSection C (Stacks.Ample.tensorPowModule C L m) s).support).ncard
            * Module.finrank k K : ℤ) = m * cycleDegree k fC L c}.Infinite := by
  classical
  have hBfin : (Sg ∪ {x | ¬ IsRegPt x}).Finite := hSg.union (S893.finite_nonreg (fC := fC) hcurve)
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨m₁, ⟨hm₁, P, hP⟩, hNm⟩ := (S893.exists_good_pencils (fC := fC) hcurve L hL).exists_gt N
  have hgen : Finite {c : C // coheight c = 0} :=
    (S893.finite_genericPoints (fC := fC)).to_subtype
  haveI hint : ∀ i : {c : C // coheight c = 0}, IsIntegral (P.Y i.1) :=
    fun i => (hP.isIntegral_Y i.1 i.2)
  have hprops := fun i : {c : C // coheight c = 0} =>
    hP.locallyOfFiniteType_and_quasiCompact i.1 i.2
  haveI : ∀ i : {c : C // coheight c = 0}, LocallyOfFiniteType (P.Yf fC i.1) :=
    fun i => (hprops i).1
  haveI : ∀ i : {c : C // coheight c = 0}, QuasiCompact (P.Yg fC i.1) :=
    fun i => (hprops i).2
  haveI : ∀ i : {c : C // coheight c = 0}, LocallyQuasiFinite (P.Yg fC i.1) :=
    fun i => hP.locallyQuasiFinite hcurve i.1 i.2
  haveI : IsIntegral (S893.AffLine k) := inferInstance
  have hdense := S893.dense_completelySplit_family (ι := {c : C // coheight c = 0}) (S893.AffLine.toSpec k)
    (fun i : {c : C // coheight c = 0} => P.Y i.1) (fun (i : {c : C // coheight c = 0}) => P.Yf fC i.1)
    (fun (i : {c : C // coheight c = 0}) => P.Yg fC i.1) (fun (i : {c : C // coheight c = 0}) => P.Yg_comp_toSpec i.1)
    (fun (i : {c : C // coheight c = 0}) => hP.generic i.1 i.2)
  -- the finite set of bad points of `𝔸¹`
  set F : Set (S893.AffLine k) :=
    {t | ∃ y : P.U.toScheme, P.U.ι y ∈ (Sg ∪ {x | ¬ IsRegPt x}) ∧ P.g fC y = t} with hF
  have hFfin : F.Finite := by
    have h1 : {y : P.U.toScheme | P.U.ι y ∈ (Sg ∪ {x | ¬ IsRegPt x})}.Finite :=
      hBfin.preimage (P.U.ι.isOpenEmbedding.injective.injOn)
    exact (h1.image (P.g fC)).subset (by
      rintro t ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩)
  set Fcl : Set (S893.AffLine k) := ⋃ t ∈ {t ∈ F | IsClosed ({t} : Set (S893.AffLine k))}, {t}
    with hFcl
  have hFclclosed : IsClosed Fcl :=
    Set.Finite.isClosed_biUnion (hFfin.subset fun t ht => ht.1) fun t ht => ht.2
  have hW : (Fclᶜ).Nonempty := by
    refine ⟨genericPoint (S893.AffLine k), ?_⟩
    simp only [hFcl, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_singleton_iff]
    rintro ⟨t, ⟨-, ht⟩, h⟩
    rw [← h] at ht
    exact S893.not_isClosed_genericPoint ht
  obtain ⟨p, hpW, hpcl, hpsplit⟩ := hdense.inter_open_nonempty _ hFclclosed.isOpen_compl hW
  obtain ⟨q, hq, rfl⟩ := S893.exists_irreducible_of_isClosed p hpcl
  have hd : 0 < q.natDegree := hq.natDegree_pos
  obtain ⟨s, hsB, hs⟩ := S893.exists_section_of_split hcurve P hP q hq (Sg ∪ {x | ¬ IsRegPt x})
    (by
      intro y hy hgy
      apply hpW
      exact Set.mem_biUnion (x := S893.AffLine.pt q hq) ⟨⟨y, hy, hgy⟩, hpcl⟩ rfl)
    (fun c hc => hpsplit ⟨c, hc⟩)
  haveI := Fact.mk hq
  refine ⟨m₁ * q.natDegree, ⟨Nat.mul_pos hm₁ hd, AdjoinRoot q, inferInstance, inferInstance,
    (AdjoinRoot.powerBasis hq.ne_zero).finite, ?_, inferInstance, s, hsB, ?_⟩,
    lt_of_lt_of_le hNm (Nat.le_mul_of_pos_right _ hd)⟩
  · haveI : Module.Finite k (AdjoinRoot q) := (AdjoinRoot.powerBasis hq.ne_zero).finite
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · intro c hc
    obtain ⟨hnot, hred, hfin, hres⟩ := hs c hc
    refine ⟨hred, hfin, hres, ?_⟩
    have hreg : ∀ x ∈ closure {c} ∩ ((Stacks.Chow.zeroSchemeOfSection C
        (Stacks.Ample.tensorPowModule C L ((m₁ * q.natDegree : ℕ) : ℤ)) s).support : Set C),
        IsRegPt x := by
      intro x hx
      by_contra hxr
      exact Set.disjoint_left.1 hsB hx.2 (Or.inr hxr)
    have h5 := S893.ptsDeg_zeroScheme_eq_mul_cycleDegree (fC := fC) hcurve L (m₁ * q.natDegree) s c hc hnot
      hreg hred hfin
    rw [ptsDeg_eq_ncard_mul _ hfin (AdjoinRoot q) hres] at h5
    have e : Module.finrank k (AdjoinRoot q) = q.natDegree := by
      rw [(AdjoinRoot.powerBasis hq.ne_zero).finrank]
      simp [AdjoinRoot.powerBasis_dim]
    rw [e] at h5 ⊢
    exact h5

end N893

end KLOS

end
