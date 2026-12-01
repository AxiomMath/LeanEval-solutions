module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceMobileWire
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilCiXCm
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseLeaf
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceBaseGen
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Dense.PencilSurfaceSmoothReg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.Curves.DimStep
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Ji.CIDefs

set_option maxSynthPendingDepth 3
set_option linter.overlappingInstances false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-!
# Distinct divisors `D_x`, `D_{x'}` have distinct traces on a general complete intersection

For `x ≠ x'` codimension-one points of `X` (of dimension `n = c + 2`), the closed set
`Y = D_x ∩ D_{x'}` has dimension `≤ n - 2`; cutting it by one section `t` of `A^N` (`N ≫ 0`) gives a
closed set `Y ∩ Z(t)` of dimension `≤ n - 3`, which a general complete intersection `Z(s')` of
`c = n - 2` sections of high degree misses (`Cm.generic_avoid`).  On a surface `S = Z(s')` with
`D_x ∩ S = D_{x'} ∩ S` a curve, ampleness of `A^N|_S` would force this curve to meet `Z(t)`,
a contradiction.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace KLOS.Lsim.Dense

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)}
  [IsIntegral X] [IsLocallyNoetherian X]

theorem isGeneric_forall_finset {ι : Type} [Finite ι] {M : ι → X.Modules}
    (hfd : ∀ i, letI := kModule f (M i); FiniteDimensional k Γ(M i, ⊤))
    {J : Type*} [DecidableEq J] (S : Finset J) (P : J → Set (∀ i, Γ(M i, ⊤)))
    (h : ∀ j ∈ S, IsGeneric f M (P j)) : IsGeneric f M {s | ∀ j ∈ S, s ∈ P j} := by
  induction S using Finset.induction_on with
  | empty => simpa using isGeneric_univ' f M hfd
  | insert a S ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    convert h1.inter h2 using 1
    ext s
    simp [Finset.forall_mem_insert]

/-- The closure of a codimension-one point of `X` (`dim X = n ≥ 1`) has dimension `n - 1`. -/
theorem dim_closure_codimOne (hX : NPVar X k f) {n : ℕ} (hn : topologicalKrullDim X = n)
    (hn1 : 1 ≤ n) (x : CodimOne X) :
    topologicalKrullDim (closure ({x.1} : Set X)) = ((n - 1 : ℕ) : WithBot ℕ∞) := by
  haveI := hX.irreducible
  haveI := hX.isProper
  haveI : LocallyOfFiniteType f := inferInstance
  have h1 := KLOS.height_add_coheight_eq (f := f) x.1
  rw [hn, x.2] at h1
  rw [topologicalKrullDim_closure_singleton_eq_height]
  generalize Order.height x.1 = h at h1 ⊢
  induction h using ENat.recTopCoe with
  | top =>
    exfalso
    have h0 : (n : WithBot ℕ∞) = (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := by
      rw [WithBot.coe_add]; exact_mod_cast h1
    have h2 : ((n : ℕ∞) : WithBot ℕ∞) = (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) := h0
    have h3 := WithBot.coe_injective h2
    simp at h3
  | coe m =>
    have h2 : ((n : ℕ) : WithBot ℕ∞) = ((m + 1 : ℕ) : WithBot ℕ∞) := by
      rw [h1]; norm_cast
    have h3 : n = m + 1 := by exact_mod_cast h2
    subst h3
    simp

/-- Two distinct codimension-one points have incomparable closures. -/
theorem notMem_closure_of_ne (x x' : CodimOne X) (hne : x ≠ x') :
    x.1 ∉ closure ({x'.1} : Set X) := by
  intro h
  have hsp : x'.1 ⤳ x.1 := specializes_iff_mem_closure.2 h
  have hlt : x.1 < x'.1 := lt_of_spec_ne hsp (fun h => hne (Subtype.ext h))
  have := Order.coheight_strictAnti hlt (by rw [x'.2]; exact ENat.coe_lt_top 1)
  rw [x.2, x'.2] at this
  exact lt_irrefl _ this

/-- One section of `A^N` cuts `D_x ∩ D_{x'}` down to dimension `≤ n - 3`. -/
theorem exists_cut_pair (hX : NPVar X k f) (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n)
    (A : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A]
    (hA : Scheme.Modules.IsAmple X A) (x x' : CodimOne X) (hne : x ≠ x') :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ t : Γ(tpow X A N, ⊤),
      IsClosed (closure ({x.1} : Set X) ∩ closure ({x'.1} : Set X) ∩ zeroSetOf (tpow X A N) t) ∧
      topologicalKrullDim (closure ({x.1} : Set X) ∩ closure ({x'.1} : Set X) ∩
        zeroSetOf (tpow X A N) t : Set X) ≤ ((n - 3 : ℕ) : WithBot ℕ∞) := by
  haveI : Infinite k := by haveI := hX.charZero; infer_instance
  haveI := hX.isProper
  haveI : TopologicalSpace.NoetherianSpace X := by
    haveI : IsNoetherian X := isNoetherian_of_isProjectiveHom hX.proj
    infer_instance
  obtain ⟨M₁, hM₁⟩ := KLOS.Ji.CIA.exists_gg hX A hA
  have hdim : topologicalKrullDim X ≠ ⊤ := by
    rw [hn]
    have h : ((n : ℕ∞) : WithBot ℕ∞) < ((⊤ : ℕ∞) : WithBot ℕ∞) :=
      WithBot.coe_lt_coe.2 (ENat.coe_lt_top n)
    exact ne_of_lt (lt_of_eq_of_lt (by norm_cast) h)
  refine ⟨max M₁ 1, le_max_right _ _, ?_⟩
  have hbpf : ∀ y : X, ∃ s : Γ(tpow X A (max M₁ 1), ⊤), y ∉ zeroSetOf (tpow X A (max M₁ 1)) s := by
    intro y
    obtain ⟨s, hs⟩ := hM₁ (max M₁ 1) (le_max_left _ _) y
    exact ⟨s, fun h => h hs⟩
  have hYc : IsClosed (closure ({x.1} : Set X) ∩ closure ({x'.1} : Set X)) :=
    isClosed_closure.inter isClosed_closure
  have hY : topologicalKrullDim (closure ({x.1} : Set X) ∩ closure ({x'.1} : Set X) : Set X) ≤
      ((n - 2 : ℕ) : WithBot ℕ∞) := by
    have h1 := Avoid.dim_inter_add_one_le hdim (isClosed_closure (s := ({x.1} : Set X)))
      (isClosed_closure (s := ({x'.1} : Set X))) (E := {x.1}) (by
        intro η hη
        simp only [Finset.mem_singleton] at hη
        subst hη
        exact subset_closure rfl)
      (by
        intro y hy
        refine ⟨x.1, by simp, ?_⟩
        exact hy)
      (by
        intro η hη
        simp only [Finset.mem_singleton] at hη
        subst hη
        exact notMem_closure_of_ne x x' hne)
    rw [dim_closure_codimOne hX hn (by omega) x] at h1
    have h2 : ((n - 1 : ℕ) : WithBot ℕ∞) = (((n - 2) + 1 : ℕ) : WithBot ℕ∞) := by
      congr 1; omega
    rw [h2] at h1
    exact Avoid.withBot_add_one_le_succ h1
  obtain ⟨t, ht⟩ := Avoid.exists_section_cut f (tpow X A (max M₁ 1)) hdim hbpf hYc
  refine ⟨t, hYc.inter (Avoid.isClosed_zeroSetOf _ t), ?_⟩
  have h3 : ((n - 2 : ℕ) : WithBot ℕ∞) = (((n - 3) + 1 : ℕ) : WithBot ℕ∞) := by
    congr 1; omega
  have h4 := ht.trans hY
  rw [h3] at h4
  exact Avoid.withBot_add_one_le_succ h4

/-- **Leaf A2 (the curves `D_x ∩ S` are pairwise distinct).** -/
theorem surface_mobile_sep_aux
    (hX : NPVar X k f)
    (n : ℕ) (hn : topologicalKrullDim X = n) (hn3 : 3 ≤ n) (A : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 A] (hA : Scheme.Modules.IsAmple X A)
    (c : ℕ) (hc : c + 2 = n) (xs : Finset (CodimOne X)) :
    SurfUniform (c := c) f A xs (fun Zs _ _ ι _ _ => SepQ ι xs) := by
  classical
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  obtain ⟨Mg, hMg⟩ := Cm.generic_avoid hX n hn hn3 A hA c hc
  have hpair : ∀ p : CodimOne X × CodimOne X, p.1 ≠ p.2 → ∃ N : ℕ, 1 ≤ N ∧
      ∃ t : Γ(tpow X A N, ⊤),
      IsClosed (closure ({p.1.1} : Set X) ∩ closure ({p.2.1} : Set X) ∩ zeroSetOf (tpow X A N) t) ∧
      topologicalKrullDim (closure ({p.1.1} : Set X) ∩ closure ({p.2.1} : Set X) ∩
        zeroSetOf (tpow X A N) t : Set X) ≤ ((n - 3 : ℕ) : WithBot ℕ∞) :=
    fun p hp => exists_cut_pair hX n hn hn3 A hA p.1 p.2 hp
  choose! N hN t ht using hpair
  let Zp : CodimOne X × CodimOne X → Set X := fun p =>
    closure ({p.1.1} : Set X) ∩ closure ({p.2.1} : Set X) ∩ zeroSetOf (tpow X A (N p)) (t p)
  let pairs : Finset (CodimOne X × CodimOne X) := (xs ×ˢ xs).filter (fun p => p.1 ≠ p.2)
  refine ⟨1, one_pos, Mg, fun m' hm' => ⟨0,
    {s' | ∀ p ∈ pairs, s' ∈ {s | Disjoint (ciSet (fun j : Fin c => tpow X A (m' j)) s) (Zp p)}},
    ?_, ?_⟩⟩
  · refine isGeneric_forall_finset (f := f) (M := fun j : Fin c => tpow X A (m' j))
      (fun j => finiteDimensional_Γ_tpow hX A (m' j)) pairs _ fun p hp => ?_
    have hp' : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2
    exact hMg m' hm' (Zp p) (ht p hp').1 (ht p hp').2
  · intro s' hs' Zs _ _ ι _ hw m₁ _ _ x hx x' hx' hne hEq
    have hp : (x, x') ∈ pairs := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx'⟩, hne⟩
    have hdis := hs' (x, x') hp
    obtain ⟨wx, hwx⟩ := hw.curve x hx
    have hcl : closure ({wx.1} : Set Zs) = ι ⁻¹' closure ({x.1} : Set X) :=
      closure_eq_preimage_of_image ι hwx
    have hN1 : 1 ≤ N (x, x') := (hN (x, x') hne)
    have hamp : Scheme.Modules.IsAmple Zs (resMod ι A (N (x, x'))) :=
      Scheme.Modules.isAmple_pullback_of_isClosedImmersion ι _ (KLOS.Ji.CIA.isAmple_tpow A hA hN1)
    obtain ⟨y, hy1, hy2⟩ := curve_zero_of_ample hw.npvar hw.dim2 (resMod ι A (N (x, x'))) hamp wx
      (resSec ι (tpow X A (N (x, x'))) (t (x, x')))
    rw [zeroSetOf_resSec] at hy2
    have hyx : ι y ∈ closure ({x.1} : Set X) := by rw [hcl] at hy1; exact hy1
    have hyx' : ι y ∈ closure ({x'.1} : Set X) := by rw [hcl, hEq] at hy1; exact hy1
    have hyci : ι y ∈ ciSet (fun j : Fin c => tpow X A (m' j)) s' := by
      rw [← hw.range_eq]; exact ⟨y, rfl⟩
    exact Set.disjoint_left.1 hdis hyci ⟨⟨hyx, hyx'⟩, hy2⟩

end KLOS.Lsim.Dense

end
