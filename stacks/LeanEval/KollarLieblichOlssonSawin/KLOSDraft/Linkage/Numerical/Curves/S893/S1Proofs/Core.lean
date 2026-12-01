module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Pow
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Topology
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.Component
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.S893.S1Proofs.DominantPole
public import StacksFrontier.AlgebraicGeometry.AmpleFiniteAvoidance.FromAmple
public import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# S1: the core existence of sections, from four isolated facts

Write `nvL s = X_s` for the nonvanishing locus of `s ∈ Γ(C, L^n)`.  The facts are

* (proved in `Topology.lean`/here) finiteness of generic points and of `Z(s)`;
* `exists_zero_on_component`, `dominant_of_pole` (now proved);

Construction: `s₁` of degree `d₁` nonvanishing at all generic points (finite avoidance);
`Σ = Z(s₁)` is finite, so `s₂` of degree `d₂` is nonvanishing on `Σ`; then
`(s₂^{d₁}, s₁^{d₂})` is a pencil with no common zero, and `Σ ∩ D_c ≠ ∅` for each component
makes the ratio transcendental.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical Polynomial

universe u

namespace KLOS.S893

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory

section
variable {C : Scheme.{u}} {k : Type u} [Field k] (fC : C ⟶ Spec (.of k))
  (L : C.Modules) [SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 L]

/-- The nonvanishing locus of a section of `L^n`. -/
abbrev nvL {n : ℕ} (s : Γ(pw L n, ⊤)) : Set C := Stacks.Ample.nonvanishingLocus (pw L n) s

/-- (F2) On a curve, a section nonvanishing at all generic points has finite zero set. -/
theorem finite_zero [IsProper fC] (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    {n : ℕ} (s : Γ(pw L n, ⊤)) (h : ∀ c : C, coheight c = 0 → c ∈ nvL L s) :
    (nvL L s)ᶜ.Finite := by
  have := noeth fC
  refine finite_of_no_generic hcurve _ ?_ fun c hc hc0 => hc (h c hc0)
  exact (Stacks.NonvanishingOpen.isOpen_nonvanishingLocus C (pw L n) s).isClosed_compl

/-- (F3) On a proper curve with `L` ample, a section of `L^n` (`n > 0`) which does not
vanish at the generic point `c` of a component vanishes somewhere on that component: otherwise
`L^n` is trivial on the proper integral curve `D_c = closure {c}`, so `D_c` is proper with an
ample trivial bundle, hence quasi-affine and proper, hence finite over `k`, contradicting
`height c = 1`.

Library route: `Stacks.AmpleAffineAvoidance.isQuasiAffine_nvOpen` says `X_s` is quasi-affine for
`L` ample; `D_c ⊆ X_s` is a closed subscheme (`integralComponentAt c`), hence quasi-affine
(`StacksDraft.AlgebraicGeometry.AmpleSurjectiveThickening.QuasiAffine`), and proper over `k`, so
`D_c → Spec Γ(D_c, 𝒪)` is an open immersion that is proper, hence an isomorphism onto an affine
proper `k`-scheme, which is finite over `k`; but `c` is not a closed point of `D_c`
(`height c = 1`), contradiction. -/
theorem exists_zero_on_component [IsProper fC] [IsReduced C]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (hL : Scheme.Modules.IsAmple C L) {n : ℕ} (hn : 0 < n) (s : Γ(pw L n, ⊤))
    (c : C) (hc : coheight c = 0) (hcs : c ∈ nvL L s) :
    ∃ p ∈ closure ({c} : Set C), p ∉ nvL L s := by
  by_contra hcon
  push Not at hcon
  have hA : Stacks.Ample.IsAmple C L := (Stacks.AmpleBridge.isAmple_iff_isAmple C L).2 hL
  obtain ⟨a, ha⟩ := Stacks.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L n s
  let V := Stacks.AmpleFiniteAvoidance.nvOpen L a
  have : V.toScheme.IsQuasiAffine :=
    Stacks.AmpleAffineAvoidance.isQuasiAffine_nvOpen L hA hn a
  let D := (Stacks.Chow.integralComponentAt c).subscheme
  let i : D ⟶ C := (Stacks.Chow.integralComponentAt c).subschemeι
  have hrange : Set.range i = closure {c} := by
    have := (Stacks.Chow.integralComponentAt c).range_subschemeι
    rw [Stacks.Chow.coe_support_integralComponentAt] at this
    exact this
  have hCc : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace fC
  have hDc : CompactSpace D := i.isClosedEmbedding.compactSpace
  have hqa : D.IsQuasiAffine := by
    refine quasiAffine_of_closedImmersion i V ?_
    rw [hrange]
    intro p hp
    show p ∈ Stacks.AmpleFiniteAvoidance.nvLocus L a
    rw [ha]; exact hcon p hp
  have : IsReduced D := Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
  have : IsIntegral D := Stacks.Chow.isIntegral_integralComponentAt c
  have : IsProper (i ≫ fC) := inferInstance
  have hsub := subsingleton_of_quasiAffine_proper (i ≫ fC)
  have hnm : ¬ IsMin c := by
    intro hm
    have := hcurve c hc
    rw [Order.height_eq_zero.2 hm] at this
    exact zero_ne_one this
  obtain ⟨p, hpc⟩ : ∃ p, p < c := by
    have h := hnm
    simp only [IsMin, not_forall] at h
    obtain ⟨x, hx, hnx⟩ := h
    exact ⟨x, lt_of_le_not_ge hx hnx⟩
  have hpmem : p ∈ closure ({c} : Set C) :=
    specializes_iff_mem_closure.1 (Scheme.le_iff_specializes.1 hpc.le)
  obtain ⟨xp, hxp⟩ : p ∈ Set.range i := by rw [hrange]; exact hpmem
  obtain ⟨xc, hxc⟩ : c ∈ Set.range i := by rw [hrange]; exact subset_closure rfl
  have := hsub.elim xp xc
  rw [this] at hxp
  exact hpc.ne (hxp.symm.trans hxc)

/-- (F4, book 6.2.1) Let `(s₀, s₁)` be a pencil with `c` a generic point
at which `s₁` does not vanish and such that `s₁` vanishes at some `p ∈ D_c` (so, the zero loci being
disjoint, `s₀(p) ≠ 0`).  Then `f = s₀/s₁` is transcendental over `k` on `D_c`, i.e.
`g|_{D_c ∩ U}` is dominant.  Proof: if `q(f) = 0` on `D_c ∩ U` with `q` monic of degree `e ≥ 1`,
the section `Σ q_i s₀^i s₁^{e-i}` of `L^{ne}` vanishes on the dense open `D_c ∩ U` of the
reduced irreducible `D_c`, hence on `D_c`, but at `p` it equals `s₀(p)^e ≠ 0`. -/
theorem dominant_of_pole [IsReduced C] [IsProper fC] {n : ℕ} (t0 t1 : Γ(pw L n, ⊤))
    (disj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L n) t0).support : Set C)
        ((Stacks.Chow.zeroSchemeOfSection C (pw L n) t1).support : Set C))
    (f : Γ(C, nvOpen (pw L n) t1))
    (hf : resU (nvOpen (pw L n) t1) t0 = f • resU (nvOpen (pw L n) t1) t1)
    (c : C) (hc : coheight c = 0) (hcn : c ∈ nvL L t1)
    (p : C) (hp : p ∈ closure ({c} : Set C)) (hpn : p ∉ nvL L t1) :
    IsDominant (YgAt fC (nvOpen (pw L n) t1) f c) := by
  let D := (Stacks.Chow.integralComponentAt c).subscheme
  let i : D ⟶ C := (Stacks.Chow.integralComponentAt c).subschemeι
  have hrange : Set.range i = closure {c} := by
    have := (Stacks.Chow.integralComponentAt c).range_subschemeι
    rw [Stacks.Chow.coe_support_integralComponentAt] at this
    exact this
  have : IsIntegral D := Stacks.Chow.isIntegral_integralComponentAt c
  have := noeth fC
  have : TopologicalSpace.NoetherianSpace D := i.isClosedEmbedding.isInducing.noetherianSpace
  obtain ⟨xc, hxc⟩ : c ∈ Set.range i := by rw [hrange]; exact subset_closure rfl
  have hp1 : p ∈ ((Stacks.Chow.zeroSchemeOfSection C (pw L n) t1).support : Set C) :=
    (mem_support_iff t1 p).2 hpn
  have hp0 : p ∈ nvL L t0 := by
    by_contra h
    exact Set.disjoint_left.1 disj ((mem_support_iff t0 p).2 h) hp1
  have hcp : i xc ⤳ p := hxc ▸ specializes_iff_mem_closure.2 hp
  exact dominant_aux fC (pw L n) i xc t0 t1 f hf p hcp hp0 hpn (hxc ▸ hcn)


theorem exists_pow_section (n j : ℕ) (s : Γ(pw L n, ⊤)) :
    ∃ t : Γ(pw L (n * (j + 1)), ⊤), nvL L t = nvL L s := by
  obtain ⟨t0, t1, h0, -, -⟩ := exists_pow_sections L n j s s
  exact ⟨t0, h0⟩

/-- Ample ⟹ a section of a positive power nonvanishing on a given finite set. -/
theorem exists_section_nonvanishing_finite (hL : Scheme.Modules.IsAmple C L) {E : Set C}
    (hE : E.Finite) : ∃ d : ℕ, 0 < d ∧ ∃ s : Γ(pw L d, ⊤), E ⊆ nvL L s := by
  have hA : Stacks.Ample.IsAmple C L := (Stacks.AmpleBridge.isAmple_iff_isAmple C L).2 hL
  obtain ⟨d, a, hd, hEa⟩ := Stacks.AmpleFiniteAvoidance.exists_nvLocus_containing_finite L hA hE
  have hn : Stacks.TensorPowers.natTensorPow L d = pw L d :=
    Stacks.SectionRingGeometric.natTensorPow_eq_tensorPow
      (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf C) L d
  refine ⟨d, hd, tr hn (Stacks.SectionProduct.globalSection C _ a), ?_⟩
  exact Set.Subset.trans hEa (le_of_eq (nonvanishingLocus_tr hn _).symm)

theorem exists_sections_good_core [IsReduced C] [IsProper fC]
    (hcurve : ∀ c : C, coheight c = 0 → height c = 1)
    (hL : Scheme.Modules.IsAmple C L) :
    ∃ n : ℕ, 0 < n ∧ ∃ (s0 s1 : Γ(pw L n, ⊤))
      (disj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L n) s0).support : Set C)
        ((Stacks.Chow.zeroSchemeOfSection C (pw L n) s1).support : Set C)),
      ∀ (f : Γ(C, nvOpen (pw L n) s1))
        (hf : resU (nvOpen (pw L n) s1) s0 = f • resU (nvOpen (pw L n) s1) s1),
        (Pencil.mk s0 s1 disj f hf).Good fC := by
  obtain ⟨d1, hd1, s1, hs1⟩ := exists_section_nonvanishing_finite L hL (finite_generic fC)
  have hS : (nvL L s1)ᶜ.Finite := finite_zero fC L hcurve s1 fun c hc => hs1 hc
  obtain ⟨d2, hd2, s2, hs2⟩ := exists_section_nonvanishing_finite L hL hS
  obtain ⟨d1', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd1.ne'
  obtain ⟨d2', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd2.ne'
  obtain ⟨t1, ht1⟩ := exists_pow_section L (d1' + 1) d2' s1
  obtain ⟨t2, ht2⟩ := exists_pow_section L (d2' + 1) d1' s2
  have hm : (d2' + 1) * (d1' + 1) = (d1' + 1) * (d2' + 1) := mul_comm _ _
  let t2' : Γ(pw L ((d1' + 1) * (d2' + 1)), ⊤) := tr (congrArg (pw L) hm) t2
  have ht2' : nvL L t2' = nvL L s2 := by
    exact (nonvanishingLocus_tr _ t2).trans ht2
  have hdisj : Disjoint ((Stacks.Chow.zeroSchemeOfSection C (pw L ((d1' + 1) * (d2' + 1))) t2').support : Set C)
      ((Stacks.Chow.zeroSchemeOfSection C (pw L ((d1' + 1) * (d2' + 1))) t1).support : Set C) := by
    rw [Set.disjoint_left]
    intro x hx2 hx1
    rw [mem_support_iff] at hx2 hx1
    have h2 : x ∉ nvL L s2 := by rw [← ht2']; exact hx2
    have h1 : x ∉ nvL L s1 := by rw [← ht1]; exact hx1
    exact h2 (hs2 h1)
  refine ⟨(d1' + 1) * (d2' + 1), Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _), t2', t1, hdisj, ?_⟩
  intro f hf c hc
  have hcn : c ∈ nvL L t1 := by rw [ht1]; exact hs1 hc
  refine ⟨hcn, ?_⟩
  obtain ⟨p, hp, hpn⟩ := exists_zero_on_component fC L hcurve hL
    (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) t1 c hc hcn
  exact dominant_of_pole fC L t2' t1 hdisj f hf c hc hcn p hp hpn

end

end KLOS.S893

end
