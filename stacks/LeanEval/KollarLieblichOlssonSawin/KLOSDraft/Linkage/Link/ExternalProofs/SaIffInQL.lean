module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Link.Sections
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.BridgeConv
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.SimProofs.Prescribed.Arith
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Calculus
import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Sim
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic

set_option maxSynthPendingDepth 3

/-!
# `sa_iff_inQL`, proved with `NPVar` (book 8.1.1, 8.9)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Ample KLOS.Lsim KLOS.ODB Classical
  KLOS.LeanEvalDefs

universe u

namespace KLOS.Link.ExternalProofs

variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
  {f : X ⟶ Spec (.of k)}

theorem inQL_iff_tpow (L : X.Modules) [IsInvertibleModule X L] (H : CodimOne X) :
    InQL L H ↔ ∃ a : ℕ, 0 < a ∧ ∃ s : Γ(tpow X L a, ⊤), zeroSetOf (tpow X L a) s = closure {H.1} := by
  constructor
  · rintro ⟨a, ha, s, hs⟩
    let e : tpow X L a ≅ tensorPowModule X L (a : ℤ) :=
      Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (a : ℤ)
    refine ⟨a, ha, e.symm.hom.app ⊤ s, ?_⟩
    unfold zeroSetOf
    rw [Stacks.Ample.nonvanishingLocus_congr e.symm s]
    exact hs
  · rintro ⟨a, ha, s, hs⟩
    let e : tpow X L a ≅ tensorPowModule X L (a : ℤ) :=
      Stacks.PowerFamilyBridge.tensorPowerModuleIso X L (a : ℤ)
    refine ⟨a, ha, e.hom.app ⊤ s, ?_⟩
    rw [Stacks.Ample.nonvanishingLocus_congr e s]
    exact hs


/-- A section of an invertible sheaf with zero set the prime divisor `closure {x}` gives the class
`c [x]`, `c ≥ 1`. -/
theorem exists_hasDivClass_of_zeroSet (M : X.Modules)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M] (t : Γ(M, ⊤)) (x : CodimOne X)
    (hs : zeroSetOf M t = closure {x.1}) :
    ∃ c : ℕ, 1 ≤ c ∧ HasDivClass M (c • primeDiv x) := by
  have hs0 : genVal M t ≠ 0 :=
    genVal_ne_zero_of_notMem_zeroSetOf (y := genericPoint X)
      (by rw [hs]; exact genericPoint_notMem_closure x)
  have hxz : x.1 ∈ zeroSetOf M t := by rw [hs]; exact subset_closure rfl
  set r : ℤ := ordAt M (genVal M t) x.1 with hr
  have hr1 : 1 ≤ r := (ordAt_pos_iff_mem_zeroSetOf hs0 x).2 hxz
  have hsy : ∀ y : CodimOne X, y ≠ x → ordAt M (genVal M t) y.1 = 0 := by
    intro y hy
    have h1 := ordAt_genVal_nonneg t y.1
    have h2 : ¬ 0 < ordAt M (genVal M t) y.1 := by
      rw [ordAt_pos_iff_mem_zeroSetOf hs0 y, hs]
      exact codimOne_notMem_closure hy
    omega
  lift r to ℕ using (by omega) with r' hr'
  refine ⟨r', by omega, ?_⟩
  have := hasDivClass_ordAt M hs0
  convert this using 1
  funext y
  by_cases hy : y = x
  · subst hy
    have : (primeDiv y) y = 1 := by simp [primeDiv]
    show (r' • primeDiv y) y = _
    simp only [Pi.smul_apply, this, smul_eq_mul, mul_one]
    simp [← hr, hr']
  · have : (primeDiv x) y = 0 := by simp [primeDiv, Pi.single_eq_of_ne hy]
    show (r' • primeDiv x) y = _
    simp [this, hsy y hy]


theorem sa_iff_inQL_aux (hX : NPVar X k f) (L : X.Modules) [IsInvertibleModule X L]
    (hL : IsAmple X L) {H₀ : CodimOne X} (h₀ : InQL L H₀) (H : CodimOne X) :
    saOf X H H₀ ↔ InQL L H := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI := hX.isProper
  haveI : SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L :=
    inferInstanceAs (IsInvertibleModule X L)
  have hL' : Scheme.Modules.IsAmple X L := (Stacks.AmpleBridge.isAmple_iff_isAmple X L).1 hL
  obtain ⟨σ, hσ⟩ := exists_ne_zero_stalk L
  have hDL := hasDivClass_ordAt L hσ
  set D := fun y : CodimOne X => ordAt L σ y.1 with hD
  obtain ⟨a₀, ha₀, t₀, ht₀⟩ := (inQL_iff_tpow L H₀).1 h₀
  obtain ⟨c₀, hc₀, hcl₀⟩ := exists_hasDivClass_of_zeroSet _ t₀ H₀ ht₀
  have e0 : LinEquiv X (a₀ • D) (c₀ • primeDiv H₀) := (hDL.tpow a₀).linEquiv hcl₀
  have hamp₀ : IsAmpleDiv (primeDiv H₀) := isAmpleDiv_of_ample_section_aux H₀ L hL' a₀ ha₀ t₀ ht₀
  rw [inQL_iff_tpow]
  constructor
  · intro hsa
    obtain ⟨a', b', ha', hb', hab⟩ := exists_pos_of_linSimilar hX.normal f (primeDiv_nonneg' H)
      (primeDiv_nonneg' H₀) (primeDiv_ne_zero H) hsa.2.2
    have h1 := linEquiv_nsmul c₀ hab
    have h2 := (linEquiv_nsmul b' e0).symm
    rw [← mul_smul, ← mul_smul] at h1
    rw [← mul_smul, ← mul_smul, mul_comm b' c₀, mul_comm b' a₀] at h2
    have hl : LinEquiv X ((c₀ * a') • primeDiv H) ((a₀ * b') • D) := h1.trans h2
    have hpos : 1 ≤ c₀ * a' := Nat.mul_pos hc₀ ha'
    obtain ⟨t, ht, hord⟩ := exists_section_of_effective_linEquiv (hDL.tpow (a₀ * b'))
      (E := (c₀ * a') • primeDiv H) (fun y => nsmul_nonneg (primeDiv_nonneg' H y) _) hl
    exact ⟨a₀ * b', Nat.mul_pos ha₀ hb', t, by
      rw [zeroSetOf_eq_supp ht hord, Lsim.supp_nsmul_primeDiv H hpos]⟩
  · rintro ⟨a, ha, t, ht⟩
    obtain ⟨c, hc, hcl⟩ := exists_hasDivClass_of_zeroSet _ t H ht
    have e1 : LinEquiv X (a • D) (c • primeDiv H) := (hDL.tpow a).linEquiv hcl
    refine ⟨isAmpleDiv_of_ample_section_aux H L hL' a ha t ht, hamp₀,
      ((a₀ * c : ℕ) : ℤ), ((a * c₀ : ℕ) : ℤ), by exact_mod_cast (Nat.mul_pos ha₀ hc).ne',
      by exact_mod_cast (Nat.mul_pos ha hc₀).ne', ?_⟩
    rw [natCast_zsmul, natCast_zsmul, mul_smul, mul_smul]
    have h1 := linEquiv_nsmul a₀ e1
    have h2 := linEquiv_nsmul a e0
    rw [smul_comm a a₀ D] at h2
    exact h1.symm.trans h2

end KLOS.Link.ExternalProofs

end
