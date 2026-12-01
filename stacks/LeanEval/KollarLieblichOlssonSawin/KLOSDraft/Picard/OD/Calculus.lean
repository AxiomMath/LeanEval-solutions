module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.OD.Principle
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Picard.Basics.AmpleCriterion
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.AGLink
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.RecogProofs.ZeroDiv

set_option maxSynthPendingDepth 3

/-!
# Calculus of `HasDivClass` (Weil class of an invertible sheaf)

`tpow`, linear equivalence, uniqueness; and sections with prescribed divisor.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical KLOS.Lsim

universe u

namespace KLOS.ODB

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {L : X.Modules} [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L]

/-- `L^{⊗ n}` has class `[n D]`. -/
theorem _root_.KLOS.HasDivClass.tpow {D : Div X} (h : HasDivClass L D) (n : ℕ) :
    HasDivClass (tpow X L n) (n • D) := by
  obtain ⟨W, hW, hcl⟩ := h
  refine ⟨n • W, fun y => ?_, ?_⟩
  · have h1 : (n • W).1 (codimOneEquivPrimeDivisor X y) = n * W.1 (codimOneEquivPrimeDivisor X y) :=
      rfl
    rw [h1, hW y]; simp
  · haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := inferInstance
    have := weilClass_tensorPower L n
    change weilDivisorClassOfInvertibleSheaf X (Scheme.Modules.tensorPowerModules L (n : ℤ)) = _
    rw [this, hcl]
    simp

/-- Two divisors representing the class of `L` are linearly equivalent. -/
theorem _root_.KLOS.HasDivClass.linEquiv {D D' : Div X} (h : HasDivClass L D) (h' : HasDivClass L D') :
    LinEquiv X D D' := by
  haveI : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L := inferInstance
  obtain ⟨W, hW, hcl⟩ := h
  obtain ⟨W', hW', hcl'⟩ := h'
  have hz : ((W - W' : AlgebraicGeometry.WeilDivisor X) : weilDivisorClassGroup X) = 0 := by
    change (W : weilDivisorClassGroup X) - (W' : weilDivisorClassGroup X) = 0
    rw [← hcl, ← hcl', sub_self]
  obtain ⟨f, hf0, hf⟩ := (weil_class_eq_zero_iff _).1 hz
  refine ⟨f, hf0, fun y => ?_⟩
  have h1 := hf (codimOneEquivPrimeDivisor X y)
  rw [genericPoint_codimOneEquivPrimeDivisor] at h1
  have hsub : (W - W').1 (codimOneEquivPrimeDivisor X y) =
      W.1 (codimOneEquivPrimeDivisor X y) - W'.1 (codimOneEquivPrimeDivisor X y) := rfl
  rw [hsub, hW y, hW' y] at h1
  exact h1

/-- Classes are determined by linear equivalence. -/
theorem _root_.KLOS.HasDivClass.congr_linEquiv {D D' : Div X} (h : HasDivClass L D)
    (hl : LinEquiv X D' D) : HasDivClass L D' := by
  obtain ⟨σ, hσ, hD⟩ := exists_ordAt_of_hasDivClass L h
  obtain ⟨f, hf0, hf⟩ := hl
  have := hasDivClass_ordAt L (smul_ne_zero_of_ne_zero L hf0 hσ)
  convert this using 1
  funext y
  rw [ordAt_smul hf0 hσ, hD y, hf y]
  simp

/-- Sections with prescribed effective divisor: if `L` has class `[D]` and `E ≥ 0`, `E ~ D`,
there is a global section of `L` with divisor `E`. -/
theorem exists_section_of_effective_linEquiv {D E : Div X} (h : HasDivClass L D) (hE : 0 ≤ E)
    (hl : LinEquiv X E D) :
    ∃ t : Γ(L, ⊤), genVal L t ≠ 0 ∧ ∀ y : CodimOne X, ordAt L (genVal L t) y.1 = E y :=
  exists_section_of_hasDivClass E hE (h.congr_linEquiv hl)

/-- The zero locus of a section with effective divisor `E` is `Supp E`. -/
theorem zeroSetOf_eq_supp {t : Γ(L, ⊤)} (ht : genVal L t ≠ 0) {E : Div X}
    (hE : ∀ y : CodimOne X, ordAt L (genVal L t) y.1 = E y) : zeroSetOf L t = Div.supp E := by
  rw [zeroSetOf_eq_iUnion ht]
  unfold Div.supp
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, Function.mem_support]
  rw [← ordAt_pos_iff_mem_zeroSetOf ht y, hE y]
  have hnn : 0 ≤ E y := hE y ▸ ordAt_genVal_nonneg t y.1
  constructor
  · rintro ⟨h, hx⟩; exact ⟨by omega, hx⟩
  · rintro ⟨h, hx⟩; exact ⟨by omega, hx⟩

end KLOS.ODB

end
