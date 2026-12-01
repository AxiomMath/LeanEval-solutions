module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Defs
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection
public import StacksFrontier.AlgebraicGeometry.Divisors.WeilDivisorClass.NormalWeilDivisorInvertible
public import StacksFrontier.AlgebraicGeometry.Divisors.HartogsExtension.Basic
public import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
public import StacksFrontier.RingTheory.RegularLocalRing.UniqueFactorization
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.ClassEq
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.PrimeMultiple
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.Krull
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Curves.WeilSection.Extension

set_option maxSynthPendingDepth 3

/-!
# A section of `L^{m'}` with divisor `m G` (book 8.9.5 (2) ⇒ (1))

On a normal `X`, if `L ~ m H` and `G ~ m' H` (as Weil divisor classes) then `L^{⊗ m'}` has a
global section `σ` whose zero scheme is supported on `G` and, at every regular point `z ∈ G`,
has stalk ideal `(I_G)_z ^ m`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical TopologicalSpace

universe u

namespace KLOS

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

/-- **Section with divisor `m G`.** -/
theorem exists_section_of_linEquiv (hX : NPVar X k f) (H : CodimOne X)
    (L : X.Modules) [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L] (m : ℕ)
    (hL : HasDivClass L (m • primeDiv H)) (G : CodimOne X) (m' : ℕ)
    (hG : LinEquiv X (primeDiv G) (m' • primeDiv H)) :
    ∃ (σ : Γ(Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ), ⊤)),
      ((Stacks.Chow.zeroSchemeOfSection X
          (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)) σ).support :
        Set X) ⊆ closure {G.1} ∧
      ∀ z ∈ closure {G.1}, IsRegPt z →
        IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X
          (Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)) σ) z =
        (IdealSheafData.stalk (Stacks.Chow.integralComponentAt G.1) z) ^ m := by
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  haveI hN := isInvertible_tensorPower L (m' : ℤ)
  set N := Stacks.SheafOfModules.Invertible.tensorPower X.presheaf X.ringCatSheaf.2 L (m' : ℤ)
  set Z := codimOneEquivPrimeDivisor X G with hZ
  set D : WeilDivisor X := (m : ℤ) • Z.toWeilDivisor with hD
  set U := weilDivisorInvertibleOpen D ⊓ weilDivisorInvertibleOpen (-D) with hUdef
  have hU : ∀ x : X, x ∉ U → (2 : ℕ∞) ≤ codimension (IrreducibleCloseds.closureSingleton x) :=
    two_le_codimension_compl_inf _ _ (two_le_codimension_compl_weilDivisorInvertibleOpen D)
      (two_le_codimension_compl_weilDivisorInvertibleOpen (-D))
  have hcl := weilDivisorClassOfInvertibleSheaf_tensorPower_eq H L m hL G m' hG
  obtain ⟨σ, hσ⟩ := exists_section_comap_zeroScheme_eq N D (fun W => by
    rw [hD]; by_cases hW : W = Z <;> simp [hW, PrimeDivisor.toWeilDivisor_val_of_ne]) hcl
  have hst : ∀ x ∈ U, IdealSheafData.stalk (Stacks.Chow.zeroSchemeOfSection X N σ) x =
      IdealSheafData.stalk (positiveWeilIdeal D) x := fun x hx => stalk_eq_of_comap_eq hσ hx
  have hGZ : closure {G.1} = (Z.support : Set X) := by
    rw [Z.support_eq_closure, hZ, genericPoint_codimOneEquivPrimeDivisor]
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hyx, hyc⟩ := exists_specializes_coheight_le_one_of_mem_zeroScheme N σ hx
    have hyU : y ∈ U := by
      by_contra hyU
      have h2 := hU y hyU
      rw [← coheight_eq_codimension_closureSingleton] at h2
      exact absurd (h2.trans hyc) (by decide)
    have hyZ : y ∈ (Z.support : Set X) := by
      by_contra hyZ
      have htop := stalk_positiveWeilIdeal_smul_eq_top Z m hyZ
      rw [← hst y hyU, IdealSheafData.stalk_eq_top_iff_notMem_support] at htop
      exact htop hy
    rw [hGZ]
    exact ((by rw [Z.support_eq_closure]; exact isClosed_closure :
      IsClosed (Z.support : Set X)).closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hyZ))
      (specializes_iff_mem_closure.mp hyx)
  · intro z hz hreg
    haveI : IsRegularLocalRing (X.presheaf.stalk z) := hreg
    have hzU : z ∈ U := mem_weilDivisorInvertibleOpen_of_uniqueFactorizationMonoid Z m z
      (IsRegularLocalRing.uniqueFactorizationMonoid _)
    rw [hst z hzU, stalk_positiveWeilIdeal_smul Z m z]
    congr 2

end KLOS

end
