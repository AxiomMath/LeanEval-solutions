module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.Sum
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivIdeal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.Package.ReducedDivChart
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Regular
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Bertini.S16.Local
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.OrderComparison

set_option maxSynthPendingDepth 3

/-!
# A regular zero scheme has multiplicity one

If `p` is a point of the zero scheme `Z(g)` over a codimension-one point `y` and the local ring of
`Z(g)` at `p` is regular, then `(div g + E)(y) ≤ 1`.  (`𝒪_{Z,p} = 𝒪_{X,y}/(a)` with `𝒪_{X,y}` a
discrete valuation ring and `ord a = (div g + E)(y)`; a regular quotient of a regular local ring
by a nonzero ideal is not contained in `m²`.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry KLOS.LeanEvalDefs
  Stacks.Chow

universe u

namespace KLOS.FreshPair

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable {κ : Type u} [Field κ] [Algebra κ X.functionField] {S : KStr X κ} {E : Div X}

theorem regular_quotient_of_isRegular' {Y : Scheme.{u}} (I : Y.IdealSheafData) (p : I.subscheme)
    (w : Y) (hp : I.subschemeι p = w) (h : IsRegularLocalRing (I.subscheme.presheaf.stalk p)) :
    IsRegularLocalRing (Y.presheaf.stalk w ⧸ IdealSheafData.stalk I w) := by
  subst hp
  exact Bertini.S16.regular_quotient_of_isRegular I p h

theorem mult_le_one_of_regular_stalk [IsNormal X] (hc : IsConstantField X κ) (hE : IsBasisAmple X E)
    (Mo : SheafModel S E) (g : L κ E) (hg0 : (g : X.functionField) ≠ 0) (y : CodimOne X)
    (I : X.IdealSheafData) (hI : I = Stacks.Divisors.zeroScheme X Mo.M (Mo.e g))
    (p : I.subscheme) (hp : I.subschemeι p = y.1)
    (hreg : IsRegularLocalRing (I.subscheme.presheaf.stalk p))
    (hy1 : 1 ≤ (divisorOf (g : X.functionField) + E) y) :
    (divisorOf (g : X.functionField) + E) y ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU, hyU, g', hg'⟩ := exists_chart_of_isBasisAmple hE y.1
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  obtain ⟨a, ha⟩ := hg'.exists_section hc g
  have hIa : I.ideal ⟨U, hU⟩ = Ideal.span {a} := by
    rw [hI]; exact Mo.zeroScheme_ideal_eq' hc hU hg' g a ha
  set R := X.presheaf.stalk y.1 with hR
  set b : R := X.presheaf.germ U y.1 hyU a with hb
  have hst : IdealSheafData.stalk I y.1 = Ideal.span {b} := by
    rw [IdealSheafData.stalk_eq_map_germ I y.1 ⟨U, hU⟩ hyU, hIa, Ideal.map_span,
      Set.image_singleton]
  have hQ : IsRegularLocalRing (R ⧸ IdealSheafData.stalk I y.1) :=
    regular_quotient_of_isRegular' I p y.1 hp hreg
  haveI : IsDiscreteValuationRing R :=
    AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
  have hgg' : (g : X.functionField) / g' ≠ 0 := div_ne_zero hg0 hg'.1
  have hbK : algebraMap R X.functionField b = (g : X.functionField) / g' := by
    rw [hb, Scheme.algebraMap_germ_eq_germToFunctionField]; exact ha
  have hb0 : b ≠ 0 := by
    intro h; rw [h, map_zero] at hbK; exact hgg' hbK.symm
  have hDy : X.ord (algebraMap R X.functionField b) y.1 =
      (divisorOf (g : X.functionField) + E) y := by
    rw [hbK, div_eq_mul_inv, Scheme.ord_mul hg0 (inv_ne_zero hg'.1), ord_inv hg'.1]
    have h2 := hg'.2 y hyU
    simp only [divisorOf, Pi.add_apply]
    omega
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb0))
  have hordn : X.ord (algebraMap R X.functionField b) y.1 = n :=
    Stacks.Chow.ord_algebraMap_eq_ringOrd y.2 hb0 hn.symm
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hdvd : ϖ ^ 2 ∣ b := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow, ← Ring.ord_eq_addVal, ← hn]
    exact_mod_cast hn2
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := hϖ.not_isUnit
  have hbm : b ∈ (IsLocalRing.maximalIdeal R) ^ 2 := by
    obtain ⟨c, hc⟩ := hdvd
    rw [hc]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖm 2)
  have hbot : Ideal.span {b} ≠ ⊥ := by simpa using hb0
  have htop : Ideal.span {b} ≠ ⊤ := by
    intro h
    rw [Ideal.span_singleton_eq_top] at h
    have : b ∈ IsLocalRing.maximalIdeal R :=
      Ideal.pow_le_self two_ne_zero hbm
    exact this h
  rw [hst] at hQ
  exact Bertini.S16.not_le_sq_of_regular_quotient (Ideal.span {b}) hbot htop hQ
    (by rw [Ideal.span_le]; simpa using hbm)

theorem reduced_quotient_of_isReduced' {Y : Scheme.{u}} (I : Y.IdealSheafData) (p : I.subscheme)
    (w : Y) (hp : I.subschemeι p = w) (h : _root_.IsReduced (I.subscheme.presheaf.stalk p)) :
    _root_.IsReduced (Y.presheaf.stalk w ⧸ IdealSheafData.stalk I w) := by
  subst hp
  obtain ⟨e⟩ := Bertini.S16.stalk_equiv_quotient I p
  exact isReduced_of_injective e.toRingHom e.injective

theorem mult_le_one_of_reduced_stalk [IsNormal X] (hc : IsConstantField X κ) (hE : IsBasisAmple X E)
    (Mo : SheafModel S E) (g : L κ E) (hg0 : (g : X.functionField) ≠ 0) (y : CodimOne X)
    (I : X.IdealSheafData) (hI : I = Stacks.Divisors.zeroScheme X Mo.M (Mo.e g))
    (p : I.subscheme) (hp : I.subschemeι p = y.1)
    (hred : _root_.IsReduced (I.subscheme.presheaf.stalk p)) :
    (divisorOf (g : X.functionField) + E) y ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, hU, hyU, g', hg'⟩ := exists_chart_of_isBasisAmple hE y.1
  haveI : Nonempty U := ⟨⟨y.1, hyU⟩⟩
  obtain ⟨a, ha⟩ := hg'.exists_section hc g
  have hIa : I.ideal ⟨U, hU⟩ = Ideal.span {a} := by
    rw [hI]; exact Mo.zeroScheme_ideal_eq' hc hU hg' g a ha
  set R := X.presheaf.stalk y.1 with hR
  set b : R := X.presheaf.germ U y.1 hyU a with hb
  have hst : IdealSheafData.stalk I y.1 = Ideal.span {b} := by
    rw [IdealSheafData.stalk_eq_map_germ I y.1 ⟨U, hU⟩ hyU, hIa, Ideal.map_span,
      Set.image_singleton]
  have hQ : _root_.IsReduced (R ⧸ IdealSheafData.stalk I y.1) :=
    reduced_quotient_of_isReduced' I p y.1 hp hred
  haveI : IsDiscreteValuationRing R :=
    AlgebraicGeometry.isDiscreteValuationRing_stalk_of_coheight_eq_one y.2
  have hgg' : (g : X.functionField) / g' ≠ 0 := div_ne_zero hg0 hg'.1
  have hbK : algebraMap R X.functionField b = (g : X.functionField) / g' := by
    rw [hb, Scheme.algebraMap_germ_eq_germToFunctionField]; exact ha
  have hb0 : b ≠ 0 := by
    intro h; rw [h, map_zero] at hbK; exact hgg' hbK.symm
  have hDy : X.ord (algebraMap R X.functionField b) y.1 =
      (divisorOf (g : X.functionField) + E) y := by
    rw [hbK, div_eq_mul_inv, Scheme.ord_mul hg0 (inv_ne_zero hg'.1), ord_inv hg'.1]
    have h2 := hg'.2 y hyU
    simp only [divisorOf, Pi.add_apply]
    omega
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ring.ord_ne_top (mem_nonZeroDivisors_of_ne_zero hb0))
  have hordn : X.ord (algebraMap R X.functionField b) y.1 = n :=
    Stacks.Chow.ord_algebraMap_eq_ringOrd y.2 hb0 hn.symm
  have hn2 : 2 ≤ n := by omega
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hdvd : b ∣ ϖ ^ n := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow, ← Ring.ord_eq_addVal, ← hn]
  have hmem : ϖ ^ n ∈ Ideal.span {b} := Ideal.mem_span_singleton.2 hdvd
  have hz : (Ideal.Quotient.mk (Ideal.span {b})) ϖ ^ n = 0 := by
    rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.2 hmem
  rw [hst] at hQ
  have hz' : (Ideal.Quotient.mk (Ideal.span {b})) ϖ = 0 := pow_eq_zero_iff (by omega) |>.1 hz
  have hϖb : b ∣ ϖ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz')
  have h1 := (IsDiscreteValuationRing.addVal_le_iff_dvd (a := b) (b := ϖ)).2 hϖb
  rw [IsDiscreteValuationRing.addVal_uniformizer hϖ, ← Ring.ord_eq_addVal, ← hn] at h1
  have : n ≤ 1 := by exact_mod_cast h1
  omega

end KLOS.FreshPair

end
