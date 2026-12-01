module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresA.RelClosed
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.FibresB.Fg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.Spanned.Trdeg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Alg
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Residue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Realize
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.LinEquiv.NicePencil.IsPair.NonComposite.Place
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.GammaGlue
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Reconstruction.SectionRingCharts

set_option maxSynthPendingDepth 3

/-!
# A pencil with a geometrically integral reduced member is non-composite

Let `s, t ∈ L(E)` be independent with no common component and `F = k(t/s)`.  Suppose
`div t + E = [Y]` with `Y` a geometrically integral prime divisor.  Then `F` is algebraically
closed in `K(X)`.

Proof: let `F' ⊇ F` be the relative algebraic closure of `F` in `K(X)`, `e = [F' : F]`.  Since
`D_s = div s + E ≥ 0`, `ord_y(u) > 0` (`u = t/s`) forces `y = Y`, with `ord_Y(u) = 1`, `ord_Y D_s = 0`
(mobility).  So `Y` is the only vertical prime divisor over the place `u = 0` of `F`, and by
surjectivity of verticals onto places (Core `Fibres.lean`) the place `u = 0` of `F` has exactly one
extension `w` to `F'`, with `e(w|F) = 1`, hence residue degree `f(w) = e`.  But `κ(w) ↪ κ(Y)` is a
finite `k`-extension and `k` is algebraically closed in `κ(Y)` (`Y` geometrically integral), so `e = 1`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.NicePencil.IsPairProof

variable {X : Scheme.{u}} {k : Type u} [Field k] {f : X ⟶ Spec (.of k)} [IsIntegral X]
  [IsLocallyNoetherian X]

theorem relClosed_of_geomIntegral_member [IsProper f] (hX : NPVar X k f) {E : Div X}
    {s t : X.functionField}
    (hli : letI := functionFieldAlgebra f; LinearIndependent k ![s, t])
    (hs : letI := functionFieldAlgebra f; s ∈ L k E)
    (hmob : ∀ y : CodimOne X, ¬ (0 < divisorOf s y + E y ∧ 0 < divisorOf t y + E y))
    (Y : CodimOne X) (hY : IsGeomIntegralDiv f Y) (hdiv : divisorOf t + E = Div.ofSet {Y}) :
    letI := functionFieldAlgebra f
    ∀ a : X.functionField, IsAlgebraic (HP647.pairField (k := k) s t) a →
      a ∈ HP647.pairField (k := k) s t := by
  letI := functionFieldAlgebra f
  haveI := hX.isIntegral
  haveI := hX.isLocallyNoetherian
  haveI := hX.charZero
  haveI : IsNormal X := isNormal_of_isNormalScheme hX.normal
  have hκ : IsConstantField X k := Pdeg.isConstantField_of_npVar' hX
  have hs0 : s ≠ 0 := by have := hli.ne_zero 0; simpa using this
  have ht0 : t ≠ 0 := by have := hli.ne_zero 1; simpa using this
  set u : X.functionField := t / s with hu_def
  have hu0 : u ≠ 0 := div_ne_zero ht0 hs0
  have hu_tr : Transcendental k u := by
    intro hal
    obtain ⟨c, hc⟩ := hX.algClosed u hal
    have := LinearIndependent.pair_iff.1 hli (-c) 1 (by
      simp only [Algebra.smul_def, map_neg, map_one, one_mul]
      rw [hc, hu_def]; field_simp; ring)
    simp at this
  -- divisor of `u`
  have hDs : ∀ y : CodimOne X, 0 ≤ divisorOf s y + E y := eff_of_mem_L hκ hs0 hs
  have hord : ∀ y : CodimOne X, X.ord u y.1 =
      (divisorOf t y + E y) - (divisorOf s y + E y) := by
    intro y
    have h1 : divisorOf u = divisorOf t - divisorOf s := by
      rw [hu_def, div_eq_mul_inv, divisorOf_mul ht0 (inv_ne_zero hs0), divisorOf_inv hs0]
      abel
    have h2 : X.ord u y.1 = divisorOf u y := rfl
    rw [h2, h1]; simp only [Pi.sub_apply]; ring
  have hPY : ∀ y : CodimOne X, 0 < X.ord u y.1 → y = Y := by
    intro y hy
    rw [hord] at hy
    have h1 := hDs y
    have h2 : (divisorOf t + E) y = Div.ofSet {Y} y := by rw [hdiv]
    by_contra hne
    have : Div.ofSet ({Y} : Set (CodimOne X)) y = 0 := by simp [Div.ofSet, hne]
    simp only [Pi.add_apply] at h2
    omega
  have hY1 : X.ord u Y.1 = 1 := by
    rw [hord]
    have h1 := hDs Y
    have h2 : (divisorOf t + E) Y = Div.ofSet {Y} Y := by rw [hdiv]
    have h3 : Div.ofSet ({Y} : Set (CodimOne X)) Y = 1 := by simp [Div.ofSet]
    simp only [Pi.add_apply] at h2
    have h4 : ¬ (0 < divisorOf s Y + E Y) := fun h => hmob Y ⟨h, by omega⟩
    omega
  -- the fields
  set F : PencilField f := IntermediateField.adjoin k {u} with hF_def
  have hF : F.IsPencil f := Plin.trdeg_adjoin_simple hu_tr
  set F' : PencilField f := relClosure F with hF'_def
  have hF' : F'.IsPencil f := isPencil_relClosure F hF
  haveI : Algebra.EssFiniteType k F' := FibresB.essFiniteType_pencilField hX F' hF'
  have huF : u ∈ F' := le_relClosure F (IntermediateField.mem_adjoin_simple_self k u)
  let u' : F' := ⟨u, huF⟩
  have hu'0 : u' ≠ 0 := fun h => hu0 (congrArg Subtype.val h)
  have hlt : ∀ (y : CodimOne X) (z : F'), z ≠ 0 →
      ((FibresB.pVal F' y.2).valuation z < 1 ↔ 0 < X.ord (z : X.functionField) y.1) :=
    fun y z hz => pVal_valuation_lt_one_iff F' y.2 hz
  have hle : ∀ (y : CodimOne X) (z : F'), z ≠ 0 →
      ((FibresB.pVal F' y.2).valuation z ≤ 1 ↔ 0 ≤ X.ord (z : X.functionField) y.1) :=
    fun y z hz => pVal_valuation_le_one_iff F' y.2 hz
  have key := le_adjoin_of_unique_place (k := k) (K := X.functionField) u hu_tr F' huF
    (fun a ha => (mem_relClosure_iff F a).1 ha) (FibresB.pVal F' Y.2)
    (fun c => Pencils.functionFieldAlgebra_mem_Ox f Y.1 c)
    ((hlt Y u' hu'0).2 (by show 0 < X.ord u Y.1; omega))
    (by
      intro z hz
      by_cases hz0 : z = 0
      · simp [hz0]
      have hzp := (hlt Y z hz0).1 hz
      have hq0 : z / u' ≠ 0 := div_ne_zero hz0 hu'0
      have hq : (FibresB.pVal F' Y.2).valuation (z / u') ≤ 1 := by
        rw [hle Y _ hq0]
        have h1 : X.ord ((z / u' : F') : X.functionField) Y.1 =
            X.ord (z : X.functionField) Y.1 - X.ord u Y.1 := by
          have : ((z / u' : F') : X.functionField) = (z : X.functionField) * u⁻¹ := rfl
          rw [this, Scheme.ord_mul (by simpa using hz0) (inv_ne_zero hu0), ord_inv hu0]
          ring
        rw [h1, hY1]; omega
      calc (FibresB.pVal F' Y.2).valuation z
          = (FibresB.pVal F' Y.2).valuation (z / u' * u') := by rw [div_mul_cancel₀ _ hu'0]
        _ = (FibresB.pVal F' Y.2).valuation (z / u') * (FibresB.pVal F' Y.2).valuation u' :=
            map_mul _ _ _
        _ ≤ 1 * (FibresB.pVal F' Y.2).valuation u' := by gcongr
        _ = _ := one_mul _)
    (by
      intro z hzW p hp hv
      have hzloc : (z : X.functionField) ∈ FibresB.locRing Y.1 := hzW
      have hcoe : ((Polynomial.aeval z p : F') : X.functionField) =
          Polynomial.aeval (z : X.functionField) p :=
        (Polynomial.aeval_algHom_apply F'.val z p).symm
      have hcond : Polynomial.aeval (z : X.functionField) p = 0 ∨
          0 < X.ord (Polynomial.aeval (z : X.functionField) p) Y.1 := by
        by_cases h0 : Polynomial.aeval z p = 0
        · left; rw [← hcoe, h0]; rfl
        · right; rw [← hcoe]; exact (hlt Y _ h0).1 hv
      obtain ⟨c, hc⟩ := residue_const_of_geomIntegral hY _ hzloc p hp hcond
      refine ⟨c, ?_⟩
      by_cases h0 : z - algebraMap k F' c = 0
      · simp [h0]
      · rw [hlt Y _ h0]
        rcases hc with hc | hc
        · exfalso; apply h0; exact Subtype.ext hc
        · exact hc)
    (by
      intro W' hk' hu'
      have hW'top : W' ≠ ⊤ := by
        rintro rfl
        have h1 : u'⁻¹ ∈ (⊤ : ValuationSubring F') := ValuationSubring.mem_top _
        have h2 := (ValuationSubring.valuation_le_one_iff _ _).2 h1
        rw [map_inv₀] at h2
        have h3 : (0 : ValuationSubring.ValueGroup (⊤ : ValuationSubring F')) <
            (⊤ : ValuationSubring F').valuation u' := zero_lt_iff.2 (by simpa using hu'0)
        have := (inv_le_one₀ h3).1 h2
        exact absurd hu' (not_lt.2 this)
      obtain ⟨y, hy⟩ := exists_vertical_of_place hX F' hF' W' hW'top hk'
      have hyu : (FibresB.pVal F' y.2).valuation u' < 1 := by rw [hy]; exact hu'
      have hyY : y = Y := hPY y ((hlt y u' hu'0).1 hyu)
      rw [← hy, hyY])
  intro a ha
  exact key a ((mem_relClosure_iff F a).2 ha)

end KLOS.NicePencil.IsPairProof

end
