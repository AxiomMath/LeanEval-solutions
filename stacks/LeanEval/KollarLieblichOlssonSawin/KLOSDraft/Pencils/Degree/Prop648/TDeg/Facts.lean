module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Defs
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Core.Fibres
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.LocPrincipal
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.External
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Numerical.Divisors.Dim
public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Pencils.Degree.Prop648.TDeg.Count

set_option maxSynthPendingDepth 3

/-!
# Facts for `exists_invertible_tDeg` (book 6.2.6 + the bridge `Δ ↦ 𝒪(mΔ)`), cluster P-deg

Let `F` be the (non-composite) pencil field of a `ℚ`-Cartier pencil, `y` a vertical prime divisor,
`Δ = fDiv f F y` the fibre divisor and `E = m • Δ` a locally principal multiple (`m > 0`).
The invertible sheaf is `L = 𝒪(E)`.  The two numerical facts are the general intersection theory
of the fibres of a pencil (EXTERNAL):

* `cycleDegree_OD_nonneg` — `L` is nef: a curve `C` is not contained in some member of the pencil
  (the members are disjoint off `B`, and `C` is not in the codim-2 set `B`), the members are
  numerically proportional, and the intersection of a curve with an effective Cartier divisor
  not containing it is `≥ 0`.
* `tDeg_proportional` — book 6.2.6: for a curve `C` missing `B`, `tDeg C = (C · D_c̄)` for a
  geometric fibre; `m Δ` is numerically a positive multiple of `D_c̄` (degree of the closed point
  over `k` times `e`), giving `q · tDeg = p · deg_L` with `p, q` independent of `C`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order Classical

universe u

namespace KLOS.P648.TDeg

attribute [local instance] PencilCurve.isIntegral PencilCurve.isLocallyNoetherian
  PencilCurve.isNormal PencilCurve.isProper

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X] {k : Type u} [Field k]
  {f : X ⟶ Spec (.of k)} [IsProper f]

/-- **EXTERNAL (6.2.6, nefness of fibres off the base locus).**  `𝒪(m Δ)` has nonnegative degree
on every curve `C` missing the base locus `B` (such a `C` lies in at most one member; a member
not containing `C` is numerically proportional to `Δ`, and an effective Cartier divisor not
containing `C` has nonnegative degree on `C`).

**Nefness on curves inside `B` is FALSE in general** (so the original `Leaves.lean` statement of
`exists_invertible_tDeg` with `∀ c, 0 ≤ cycleDegree …` cannot be proved): see `TDeg/Counterexample.md`
-- cone `{xy = zw} ⊂ ℙ⁴` over `ℙ¹×ℙ¹`, its small resolution `X₂ = ℙ_{ℙ¹}(𝒪⊕𝒪⊕𝒪(1))`, pencil of
strict transforms of the planes of one ruling: base locus is the flopped curve `Γ₂` with
`Π̃·Γ₂ = -1`. -/
theorem cycleDegree_OD_nonneg (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (hFc : F.IsRelClosed f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    {y : CodimOne X} (hy : pVertical f F y) (m : ℕ) (hm : 0 < m)
    (hloc : (m • fDiv f F y).IsLocPrincipal)
    (c : X) (hc : IsCurvePt c) (hcB : Disjoint (closure {c}) B) :
    haveI := OD_isInvertibleModule hloc
    0 ≤ cycleDegree k f (OD (m • fDiv f F y)) c := by
  obtain ⟨P⟩ := exists_pencilCurve hX F hF
  have hBe := eq_pBase_of_isTPencilWith hX F hF hFc 𝒟 h𝒟 B hB
  subst hBe
  rw [P.cycleDegree_eq c hc hcB y hy m hloc]
  positivity

/-- **EXTERNAL (book 6.2.6).**  On curves missing the base locus, `tDeg` is proportional to the
degree of `𝒪(m Δ)`. -/
theorem tDeg_proportional (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    (hFc : F.IsRelClosed f) (𝒟 : Set (Set (CodimOne X))) (h𝒟 : 𝒟 = pTPencil f F) (B : Set X) (hB : IsTPencilWith 𝒟 B)
    {y : CodimOne X} (hy : pVertical f F y) (m : ℕ) (hm : 0 < m)
    (hloc : (m • fDiv f F y).IsLocPrincipal) :
    haveI := OD_isInvertibleModule hloc
    ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ c : X, IsCurvePt c → Disjoint (closure {c}) B →
      (q : ℕ∞) * tDeg 𝒟 c = ((p * (cycleDegree k f (OD (m • fDiv f F y)) c).toNat : ℕ) : ℕ∞) := by
  obtain ⟨P⟩ := exists_pencilCurve hX F hF
  have hBe := eq_pBase_of_isTPencilWith hX F hF hFc 𝒟 h𝒟 B hB
  subst hBe
  have hcl : IsClosed (((P.pl y).1 : P.Γ) |> fun t => ({t} : Set P.Γ)) :=
    isClosed_of_coheight_eq_one P.gΓ P.dim_eq _ (P.pl y).2
  have hpos := residueDegree_pos P.gΓ _ hcl
  refine ⟨1, m * Stacks.EtaleCohomology.residueDegree P.gΓ (P.pl y).1, one_pos,
    Nat.mul_pos hm hpos, fun c hc hcB => ?_⟩
  rw [tDeg_eq_degC hX hF hFc P _ h𝒟 c hc hcB, P.cycleDegree_eq c hc hcB y hy m hloc]
  have : ((P.degC c hc hcB : ℤ) * ((m : ℤ) * (Stacks.EtaleCohomology.residueDegree P.gΓ (P.pl y).1 : ℤ))).toNat =
      P.degC c hc hcB * (m * Stacks.EtaleCohomology.residueDegree P.gΓ (P.pl y).1) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Int.toNat_natCast]
  rw [show ((m : ℤ) * _) = _ from rfl] at *
  simp only [this, one_mul]
  norm_cast
  rw [mul_comm]

/-- A `ℚ`-Cartier fibre divisor has a locally principal multiple (it is finite, hence locally
finite; `isLocPrincipal_of_isFin_of_isCartierAt`). -/
theorem exists_isLocPrincipal_multiple (hX : NPVar X k f) (F : PencilField f) (hF : F.IsPencil f)
    {y : CodimOne X} (hy : pVertical f F y) (hQ : IsQCartier (fDiv f F y)) :
    ∃ m : ℕ, 0 < m ∧ (m • fDiv f F y).IsLocPrincipal := by
  have hfin : (fDiv f F y).IsFin :=
    (finite_pComponents hX F hF hy).subset fun y' hy' => by
      by_contra h
      apply hy'
      unfold fDiv fibreDiv
      rw [if_neg]
      exact fun hc => h ⟨hc.1, hc.2⟩
  obtain ⟨m, hm, hmc⟩ := hQ
  refine ⟨m, hm, ?_⟩
  haveI := Pencils.NPVar.compactSpace hX
  refine isLocPrincipal_of_isFin_of_isCartierAt ?_ hmc
  exact hfin.subset fun y' hy' h => hy' (by simp [h])

end KLOS.P648.TDeg

end
