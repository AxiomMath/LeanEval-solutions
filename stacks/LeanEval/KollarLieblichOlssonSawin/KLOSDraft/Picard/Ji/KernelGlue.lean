module

public import LeanEval.KollarLieblichOlssonSawin.KLOSDraft.Linkage.Similarity.DetectProofs.CiRestrict

set_option maxSynthPendingDepth 3

/-!
# Glue for `lefschetzGood_of_goodFibre`: restriction of `n D - a H` to a subscheme

If `D` and `H` are Cartier at the images of all codimension-one points of `Z` and do not contain
the generic point of `Z`, then `(n D - a H)|_Z = n D|_Z - a H|_Z`; in particular if `n D - a H`
is principal on `X` and `D|_Z` is principal on `Z`, so is `a H|_Z`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Order KLOS.Lsim.CiR

universe u

namespace KLOS.Ji.Glue

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormal X]
  {Zs : Scheme.{u}} [IsIntegral Zs] [IsLocallyNoetherian Zs] [IsNormal Zs]
  (ι : Zs ⟶ X) [IsClosedImmersion ι]

theorem exists_locEq_zsmul (m : ℤ) {D : Div X} {w : CodimOne Zs}
    {g : X.presheaf.stalk (ι (genericPoint Zs))} (h : IsLocEq ι D w.1 g) :
    ∃ g', IsLocEq ι (m • D) w.1 g' ∧ vz ι w.1 g' = m * vz ι w.1 g := by
  cases m with
  | ofNat n =>
    refine ⟨g ^ n, ?_, ?_⟩
    · have := h.pow ι n
      simpa [natCast_zsmul] using this
    · rw [vz_pow ι w h.1 n]; rfl
  | negSucc n =>
    have hp := h.pow ι (n + 1)
    set u := (h.1.pow (n + 1)).unit with hu
    have hu' : (u : X.presheaf.stalk (ι (genericPoint Zs))) = g ^ (n + 1) :=
      IsUnit.unit_spec _
    rw [← hu'] at hp
    refine ⟨↑u⁻¹, ?_, ?_⟩
    · have := hp.inv ι
      convert this using 1
      rw [negSucc_zsmul]
    · rw [vz_inv, hu', vz_pow ι w h.1 (n + 1)]
      push_cast
      rw [Int.negSucc_eq]
      ring

theorem exists_locEq_add {D1 D2 : Div X} {w : CodimOne Zs}
    {g1 g2 : X.presheaf.stalk (ι (genericPoint Zs))} (h1 : IsLocEq ι D1 w.1 g1)
    (h2 : IsLocEq ι D2 w.1 g2) :
    IsLocEq ι (D1 + D2) w.1 (g1 * g2) ∧ vz ι w.1 (g1 * g2) = vz ι w.1 g1 + vz ι w.1 g2 :=
  ⟨h1.mul ι h2, vz_mul ι w h1.1 h2.1⟩

/-- If `n D - a H` is principal on `X` and `D|_Z` is principal on `Z`, then so is `(a H)|_Z`. -/
theorem isPrincipal_restrict_smul_of_isPrincipal
    (D H : Div X) (hDfin : D.IsFin) (hHfin : H.IsFin)
    (hD : ∀ w : CodimOne Zs, IsCartierAt D (ι w.1))
    (hH : ∀ w : CodimOne Zs, IsCartierAt H (ι w.1))
    (hξD : ι (genericPoint Zs) ∉ D.supp) (hξH : ι (genericPoint Zs) ∉ H.supp)
    (n : ℕ) (a : ℤ) (hE : IsPrincipal X (n • D - a • H))
    (hDZ : IsPrincipal Zs (restrictDiv ι D)) :
    IsPrincipal Zs (restrictDiv ι (a • H)) := by
  rcases isEmpty_or_nonempty (CodimOne Zs) with hemp | hne
  · exact ⟨1, one_ne_zero, fun x => (hemp.false x).elim⟩
  obtain ⟨w0⟩ := hne
  obtain ⟨h, hh0, hord⟩ := hE
  set E : Div X := n • D - a • H with hEdef
  have hξE : ι (genericPoint Zs) ∉ E.supp := by
    intro hmem
    rcases mem_supp_of_ne (D := E) (D1 := D) (D2 := H) (fun y hy => by
      by_contra hcon
      push Not at hcon
      apply hy
      simp [hEdef, hcon.1, hcon.2]) hmem with h1 | h1
    · exact hξD h1
    · exact hξH h1
  obtain ⟨g, hg, hgf⟩ := exists_unit_of_orders ι E hξE w0.1 h hh0
    (fun y _ => (hord y).symm ▸ rfl)
  have hEloc : ∀ w : CodimOne Zs, IsLocEq ι E w.1 g := fun w =>
    ⟨hg, fun y _ => by rw [hgf]; exact hord y⟩
  have hRE : IsPrincipal Zs (restrictDiv ι E) := by
    refine ⟨((ι.stalkMap (genericPoint Zs)).hom g : Zs.functionField), img_ne_zero ι hg,
      fun w => ?_⟩
    rw [restrictDiv_eq ι E w (hEloc w)]
    rfl
  have hkey : ∀ w : CodimOne Zs,
      restrictDiv ι (a • H) w = n * restrictDiv ι D w - restrictDiv ι E w := by
    intro w
    obtain ⟨gD, hgD⟩ := exists_locEq ι D hξD w.1 (hD w)
    obtain ⟨gH, hgH⟩ := exists_locEq ι H hξH w.1 (hH w)
    obtain ⟨gH', hgH', hvH'⟩ := exists_locEq_zsmul ι a hgH
    obtain ⟨gD', hgD', hvD'⟩ := exists_locEq_zsmul ι (n : ℤ) hgD
    obtain ⟨gm, hgm⟩ := exists_locEq_zsmul ι (-1 : ℤ) hgH'
    have hs := exists_locEq_add ι (w := w) hgD' hgm.1
    have hEeq : (n : ℤ) • D + (-1 : ℤ) • (a • H) = E := by
      funext y
      simp [hEdef, sub_eq_add_neg]
    rw [hEeq] at hs
    rw [restrictDiv_eq ι _ w hgH', restrictDiv_eq ι D w hgD, restrictDiv_eq ι E w hs.1, hs.2,
      hvD', hgm.2, hvH']
    ring
  have : restrictDiv ι (a • H) = (n • restrictDiv ι D) - restrictDiv ι E := by
    funext w
    rw [hkey w]
    simp
  rw [this]
  exact (isPrincipal_nsmul hDZ n).sub hRE

end KLOS.Ji.Glue

end
